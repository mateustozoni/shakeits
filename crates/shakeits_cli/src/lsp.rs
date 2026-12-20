//! `shakeits lsp`: a Language Server over stdio.
//!
//! Hand-rolled JSON-RPC with `Content-Length` framing on top of `serde_json`
//! (no extra dependencies). The main thread reads messages and answers the
//! cheap requests (code actions, lenses, commands); Z3 runs on a worker
//! thread. Any change to a checked project snapshot invalidates its results,
//! even when the document that owns a diagnostic did not change.

use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use serde_json::{Value, json};
use shakeits_syntax::ir::{ContextStatus, FunctionDoc, Module};
use shakeits_syntax::prompts::context_prompt;
use shakeits_syntax::strict::strict_findings;
use shakeits_syntax::{Lang, parse_module_as, stamp_contexts};
use shakeits_verify::{Verdict, check, plan_with};

use crate::config;

pub const CMD_CONTEXT_PROMPT: &str = "shakeits.contextPrompt";
const CMD_NOOP: &str = "shakeits.noop";

// ---------------------------------------------------------------- framing

/// Read one JSON-RPC message. `Ok(None)` is a clean end of input.
pub fn read_message<R: BufRead>(input: &mut R) -> io::Result<Option<Value>> {
    let mut length: Option<usize> = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end_matches(['\r', '\n']);
        if line.is_empty() {
            if length.is_some() {
                break;
            }
            continue;
        }
        if let Some((name, value)) = line.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            length = Some(value.trim().parse().map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "bad Content-Length header")
            })?);
        }
    }
    let mut body = vec![0; length.unwrap_or(0)];
    input.read_exact(&mut body)?;
    serde_json::from_slice(&body)
        .map(Some)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

/// Write one message with its `Content-Length` header and flush.
pub fn write_message<W: Write>(out: &mut W, msg: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(msg).expect("JSON serializes");
    write!(out, "Content-Length: {}\r\n\r\n", body.len())?;
    out.write_all(&body)?;
    out.flush()
}

// ------------------------------------------------------------ diagnostics

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error = 1,
    Warning = 2,
    Information = 3,
}

/// One finding, before it is turned into an LSP diagnostic.
#[derive(Clone, Debug, PartialEq)]
pub struct Diag {
    /// 1-based line.
    pub line: u32,
    /// 1-based UTF-16 column, if the checker reported one.
    pub column: Option<u32>,
    pub severity: Severity,
    pub code: String,
    pub message: String,
}

/// A "✓ N proved" lens above a function.
#[derive(Clone, Debug, PartialEq)]
pub struct Lens {
    pub line: u32,
    pub title: String,
}

#[derive(Debug, Default)]
pub struct Analysis {
    pub diags: Vec<Diag>,
    pub lenses: Vec<Lens>,
    /// Things worth a `window/logMessage` (missing helper, bad config).
    pub notes: Vec<String>,
}

impl Analysis {
    fn typed_error(message: String) -> Self {
        Self {
            diags: vec![diag(1, Severity::Error, "typed", message)],
            ..Self::default()
        }
    }
}

#[derive(Clone, Debug)]
pub struct Settings {
    pub z3: PathBuf,
    pub timeout: u32,
    pub strict: bool,
    pub float: bool,
    pub require_context: bool,
    pub typecheck: bool,
    pub typed: bool,
    pub project: Option<PathBuf>,
    pub path: Option<PathBuf>,
}

impl Settings {
    /// Settings for a file: the nearest `shakeits.toml` upward from it.
    pub fn for_path(path: Option<&Path>) -> (Settings, Vec<String>) {
        let mut notes = Vec::new();
        let dir = path
            .and_then(Path::parent)
            .map(Path::to_path_buf)
            .or_else(|| std::env::current_dir().ok());
        let cfg = match dir.as_deref().map(config::load_from) {
            Some(Ok((_, cfg))) => cfg,
            Some(Err(e)) => {
                notes.push(format!("ignoring shakeits.toml: {e}"));
                config::Config::default()
            }
            None => config::Config::default(),
        };
        let settings = Settings {
            z3: config::resolve_z3(None, &cfg),
            timeout: cfg.timeout.unwrap_or(10),
            strict: cfg.strict.unwrap_or(false),
            float: cfg.float.unwrap_or(false),
            require_context: cfg.require_context.unwrap_or(false),
            typecheck: cfg.typecheck_contracts.unwrap_or(false),
            typed: cfg.typed.unwrap_or(false) || cfg.project.is_some(),
            project: cfg.project,
            path: path.map(Path::to_path_buf),
        };
        (settings, notes)
    }
}

fn diag(line: u32, severity: Severity, code: &str, message: String) -> Diag {
    Diag {
        line,
        column: None,
        severity,
        code: code.to_string(),
        message,
    }
}

/// Map one solver verdict to a diagnostic (proved ones have none).
pub fn verdict_diag(line: u32, what: &str, verdict: &Verdict) -> Option<Diag> {
    match verdict {
        Verdict::Proved => None,
        Verdict::Refuted(model) => {
            let cex: Vec<String> = model.iter().map(|(k, v)| format!("{k} = {v}")).collect();
            Some(diag(
                line,
                Severity::Error,
                "refuted",
                format!("{what}: counterexample: {}", cex.join(", ")),
            ))
        }
        Verdict::Unknown(why) => Some(diag(
            line,
            Severity::Warning,
            "unknown",
            format!("{what}: could not be decided: {why}"),
        )),
    }
}

/// `@context` findings for one function. `verified` functions also get the
/// nudge when the context is missing or unstamped.
fn context_diag(doc: &FunctionDoc, verified: bool, require: bool) -> Option<Diag> {
    let ctx_line = doc.context.as_ref().map_or(doc.line, |c| c.line);
    match doc.context_status() {
        ContextStatus::Fresh => None,
        ContextStatus::Stale { stamp } => Some(diag(
            ctx_line,
            if require {
                Severity::Error
            } else {
                Severity::Warning
            },
            "stale-context",
            format!(
                "@context of `{}` is stale (stamped #{stamp}, code is now #{}): update it, then stamp it",
                doc.name, doc.fingerprint
            ),
        )),
        ContextStatus::Missing if verified => Some(diag(
            doc.line,
            if require {
                Severity::Error
            } else {
                Severity::Information
            },
            "missing-context",
            format!("`{}` has no @context block", doc.name),
        )),
        ContextStatus::Unstamped if verified => Some(diag(
            ctx_line,
            if require {
                Severity::Error
            } else {
                Severity::Information
            },
            "unstamped-context",
            format!(
                "@context of `{}` was never stamped: review it, then stamp it",
                doc.name
            ),
        )),
        ContextStatus::Missing | ContextStatus::Unstamped => None,
    }
}

/// The same checks as `shakeits check`, on in-memory text. `cancelled` is
/// polled between obligations so a stale run stops early.
pub fn analyze(src: &str, lang: Lang, s: &Settings, cancelled: &dyn Fn() -> bool) -> Analysis {
    let checked = if s.typed {
        if cancelled() {
            return Analysis::default();
        }
        let Some(path) = s.path.as_deref() else {
            return Analysis::typed_error("Save this document to resolve its imports".into());
        };
        match crate::typed::analyze(path, src, lang, s.project.as_deref()) {
            Ok(checked) => checked,
            Err(e) => return Analysis::typed_error(e),
        }
    } else {
        crate::typed::Analysis {
            module: parse_module_as(src, lang),
            issues: Vec::new(),
        }
    };
    analyze_checked(src, lang, s, checked, cancelled)
}

fn analyze_checked(
    src: &str,
    lang: Lang,
    s: &Settings,
    checked: crate::typed::Analysis,
    cancelled: &dyn Fn() -> bool,
) -> Analysis {
    let mut a = Analysis::default();
    let crate::typed::Analysis { module, issues } = checked;
    for issue in issues {
        let mut d = diag(issue.line, Severity::Error, "typed", issue.message);
        d.column = Some(issue.column);
        a.diags.push(d);
    }
    for e in &module.errors {
        a.diags.push(diag(
            e.line,
            Severity::Error,
            "unsupported",
            e.message.clone(),
        ));
    }
    if s.typecheck && !s.typed && !cancelled() {
        match crate::typecheck::check_contracts(src, lang) {
            Ok(diags) => {
                for d in diags {
                    let mut finding = diag(
                        d.line,
                        Severity::Error,
                        "contract-type",
                        format!(
                            "@{} of {}: TS{}: {} (in `{}`)",
                            d.clause_kind, d.function, d.code, d.message, d.clause
                        ),
                    );
                    finding.column = Some(d.column);
                    a.diags.push(finding);
                }
            }
            Err(e) => a
                .diags
                .push(diag(1, Severity::Error, "contract-checker", e)),
        }
    }
    if s.strict {
        for f in strict_findings(src, lang) {
            a.diags.push(diag(
                f.line,
                Severity::Error,
                &format!("strict:{}", f.rule),
                f.message,
            ));
        }
    }
    let verified: Vec<&str> = module
        .functions
        .iter()
        .filter(|f| f.verify)
        .map(|f| f.name.as_str())
        .collect();
    for doc in &module.docs {
        if !verified.contains(&doc.name.as_str())
            && let Some(d) = context_diag(doc, false, s.require_context)
        {
            a.diags.push(d);
        }
    }
    for f in plan_with(&module, shakeits_verify::Options { float: s.float }) {
        let obligations = match f.obligations {
            Err(e) => {
                a.diags.push(diag(
                    e.line,
                    Severity::Error,
                    "skipped",
                    format!("`{}` skipped: {}", f.name, e.message),
                ));
                continue;
            }
            Ok(o) => o,
        };
        let (mut proved, total) = (0, obligations.len());
        for ob in &obligations {
            if cancelled() {
                return a;
            }
            let verdict = check(ob, &s.z3, s.timeout);
            match verdict_diag(ob.line, &ob.what, &verdict) {
                None => proved += 1,
                Some(d) => a.diags.push(d),
            }
        }
        if total > 0 {
            let title = if proved == total {
                format!("✓ {proved} proved")
            } else {
                format!("{proved} of {total} proved")
            };
            a.lenses.push(Lens {
                line: f.line,
                title,
            });
        }
        if let Some(doc) = module.docs.iter().find(|d| d.name == f.name)
            && let Some(d) = context_diag(doc, true, s.require_context)
        {
            a.diags.push(d);
        }
    }
    a
}

/// A zero-based LSP range covering the text of 1-based `line`.
pub fn line_range(text: &str, line: u32) -> Value {
    let l0 = line.saturating_sub(1) as usize;
    let content = text.lines().nth(l0).unwrap_or("");
    let units = |s: &str| s.encode_utf16().count();
    let lead = content.len() - content.trim_start().len();
    let start = units(&content[..lead]);
    let end = units(content.trim_end()).max(start);
    json!({"start": {"line": l0, "character": start}, "end": {"line": l0, "character": end}})
}

pub fn to_lsp_diagnostics(diags: &[Diag], text: &str) -> Value {
    Value::Array(
        diags
            .iter()
            .map(|d| {
                json!({
                    "range": diagnostic_range(text, d),
                    "severity": d.severity as u8,
                    "code": d.code,
                    "source": "shakeits",
                    "message": d.message,
                })
            })
            .collect(),
    )
}

// ------------------------------------------------------------ small utils

fn diagnostic_range(text: &str, d: &Diag) -> Value {
    let Some(column) = d.column else {
        return line_range(text, d.line);
    };
    let line = d.line.saturating_sub(1);
    let content = text.lines().nth(line as usize).unwrap_or("");
    let mut start = 0;
    let mut chars = content.chars();
    while start < column.saturating_sub(1) {
        let Some(ch) = chars.next() else { break };
        start += ch.len_utf16() as u32;
    }
    let mut end = start;
    for ch in chars {
        if !ch.is_alphanumeric() && !matches!(ch, '_' | '$') {
            if end == start {
                end += ch.len_utf16() as u32;
            }
            break;
        }
        end += ch.len_utf16() as u32;
    }
    json!({"start": {"line": line, "character": start}, "end": {"line": line, "character": end}})
}

pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let rest = rest.strip_prefix("localhost").unwrap_or(rest);
    let bytes = rest.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let Some(b) = std::str::from_utf8(&bytes[i + 1..i + 3])
                .ok()
                .and_then(|h| u8::from_str_radix(h, 16).ok())
        {
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    let mut path = String::from_utf8_lossy(&out).into_owned();
    // `/C:/dir/file` on Windows.
    let b = path.as_bytes();
    if b.len() > 2 && b[0] == b'/' && b[2] == b':' && b[1].is_ascii_alphabetic() {
        path.remove(0);
    }
    Some(PathBuf::from(path))
}

fn lang_for(uri: &str, language_id: &str) -> Lang {
    let path = uri.split(['?', '#']).next().unwrap_or(uri);
    let known = [".sts", ".ts", ".tsx", ".js", ".mjs", ".cjs"];
    if known.iter().any(|e| path.ends_with(e)) {
        return Lang::from_path(path);
    }
    match language_id {
        "shakeits" => Lang::ShakeTs,
        "javascript" | "javascriptreact" => Lang::JavaScript,
        _ => Lang::TypeScript,
    }
}

fn utf16_len(s: &str) -> usize {
    s.encode_utf16().count()
}

// ------------------------------------------------------------ code actions

/// The edit that stamps `doc`'s `@context` with its current fingerprint:
/// the same rewrite as `shakeits context --stamp`, for that function only.
pub fn stamp_edit(text: &str, doc: &FunctionDoc) -> Option<Value> {
    let ctx = doc.context.as_ref()?;
    let single = Module {
        docs: vec![doc.clone()],
        ..Module::default()
    };
    let (new_src, stamped) = stamp_contexts(text, &single);
    if stamped.is_empty() {
        return None;
    }
    let idx = ctx.line as usize - 1;
    let new_line = new_src.split_inclusive('\n').nth(idx)?;
    let old_line = text.split_inclusive('\n').nth(idx)?;
    let end = if old_line.ends_with('\n') {
        json!({"line": idx + 1, "character": 0})
    } else {
        json!({"line": idx, "character": utf16_len(old_line)})
    };
    Some(json!({
        "range": {"start": {"line": idx, "character": 0}, "end": end},
        "newText": new_line,
    }))
}

fn stampable(doc: &FunctionDoc) -> bool {
    matches!(
        doc.context_status(),
        ContextStatus::Unstamped | ContextStatus::Stale { .. }
    )
}

/// Code actions for a cursor/selection on 1-based lines `first..=last`.
pub fn code_actions(uri: &str, text: &str, lang: Lang, first: u32, last: u32) -> Vec<Value> {
    let module = parse_module_as(text, lang);
    let stampable_docs: Vec<&FunctionDoc> = module.docs.iter().filter(|d| stampable(d)).collect();
    // A function owns the lines from its predecessor's end to its own last
    // line; we only know where each starts, so the owner of a line is the
    // last function starting at or before it (or the first function).
    let owner = module
        .docs
        .iter()
        .rposition(|d| d.line <= first)
        .or(if module.docs.is_empty() {
            None
        } else {
            Some(0)
        });
    let mut actions = Vec::new();
    for (i, doc) in module.docs.iter().enumerate() {
        if !stampable(doc) {
            continue;
        }
        let on_context = doc
            .context
            .as_ref()
            .is_some_and(|c| c.line >= first && c.line <= last);
        if owner != Some(i) && !on_context {
            continue;
        }
        if let Some(edit) = stamp_edit(text, doc) {
            actions.push(json!({
                "title": format!("Stamp @context of `{}`", doc.name),
                "kind": "quickfix",
                "isPreferred": true,
                "edit": {"changes": {uri: [edit]}},
            }));
        }
    }
    if stampable_docs.len() > 1 {
        let (new_src, _) = stamp_contexts(text, &module);
        let edits: Vec<Value> = stampable_docs
            .iter()
            .filter_map(|d| stamp_edit(text, d))
            .collect();
        if new_src != text && !edits.is_empty() {
            actions.push(json!({
                "title": "Stamp every stale or unstamped @context in this file",
                "kind": "quickfix",
                "edit": {"changes": {uri: edits}},
            }));
        }
    }
    actions
}

/// The text of `shakeits.contextPrompt`: a prompt per function whose
/// `@context` is missing or stale (or just `only`, whatever its state).
pub fn context_prompts(path: &str, text: &str, lang: Lang, only: Option<&str>) -> String {
    let module = parse_module_as(text, lang);
    let mut out = String::new();
    for doc in &module.docs {
        let wanted = match only {
            Some(name) => doc.name == name,
            None => matches!(
                doc.context_status(),
                ContextStatus::Missing | ContextStatus::Stale { .. }
            ),
        };
        if wanted {
            out.push_str(&context_prompt(path, lang, doc));
        }
    }
    if out.is_empty() {
        out.push_str("No @context needs writing: every context is present and current.\n");
    }
    out
}

// ------------------------------------------------------------------ server

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Scope {
    Document(String),
    Project(PathBuf),
}

struct Doc {
    uri: String,
    version: i64,
    text: String,
    lang: Lang,
    settings: Settings,
    notes: Vec<String>,
    scope: Scope,
}

impl Doc {
    fn new(uri: &str, version: i64, text: &str, lang: Lang) -> Self {
        let path = uri_to_path(uri);
        let (settings, notes) = Settings::for_path(path.as_deref());
        let scope = match (&settings.path, &settings.project) {
            (Some(_), Some(p)) => Scope::Project(p.canonicalize().unwrap_or_else(|_| p.clone())),
            _ => Scope::Document(uri.to_owned()),
        };
        Self {
            uri: uri.to_owned(),
            version,
            text: text.to_owned(),
            lang,
            settings,
            notes,
            scope,
        }
    }

    fn project_path(&self) -> &str {
        self.settings
            .path
            .as_deref()
            .and_then(Path::to_str)
            .expect("project documents have UTF-8 file URIs")
    }
}

fn analyze_snapshot(docs: &[Arc<Doc>], cancelled: &dyn Fn() -> bool) -> Vec<Analysis> {
    match docs {
        [] => return vec![],
        [d] => return vec![analyze(&d.text, d.lang, &d.settings, cancelled)],
        _ => {}
    }
    let config = docs[0]
        .settings
        .project
        .as_deref()
        .expect("only projects group documents");
    let buffers = docs
        .iter()
        .map(|d| (d.project_path().to_owned(), d.text.clone(), d.lang))
        .collect();
    let fail = |e: String| {
        docs.iter()
            .map(|_| Analysis::typed_error(e.clone()))
            .collect()
    };
    let files = match crate::typed::analyze_buffers(config, buffers) {
        Ok(files) => files,
        Err(e) => return fail(e),
    };
    // Original errors may yield only the affected files. Predicate and
    // lowering errors also block the snapshot. Never fill a gap by checking
    // one file independently against the saved versions of its dependencies.
    let mut checked = HashMap::new();
    let mut external = Vec::new();
    let mut blocked_by = None;
    for file in files {
        if docs.iter().any(|d| d.project_path() == file.path) {
            let location = file
                .analysis
                .issues
                .first()
                .map(|issue| format!("{}:{}", issue.line, issue.column))
                .or_else(|| {
                    file.analysis
                        .module
                        .errors
                        .first()
                        .map(|e| e.line.to_string())
                });
            if let Some(location) = location {
                blocked_by.get_or_insert_with(|| {
                    format!("Project verification blocked by {}:{location}", file.path)
                });
            }
            checked.insert(file.path, file.analysis);
        } else {
            for issue in file.analysis.issues {
                external.push(diag(
                    1,
                    Severity::Error,
                    "typed",
                    format!(
                        "{}:{}:{}: {}",
                        file.path, issue.line, issue.column, issue.message
                    ),
                ));
            }
        }
    }
    let blocked = blocked_by.is_some() || !external.is_empty();
    if !blocked && docs.iter().any(|d| !checked.contains_key(d.project_path())) {
        return fail("Missing checked project document".into());
    }
    let mut results = Vec::new();
    for d in docs {
        if cancelled() {
            break;
        }
        let mut input =
            checked
                .remove(d.project_path())
                .unwrap_or_else(|| crate::typed::Analysis {
                    module: Module::default(),
                    issues: Vec::new(),
                });
        let peer_error =
            input.issues.is_empty() && input.module.errors.is_empty() && external.is_empty();
        if blocked {
            // Keep the original lowering errors for the document that owns them.
            input.module.functions.clear();
        }
        let mut analysis = analyze_checked(&d.text, d.lang, &d.settings, input, cancelled);
        analysis.diags.extend_from_slice(&external);
        if peer_error && let Some(note) = &blocked_by {
            analysis
                .diags
                .push(diag(1, Severity::Information, "typed", note.clone()));
        }
        results.push(analysis);
    }
    results
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Schedule {
    Immediate,
    Debounce,
    Invalidate,
}

struct Job {
    scope: Scope,
    revision: u64,
    immediate: bool,
}

#[derive(Default)]
struct Shared {
    docs: HashMap<String, Arc<Doc>>,
    lenses: HashMap<String, Vec<Lens>>,
    current: HashMap<Scope, u64>,
    revision: u64,
}

impl Shared {
    // A document version can repeat on reopen and does not reflect edits
    // in an imported file. Give every snapshot its own server-side revision.
    fn update(&mut self, uri: &str, doc: Option<Doc>, when: Schedule, tx: &Sender<Job>) {
        let old = self.docs.remove(uri);
        self.lenses.remove(uri);
        let new = doc.map(|d| {
            let scope = d.scope.clone();
            self.docs.insert(uri.to_owned(), Arc::new(d));
            scope
        });
        if let Some(old) = old
            && Some(&old.scope) != new.as_ref()
        {
            self.schedule(&old.scope, when, tx);
        }
        if let Some(scope) = new {
            self.schedule(&scope, when, tx);
        }
    }

    fn schedule(&mut self, scope: &Scope, when: Schedule, tx: &Sender<Job>) {
        self.current.remove(scope);
        let mut active = false;
        for doc in self.docs.values().filter(|d| &d.scope == scope) {
            self.lenses.remove(&doc.uri);
            active = true;
        }
        if active && when != Schedule::Invalidate {
            self.revision += 1;
            self.current.insert(scope.clone(), self.revision);
            let _ = tx.send(Job {
                scope: scope.clone(),
                revision: self.revision,
                immediate: when == Schedule::Immediate,
            });
        }
    }

    fn is_current(&self, job: &Job) -> bool {
        self.current.get(&job.scope) == Some(&job.revision)
    }

    fn snapshot(&self, job: &Job) -> Vec<Arc<Doc>> {
        if !self.is_current(job) {
            return vec![];
        }
        let mut docs: Vec<_> = self
            .docs
            .values()
            .filter(|d| d.scope == job.scope)
            .cloned()
            .collect();
        docs.sort_by(|a, b| a.uri.cmp(&b.uri));
        docs
    }
}

struct Options {
    debounce: Duration,
    check_on_change: bool,
    code_lens: bool,
}

type Out<W> = Arc<Mutex<W>>;

fn send<W: Write>(out: &Out<W>, msg: Value) {
    let _ = write_message(&mut *out.lock().unwrap(), &msg);
}

fn respond<W: Write>(out: &Out<W>, id: &Value, result: Value) {
    send(out, json!({"jsonrpc": "2.0", "id": id, "result": result}));
}

fn respond_err<W: Write>(out: &Out<W>, id: &Value, code: i64, message: &str) {
    send(
        out,
        json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}}),
    );
}

fn notify<W: Write>(out: &Out<W>, method: &str, params: Value) {
    send(
        out,
        json!({"jsonrpc": "2.0", "method": method, "params": params}),
    );
}

fn log<W: Write>(out: &Out<W>, message: &str) {
    notify(
        out,
        "window/logMessage",
        json!({"type": 3, "message": message}),
    );
}

fn worker<W: Write + Send + 'static>(
    rx: Receiver<Job>,
    out: Out<W>,
    shared: Arc<Mutex<Shared>>,
    debounce: Duration,
) {
    while let Ok(first) = rx.recv() {
        let mut batch = vec![first];
        while !batch.last().is_some_and(|j| j.immediate) {
            match rx.recv_timeout(debounce) {
                Ok(j) => batch.push(j),
                Err(_) => break,
            }
        }
        for job in batch {
            let docs = shared.lock().unwrap().snapshot(&job);
            if docs.is_empty() {
                continue;
            }
            let cancelled = || !shared.lock().unwrap().is_current(&job);
            let results = analyze_snapshot(&docs, &cancelled);
            // Check and publish under the same lock as document changes.
            // A close or edit cannot slip between this test and publication.
            let mut state = shared.lock().unwrap();
            if !state.is_current(&job) {
                continue;
            }
            for (doc, analysis) in docs.iter().zip(results) {
                for note in doc.notes.iter().chain(&analysis.notes) {
                    log(&out, note);
                }
                state.lenses.insert(doc.uri.clone(), analysis.lenses);
                notify(
                    &out,
                    "textDocument/publishDiagnostics",
                    json!({
                        "uri": doc.uri,
                        "version": doc.version,
                        "diagnostics": to_lsp_diagnostics(&analysis.diags, &doc.text),
                    }),
                );
            }
        }
    }
}

fn read_options(params: &Value) -> Options {
    let o = params.get("initializationOptions").unwrap_or(&Value::Null);
    let o = o.get("shakeits").unwrap_or(o);
    Options {
        debounce: Duration::from_millis(o.get("debounceMs").and_then(Value::as_u64).unwrap_or(400)),
        check_on_change: o
            .get("checkOnChange")
            .and_then(Value::as_bool)
            .unwrap_or(true),
        code_lens: o.get("codeLens").and_then(Value::as_bool).unwrap_or(true),
    }
}

fn capabilities(opts: &Options) -> Value {
    let mut caps = json!({
        "textDocumentSync": {"openClose": true, "change": 1, "save": {"includeText": false}},
        "codeActionProvider": {"codeActionKinds": ["quickfix"]},
        "executeCommandProvider": {"commands": [CMD_CONTEXT_PROMPT, CMD_NOOP]},
    });
    if opts.code_lens {
        caps["codeLensProvider"] = json!({"resolveProvider": false});
    }
    caps
}

/// Run the server until `exit`. Returns the process exit code.
pub fn serve<R: BufRead, W: Write + Send + 'static>(mut input: R, output: W) -> i32 {
    let out: Out<W> = Arc::new(Mutex::new(output));
    let shared = Arc::new(Mutex::new(Shared::default()));
    let (tx, rx): (Sender<Job>, Receiver<Job>) = mpsc::channel();
    let mut rx = Some(rx);
    let document = |uri: &str| shared.lock().unwrap().docs.get(uri).cloned();
    let mut opts = Options {
        debounce: Duration::from_millis(400),
        check_on_change: true,
        code_lens: true,
    };
    let mut initialized = false;
    let mut shutdown = false;
    let update = |doc: Doc, when| {
        let uri = doc.uri.clone();
        shared.lock().unwrap().update(&uri, Some(doc), when, &tx);
    };

    loop {
        let msg = match read_message(&mut input) {
            Ok(Some(m)) => m,
            _ => return if shutdown { 0 } else { 1 },
        };
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);
        let uri = params["textDocument"]["uri"]
            .as_str()
            .unwrap_or("")
            .to_string();
        match (method, id) {
            ("initialize", Some(id)) => {
                opts = read_options(&params);
                initialized = true;
                if let Some(rx) = rx.take() {
                    let (out, shared, debounce) = (out.clone(), shared.clone(), opts.debounce);
                    std::thread::spawn(move || worker(rx, out, shared, debounce));
                }
                respond(
                    &out,
                    &id,
                    json!({
                        "capabilities": capabilities(&opts),
                        "serverInfo": {"name": "shakeits", "version": env!("CARGO_PKG_VERSION")},
                    }),
                );
            }
            ("shutdown", Some(id)) => {
                shutdown = true;
                respond(&out, &id, Value::Null);
            }
            ("exit", None) => return if shutdown { 0 } else { 1 },
            (_, Some(id)) if !initialized => {
                respond_err(&out, &id, -32002, "server not initialized");
            }
            ("textDocument/codeAction", Some(id)) => {
                let range = &params["range"];
                let first = range["start"]["line"].as_u64().unwrap_or(0) as u32 + 1;
                let last = range["end"]["line"].as_u64().unwrap_or(0) as u32 + 1;
                let result = match document(&uri) {
                    Some(d) => code_actions(&uri, &d.text, d.lang, first, last),
                    None => Vec::new(),
                };
                respond(&out, &id, Value::Array(result));
            }
            ("textDocument/codeLens", Some(id)) => {
                let state = shared.lock().unwrap();
                let result: Vec<Value> = match (state.docs.get(&uri), state.lenses.get(&uri)) {
                    (Some(d), Some(ls)) if opts.code_lens => ls
                        .iter()
                        .map(|l| {
                            let mut range = line_range(&d.text, l.line);
                            range["end"] = range["start"].clone();
                            json!({"range": range, "command": {"title": l.title, "command": CMD_NOOP}})
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                respond(&out, &id, Value::Array(result));
            }
            ("workspace/executeCommand", Some(id)) => {
                let command = params["command"].as_str().unwrap_or("");
                if command == CMD_NOOP {
                    respond(&out, &id, Value::Null);
                } else if command == CMD_CONTEXT_PROMPT {
                    let args = params["arguments"].as_array().cloned().unwrap_or_default();
                    let target = args.first().and_then(Value::as_str).unwrap_or("");
                    let only = args.get(1).and_then(Value::as_str);
                    let source = document(target)
                        .map(|d| (d.text.clone(), d.lang))
                        .or_else(|| {
                            let p = uri_to_path(target)?;
                            let text = std::fs::read_to_string(&p).ok()?;
                            Some((text, Lang::from_path(&p.to_string_lossy())))
                        });
                    match source {
                        Some((text, lang)) => {
                            let label = uri_to_path(target)
                                .map_or_else(|| target.to_string(), |p| p.display().to_string());
                            respond(&out, &id, json!(context_prompts(&label, &text, lang, only)));
                        }
                        None => respond_err(
                            &out,
                            &id,
                            -32602,
                            "shakeits.contextPrompt: first argument must be an open or readable document URI",
                        ),
                    }
                } else {
                    respond_err(&out, &id, -32601, &format!("unknown command {command}"));
                }
            }
            (_, Some(id)) => respond_err(&out, &id, -32601, &format!("method not found: {method}")),
            ("textDocument/didOpen", None) => {
                let t = &params["textDocument"];
                let doc = Doc::new(
                    &uri,
                    t["version"].as_i64().unwrap_or(0),
                    t["text"].as_str().unwrap_or(""),
                    lang_for(&uri, t["languageId"].as_str().unwrap_or("")),
                );
                update(doc, Schedule::Immediate);
            }
            ("textDocument/didChange", None) => {
                let Some(doc) = document(&uri) else {
                    continue;
                };
                let version = params["textDocument"]["version"]
                    .as_i64()
                    .unwrap_or(doc.version + 1);
                // Full sync: the last change carries the whole text.
                let text = params["contentChanges"]
                    .as_array()
                    .and_then(|c| c.last())
                    .and_then(|c| c["text"].as_str())
                    .unwrap_or(&doc.text);
                let when = if opts.check_on_change {
                    Schedule::Debounce
                } else {
                    Schedule::Invalidate
                };
                update(Doc::new(&uri, version, text, doc.lang), when);
            }
            ("textDocument/didSave", None) => {
                if let Some(doc) = document(&uri) {
                    let text = params["text"].as_str().unwrap_or(&doc.text);
                    update(
                        Doc::new(&uri, doc.version, text, doc.lang),
                        Schedule::Immediate,
                    );
                }
            }
            ("textDocument/didClose", None) => {
                let mut state = shared.lock().unwrap();
                state.update(&uri, None, Schedule::Immediate, &tx);
                notify(
                    &out,
                    "textDocument/publishDiagnostics",
                    json!({"uri": uri, "diagnostics": []}),
                );
            }
            // initialized, $/cancelRequest, workspace/didChangeConfiguration, ...
            _ => {}
        }
    }
}

pub fn run(args: &[String]) -> ExitCode {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        eprintln!("shakeits lsp: Language Server over stdio (no options)");
        return ExitCode::SUCCESS;
    }
    let stdin = io::stdin();
    let code = serve(stdin.lock(), io::stdout());
    ExitCode::from(code as u8)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn framed(v: &Value) -> Vec<u8> {
        let mut buf = Vec::new();
        write_message(&mut buf, v).unwrap();
        buf
    }

    #[test]
    fn framing_round_trip() {
        let msg = json!({"jsonrpc": "2.0", "id": 1, "method": "x", "params": {"s": "héllo ✓"}});
        let mut input = Cursor::new([framed(&msg), framed(&json!({"a": 1}))].concat());
        assert_eq!(read_message(&mut input).unwrap(), Some(msg));
        assert_eq!(read_message(&mut input).unwrap(), Some(json!({"a": 1})));
        assert_eq!(read_message(&mut input).unwrap(), None);
    }

    #[test]
    fn framing_header_variants() {
        let body = br#"{"k":true}"#;
        let raw = format!(
            "content-length: {}\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n",
            body.len()
        );
        let mut input = Cursor::new([raw.as_bytes(), body].concat());
        assert_eq!(read_message(&mut input).unwrap(), Some(json!({"k": true})));
        let mut bad = Cursor::new(b"Content-Length: nope\r\n\r\n".to_vec());
        assert!(read_message(&mut bad).is_err());
        let mut short = Cursor::new(b"Content-Length: 50\r\n\r\n{}".to_vec());
        assert!(read_message(&mut short).is_err());
    }

    #[test]
    fn verdicts_map_to_severities() {
        assert_eq!(verdict_diag(3, "post", &Verdict::Proved), None);
        let u = verdict_diag(3, "post", &Verdict::Unknown("timeout".into())).unwrap();
        assert_eq!((u.line, u.severity), (3, Severity::Warning));
        assert!(u.message.contains("timeout"));
    }

    #[test]
    fn ranges_use_utf16_columns() {
        let r = line_range("a\n  é😀 x  \n", 2);
        assert_eq!(r["start"], json!({"line": 1, "character": 2}));
        // é = 1 unit, 😀 = 2, space, x
        assert_eq!(r["end"], json!({"line": 1, "character": 7}));
        let blank = line_range("a\n", 5);
        assert_eq!(blank["start"]["line"], 4);
    }

    #[test]
    fn contract_ranges_use_the_utf16_column_and_identifier_width() {
        let mut d = diag(2, Severity::Error, "contract-type", "typo".into());
        d.column = Some(8);
        let ds = to_lsp_diagnostics(&[d], "x\n😀  xs.lenght > 0");
        assert_eq!(ds[0]["range"]["start"], json!({"line": 1, "character": 7}));
        assert_eq!(ds[0]["range"]["end"], json!({"line": 1, "character": 13}));
    }

    #[test]
    fn uris_become_paths() {
        assert_eq!(
            uri_to_path("file:///tmp/a%20b/c.sts"),
            Some(PathBuf::from("/tmp/a b/c.sts"))
        );
        assert_eq!(
            uri_to_path("file:///C:/x/y.ts"),
            Some(PathBuf::from("C:/x/y.ts"))
        );
        assert_eq!(uri_to_path("untitled:Untitled-1"), None);
    }

    #[test]
    fn language_selection() {
        assert_eq!(lang_for("file:///a.sts", "typescript"), Lang::ShakeTs);
        assert_eq!(lang_for("file:///a.js", ""), Lang::JavaScript);
        assert_eq!(lang_for("untitled:1", "shakeits"), Lang::ShakeTs);
        assert_eq!(lang_for("untitled:1", "typescript"), Lang::TypeScript);
    }

    fn settings() -> Settings {
        Settings {
            z3: PathBuf::from("z3-not-needed"),
            timeout: 1,
            strict: true,
            float: false,
            require_context: false,
            typecheck: false,
            typed: false,
            project: None,
            path: None,
        }
    }

    #[test]
    fn pending_project_snapshots_expire_on_dependency_edits_and_reopen() {
        let mut state = Shared::default();
        let (tx, rx) = mpsc::channel();
        let open = |uri: &str, version, project: &str| {
            Some(Doc {
                uri: uri.to_owned(),
                version,
                lang: Lang::TypeScript,
                text: String::new(),
                settings: settings(),
                scope: Scope::Project(project.into()),
                notes: Vec::new(),
            })
        };
        state.update("entry", open("entry", 7, "a"), Schedule::Immediate, &tx);
        let single = rx.try_recv().unwrap();
        state.update("other", open("other", 1, "b"), Schedule::Immediate, &tx);
        let other = rx.try_recv().unwrap();
        assert_eq!(state.snapshot(&single).len(), 1);
        state.update("units", open("units", 1, "a"), Schedule::Immediate, &tx);
        let both = rx.try_recv().unwrap();
        assert!(state.snapshot(&single).is_empty());
        assert_eq!(state.snapshot(&both).len(), 2);

        // Simulate a job already running while a dependency is edited with
        // checkOnChange disabled. Saving must pick up the unsaved group.
        state.update("units", open("units", 2, "a"), Schedule::Invalidate, &tx);
        assert!(!state.is_current(&both));
        assert!(rx.try_recv().is_err());
        state.update("entry", open("entry", 7, "a"), Schedule::Immediate, &tx);
        let saved = rx.try_recv().unwrap();
        assert_eq!(state.snapshot(&saved)[1].version, 2);
        state.update("units", None, Schedule::Immediate, &tx);
        let closed = rx.try_recv().unwrap();
        assert_eq!(state.snapshot(&closed).len(), 1);
        state.update("units", open("units", 2, "a"), Schedule::Immediate, &tx);
        assert!(!state.is_current(&saved));
        assert!(!state.is_current(&closed));
        assert!(state.is_current(&other));
        assert_eq!(state.snapshot(&rx.try_recv().unwrap()).len(), 2);
    }

    #[test]
    fn unverified_contract_is_an_editor_error() {
        let src = "@verify\nfunction f(): number { throw 1; }";
        let a = analyze(src, Lang::ShakeTs, &settings(), &|| false);
        assert!(
            a.diags
                .iter()
                .any(|d| d.code == "skipped" && d.severity == Severity::Error)
        );
        assert!(a.lenses.is_empty());
    }

    #[test]
    fn strict_findings_become_errors() {
        let src = "export function f(x: any): number {\n  return x;\n}\n";
        let a = analyze(src, Lang::TypeScript, &settings(), &|| false);
        let d = a
            .diags
            .iter()
            .find(|d| d.code.starts_with("strict:"))
            .unwrap();
        assert_eq!((d.line, d.severity), (1, Severity::Error));
        let json = to_lsp_diagnostics(&a.diags, src);
        assert_eq!(json[0]["source"], "shakeits");
        assert_eq!(json[0]["severity"], 1);
    }

    const STALE: &str = "@context #deadbeef\nold story\n@end\nexport function f(x: number): number {\n  return x;\n}\n";

    #[test]
    fn stale_context_is_a_warning_and_stampable() {
        let mut s = settings();
        s.strict = false;
        let a = analyze(STALE, Lang::ShakeTs, &s, &|| false);
        let d = a.diags.iter().find(|d| d.code == "stale-context").unwrap();
        assert_eq!((d.line, d.severity), (1, Severity::Warning));

        let actions = code_actions("file:///f.sts", STALE, Lang::ShakeTs, 5, 5);
        assert_eq!(actions.len(), 1, "{actions:?}");
        let edit = &actions[0]["edit"]["changes"]["file:///f.sts"][0];
        assert_eq!(edit["range"]["start"], json!({"line": 0, "character": 0}));
        assert_eq!(edit["range"]["end"], json!({"line": 1, "character": 0}));
        let new_text = edit["newText"].as_str().unwrap();
        assert!(new_text.starts_with("@context #") && !new_text.contains("deadbeef"));
        // The edit equals what `context --stamp` produces.
        let module = parse_module_as(STALE, Lang::ShakeTs);
        let (stamped, _) = stamp_contexts(STALE, &module);
        assert_eq!(
            stamped,
            format!("{new_text}{}", &STALE[STALE.find('\n').unwrap() + 1..])
        );
    }

    #[test]
    fn context_prompt_command_text() {
        let p = context_prompts("f.sts", STALE, Lang::ShakeTs, None);
        assert!(p.contains("f"), "{p}");
        let none = context_prompts(
            "f.sts",
            "export function g(): number { return 1; }\n",
            Lang::ShakeTs,
            Some("zzz"),
        );
        assert!(none.starts_with("No @context"));
    }

    #[derive(Clone, Default)]
    struct Sink(Arc<Mutex<Vec<u8>>>);
    impl Write for Sink {
        fn write(&mut self, b: &[u8]) -> io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(b);
            Ok(b.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn lifecycle_and_code_action_over_the_wire() {
        let msgs = [
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"initializationOptions":{"debounceMs":0}}}),
            json!({"jsonrpc":"2.0","method":"initialized","params":{}}),
            json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///nowhere/f.sts","languageId":"shakeits","version":1,"text":STALE}}}),
            json!({"jsonrpc":"2.0","id":2,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///nowhere/f.sts"},"range":{"start":{"line":3,"character":0},"end":{"line":3,"character":0}},"context":{"diagnostics":[]}}}),
            json!({"jsonrpc":"2.0","id":3,"method":"workspace/executeCommand","params":{"command":CMD_CONTEXT_PROMPT,"arguments":["file:///nowhere/f.sts"]}}),
            json!({"jsonrpc":"2.0","id":4,"method":"nope"}),
            json!({"jsonrpc":"2.0","id":5,"method":"shutdown"}),
            json!({"jsonrpc":"2.0","method":"exit"}),
        ];
        let input: Vec<u8> = msgs.iter().flat_map(framed).collect();
        let sink = Sink::default();
        let code = serve(Cursor::new(input), sink.clone());
        assert_eq!(code, 0);
        let bytes = sink.0.lock().unwrap().clone();
        let mut r = Cursor::new(bytes);
        let mut by_id: HashMap<i64, Value> = HashMap::new();
        while let Some(m) = read_message(&mut r).unwrap() {
            if let Some(id) = m["id"].as_i64() {
                by_id.insert(id, m);
            }
        }
        assert_eq!(by_id[&1]["result"]["serverInfo"]["name"], "shakeits");
        assert_eq!(by_id[&2]["result"].as_array().unwrap().len(), 1);
        assert!(by_id[&3]["result"].as_str().unwrap().contains("f"));
        assert_eq!(by_id[&4]["error"]["code"], -32601);
        assert_eq!(by_id[&5]["result"], Value::Null);
    }

    #[test]
    fn exit_without_shutdown_is_an_error() {
        let input: Vec<u8> = framed(&json!({"jsonrpc":"2.0","method":"exit"}));
        assert_eq!(serve(Cursor::new(input), Sink::default()), 1);
    }
}
