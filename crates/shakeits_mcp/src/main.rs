//! `shakeits-mcp`: ShakeITS as a Model Context Protocol server.
//!
//! Speaks newline-delimited JSON-RPC 2.0 over stdio (protocol version
//! 2025-06-18). Synchronous: one request is handled at a time.

use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};

use serde_json::{Value, json};
use shakeits_syntax::compiler;
use shakeits_syntax::ir::{ContextStatus, FunctionDoc, Module};
use shakeits_syntax::prompts::context_prompt;
use shakeits_syntax::{Lang, parse_for_context, parse_module_as, stamp_contexts, try_build};
use shakeits_verify::{
    ProofChecker, ProofStatus, ProofSummary, Verdict, check, plan, plan_with, theorem_name, to_lean,
};

const PROTOCOL_VERSION: &str = "2025-06-18";

fn main() {
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() {
            continue;
        }
        let reply = match serde_json::from_str::<Value>(&line) {
            Ok(req) => handle(&req),
            Err(e) => Some(error(Value::Null, -32700, &format!("parse error: {e}"))),
        };
        if let Some(r) = reply
            && writeln!(out, "{r}").and_then(|_| out.flush()).is_err()
        {
            break;
        }
    }
}

fn error(id: Value, code: i64, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

/// Handle one JSON-RPC message; `None` means no reply (notifications).
fn handle(req: &Value) -> Option<Value> {
    let method = req.get("method").and_then(Value::as_str);
    let Some(id) = req.get("id").cloned() else {
        return None; // notification (or garbage): never answered
    };
    let Some(method) = method else {
        return Some(error(id, -32600, "invalid request"));
    };
    let result = match method {
        "initialize" => json!({
            "protocolVersion": PROTOCOL_VERSION,
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "shakeits-mcp", "version": env!("CARGO_PKG_VERSION")},
            "instructions": "Prove TypeScript/JavaScript functions meet their @requires/@ensures contracts, and keep each function's @context up to date."
        }),
        "ping" => json!({}),
        "tools/list" => json!({"tools": tool_list()}),
        "tools/call" => {
            let params = req.get("params").cloned().unwrap_or(Value::Null);
            let name = params.get("name").and_then(Value::as_str).unwrap_or("");
            let args = params
                .get("arguments")
                .cloned()
                .unwrap_or_else(|| json!({}));
            match call_tool(name, &args) {
                Ok((text, structured)) => {
                    let mut r =
                        json!({"content": [{"type": "text", "text": text}], "isError": false});
                    if let Some(s) = structured {
                        r["structuredContent"] = s;
                    }
                    r
                }
                Err(msg) => json!({"content": [{"type": "text", "text": msg}], "isError": true}),
            }
        }
        _ => return Some(error(id, -32601, &format!("method not found: {method}"))),
    };
    Some(json!({"jsonrpc": "2.0", "id": id, "result": result}))
}

fn tool_list() -> Value {
    let input = |extra: Value, with_source: bool| {
        let mut props = json!({
            "path": {"type": "string", "description": "Path to a .sts, .ts or .js file. The language is picked from the extension."}
        });
        if with_source {
            props["source"] = json!({"type": "string", "description": "Inline source text, used instead of `path`."});
            props["lang"] = json!({"type": "string", "enum": ["sts", "ts", "js"], "description": "Language of `source` (default: sts)."});
        }
        for (k, v) in extra.as_object().into_iter().flatten() {
            props[k] = v.clone();
        }
        json!({"type": "object", "properties": props})
    };
    let verification = |extra: Value| {
        let mut schema = input(extra, true);
        let props = &mut schema["properties"];
        props["typed"] = json!({"type": "boolean", "description": "Use shakeits-tsc to resolve imports and inferred signatures and check contracts before verification. Defaults to false."});
        props["project"] = json!({"type": "string", "minLength": 1, "description": "Path to a strict tsconfig.json. Implies typed and requires path, even for inline source."});
        props["buffers"] = json!({
            "type": "array", "minItems": 1,
            "description": "Additional unsaved project roots for type resolution. Requires project and path. Paths are relative to the server's working directory. Only the main path supplies proof obligations.",
            "items": {
                "type": "object", "required": ["path", "source"], "additionalProperties": false,
                "properties": {
                    "path": {"type": "string", "minLength": 1, "description": "Distinct source path. Its extension determines the language."},
                    "source": {"type": "string", "description": "Complete unsaved source text."}
                }
            }
        });
        props["source"]["description"] = json!(
            "Inline text. In typed mode, path supplies its location for imports without reading or writing the source file. Without path, the virtual file is __shakeits_mcp.sts, .ts or .js in the working directory."
        );
        schema["dependentRequired"] = json!({"buffers": ["project", "path"]});
        schema
    };
    let solver = json!({
        "z3": {"type": "string", "description": "Path to the z3 binary (default: $SHAKEITS_Z3 or `z3` on PATH)."},
        "timeout": {"type": "integer", "minimum": 1, "description": "Per-obligation solver timeout in seconds (default 10)."},
        "strict": {"type": "boolean", "description": "Also report TypeScript holes (any, `as` casts, non-null `!` other than `xs[i]!`, @ts-ignore, eval, declare) as failures. Default false."},
        "float": {"type": "boolean", "description": "Model `number` as an IEEE 754 double (NaN, Infinity, rounding, no division-by-zero obligation) instead of a mathematical real. Default false."}
    });
    let lean = json!({
        "lean": {"type": "boolean", "description": "Also return each obligation Z3 did not prove (refuted ones too, marked) as a Lean 4 theorem with `sorry`, in `structuredContent.lean` and appended to the text."},
        "lean_all": {"type": "boolean", "description": "With `lean`, include proved obligations as well."}
    });
    let mut check_props = solver.as_object().cloned().unwrap_or_default();
    check_props.extend(lean.as_object().cloned().unwrap_or_default());
    json!([
        {
            "name": "shakeits_check",
            "description": "Prove each function with a contract meets its @requires/@ensures (plus bounds, division and assert checks) using Z3. Returns each obligation's verdict, line, description and counterexample, plus @context staleness. With `strict`, also returns the TypeScript holes found in the file.",
            "inputSchema": verification(Value::Object(check_props))
        },
        {
            "name": "shakeits_build",
            "description": "Turn .sts source into plain TypeScript (contract lines blanked out, line numbers kept).",
            "inputSchema": input(json!({}), true)
        },
        {
            "name": "shakeits_context_status",
            "description": "List each function's @context status (missing, unstamped, fresh, stale) and code fingerprint.",
            "inputSchema": input(json!({}), true)
        },
        {
            "name": "shakeits_context_prompt",
            "description": "Return a prompt asking an LLM to write or update the @context of every function whose context is missing or stale.",
            "inputSchema": input(json!({}), true)
        },
        {
            "name": "shakeits_lean_check",
            "description": "Check finished Lean 4 proofs of exported obligations back. `dir` is the Lake project written by shakeits_check with `lean`/--emit-lean. For each obligation of the source it regenerates the theorem statement and requires the proof file to state exactly that, rejects sorry/admit/axiom/unsafe/native_decide/implemented_by, and (when `lake` is on PATH) runs Lean and requires only the standard axioms. Status per obligation: proved, sorry, statement-mismatch, forbidden, lean-error, missing, not-exportable, unchecked.",
            "inputSchema": verification(json!({
                "dir": {"type": "string", "description": "Lake project directory holding Obligations/*.lean."},
                "require_lean": {"type": "boolean", "description": "Treat a missing `lake` as an error (default false: the textual checks still run and proofs are reported `unchecked`)."}
            }))
        },
        {
            "name": "shakeits_lean_prove",
            "description": "Try arithmetic tactics on untouched exported Lean placeholders in a trusted Lake project. Runs lake and replaces only successful, checked placeholders. Leaves hand-written proofs for shakeits_lean_check. Refuted goals and failed attempts stay unproved. Returns ok=false if no automatic proof passes.",
            "inputSchema": verification(json!({
                "dir": {"type": "string", "description": "Trusted Lake project with Mathlib and exported Obligations/*.lean."}
            }))
        },
        {
            "name": "shakeits_stamp",
            "description": "Stamp every reviewed @context in the file with the current code fingerprint (rewrites the file). Returns the stamped function names.",
            "inputSchema": input(json!({}), false)
        }
    ])
}

struct Input {
    label: String,
    src: String,
    lang: Lang,
}

fn load(args: &Value) -> Result<Input, String> {
    if let Some(path) = args.get("path").and_then(Value::as_str) {
        let src = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        return Ok(Input {
            label: path.to_string(),
            src,
            lang: Lang::from_path(path),
        });
    }
    let Some(src) = args.get("source").and_then(Value::as_str) else {
        return Err("give either `path` or `source` (with `lang`)".into());
    };
    let lang = language(args.get("lang").and_then(Value::as_str).unwrap_or("sts"))?;
    let label = match lang {
        Lang::ShakeTs => "<source>.sts",
        Lang::TypeScript => "<source>.ts",
        Lang::JavaScript => "<source>.js",
    };
    Ok(Input {
        label: label.into(),
        src: src.to_string(),
        lang,
    })
}

fn language(name: &str) -> Result<Lang, String> {
    match name {
        "sts" => Ok(Lang::ShakeTs),
        "ts" => Ok(Lang::TypeScript),
        "js" => Ok(Lang::JavaScript),
        other => Err(format!("unknown lang `{other}` (use sts, ts or js)")),
    }
}

type ToolResult = Result<(String, Option<Value>), String>;

struct TypedInput<'a> {
    input: Input,
    project: Option<&'a Path>,
    buffers: Vec<(String, String, Lang)>,
}

fn extra_buffers(value: &Value) -> Result<Vec<(String, String, Lang)>, String> {
    let buffers = value
        .as_array()
        .filter(|items| !items.is_empty())
        .ok_or("`buffers` must be a nonempty array of {path, source} objects")?;
    let mut inputs = Vec::with_capacity(buffers.len());
    for (index, item) in buffers.iter().enumerate() {
        let path = item
            .get("path")
            .and_then(Value::as_str)
            .filter(|p| !p.trim().is_empty())
            .ok_or_else(|| format!("`buffers[{index}].path` must be a nonempty file path"))?;
        let source = item
            .get("source")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("`buffers[{index}].source` must be a string"))?;
        if item.as_object().is_some_and(|obj| obj.len() != 2) {
            return Err(format!(
                "`buffers[{index}]` accepts only `path` and `source`"
            ));
        }
        inputs.push((path.to_owned(), source.to_owned(), Lang::from_path(path)));
    }
    Ok(inputs)
}

/// A typed inline buffer can live at a real source path. The path anchors
/// imports and never becomes an output file.
fn typed_input(args: &Value) -> Result<Option<TypedInput<'_>>, String> {
    let project = match args.get("project") {
        None => None,
        Some(Value::String(p)) if !p.trim().is_empty() => Some(Path::new(p)),
        Some(_) => return Err("`project` must be a nonempty tsconfig path".into()),
    };
    let buffers = match args.get("buffers") {
        None => Vec::new(),
        Some(_) if project.is_none() => {
            return Err("`buffers` requires `project` and `path`".into());
        }
        Some(value) => extra_buffers(value)?,
    };
    match args.get("typed") {
        None | Some(Value::Bool(false)) if project.is_none() => return Ok(None),
        Some(Value::Bool(false)) => return Err("`project` conflicts with `typed: false`".into()),
        Some(Value::Bool(true)) | None => {}
        Some(_) => return Err("`typed` must be a boolean".into()),
    }
    let path = match args.get("path") {
        None if project.is_some() => return Err("`project` requires a source `path`".into()),
        None => None,
        Some(Value::String(p)) if !p.trim().is_empty() => Some(p.as_str()),
        Some(_) => return Err("`path` must be a nonempty file path".into()),
    };
    let lang = match args.get("lang") {
        Some(Value::String(s)) => language(s)?,
        Some(_) => return Err("`lang` must be sts, ts or js".into()),
        None => path.map_or(Lang::ShakeTs, Lang::from_path),
    };
    if path.is_some_and(|p| Lang::from_path(p) != lang) {
        return Err("`lang` must match the extension of `path`".into());
    }
    let input = match args.get("source") {
        Some(Value::String(src)) => Input {
            label: path
                .unwrap_or(match lang {
                    Lang::ShakeTs => "__shakeits_mcp.sts",
                    Lang::TypeScript => "__shakeits_mcp.ts",
                    Lang::JavaScript => "__shakeits_mcp.js",
                })
                .into(),
            src: src.clone(),
            lang,
        },
        Some(_) => return Err("`source` must be a string".into()),
        None => load(args)?,
    };
    Ok(Some(TypedInput {
        input,
        project,
        buffers,
    }))
}

// The compiler may report only the files with errors, including a dependency
// outside the supplied buffers. Collect all diagnostics before selecting the
// main module. Never substitute the first returned file for the requested one.
fn analyses(
    input: &Input,
    project: Option<&Path>,
    mut buffers: Vec<(String, String, Lang)>,
) -> Result<Vec<(String, compiler::Analysis)>, String> {
    if let Some(config) = project
        && !buffers.is_empty()
    {
        buffers.insert(0, (input.label.clone(), input.src.clone(), input.lang));
        return Ok(compiler::analyze_buffers(config, buffers)?
            .into_iter()
            .map(|f| (f.path, f.analysis))
            .collect());
    }
    let analysis = compiler::analyze(Path::new(&input.label), &input.src, input.lang, project)?;
    Ok(vec![(input.label.clone(), analysis)])
}

fn verify(name: &str, args: &Value) -> ToolResult {
    let lean_dir = if name == "shakeits_check" {
        None
    } else {
        Some(args["dir"].as_str().ok_or("Lean tools need `dir`")?)
    };
    let (i, module) = if let Some(TypedInput {
        input,
        project,
        buffers,
    }) = typed_input(args)?
    {
        let files =
            analyses(&input, project, buffers).map_err(|e| format!("{}: {e}", input.label))?;
        if files
            .iter()
            .any(|(_, a)| !a.issues.is_empty() || !a.module.errors.is_empty())
        {
            return Ok(typed_failure(name, args, &input, &files));
        }
        let (_, analysis) = files
            .into_iter()
            .find(|(path, _)| *path == input.label)
            .ok_or_else(|| {
                format!(
                    "{}: missing compiler analysis for the requested path",
                    input.label
                )
            })?;
        (input, analysis.module)
    } else {
        let input = load(args)?;
        let module = parse_module_as(&input.src, input.lang);
        (input, module)
    };
    match lean_dir {
        None => tool_check(args, i, module),
        Some(dir) => tool_lean(args, dir, name == "shakeits_lean_prove", i, module),
    }
}

// Keep compiler diagnostics in both MCP representations without invoking
// Z3, Lean or the proof exporter on an ill-typed module.
fn typed_failure(
    name: &str,
    args: &Value,
    input: &Input,
    files: &[(String, compiler::Analysis)],
) -> (String, Option<Value>) {
    let file = &input.label;
    let mut text = file.to_string();
    let mut errors = Vec::new();
    for (path, analysis) in files {
        let start = errors.len();
        for e in &analysis.issues {
            text.push_str(&format!(
                "\n  ✗ {path}:{}:{}: {}",
                e.line, e.column, e.message
            ));
            errors.push(json!({"line": e.line, "column": e.column, "message": e.message}));
        }
        for e in &analysis.module.errors {
            text.push_str(&format!("\n  ! {path}:{}: {}", e.line, e.message));
            errors.push(json!({"line": e.line, "message": e.message}));
        }
        if args.get("buffers").is_some() {
            for error in &mut errors[start..] {
                error["path"] = json!(path);
            }
        }
    }
    let mut report = json!({"file": file, "ok": false, "errors": errors});
    if name == "shakeits_check" {
        let strict = strict_report(args, input, &mut text);
        report["summary"] =
            json!({"proved": 0, "failed": errors.len() + strict.len(), "unknown": 0, "skipped": 0});
        report["functions"] = json!([]);
        report["contexts_needing_work"] = json!([]);
        report["strict"] = Value::Array(strict);
        if args["lean"] == true {
            report["lean"] = json!([]);
        }
    } else {
        report["obligations"] = json!([]);
        report["summary"] = json!({"proved": 0, "rejected": 0, "generated": 0,
            "preserved": 0, "sorry": 0, "missing": 0, "unchecked": 0});
    }
    (text, Some(report))
}

fn call_tool(name: &str, args: &Value) -> ToolResult {
    match name {
        "shakeits_check" | "shakeits_lean_check" | "shakeits_lean_prove" => verify(name, args),
        "shakeits_build" => {
            let i = load(args)?;
            if i.lang != Lang::ShakeTs {
                return Err("shakeits_build takes .sts source (use lang \"sts\")".into());
            }
            let ts = try_build(&i.src).map_err(|e| format!("{}:{e}", i.label))?;
            Ok((ts.clone(), Some(json!({"typescript": ts}))))
        }
        "shakeits_context_status" => tool_context_status(args),
        "shakeits_context_prompt" => {
            let i = load(args)?;
            let module =
                parse_for_context(&i.src, i.lang).map_err(|e| format!("{}: {e}", i.label))?;
            let text: String = module
                .docs
                .iter()
                .filter(|d| needs_context(d))
                .map(|d| context_prompt(&i.label, i.lang, d))
                .collect();
            let text = if text.is_empty() {
                "Every @context is present and not stale: nothing to write.".to_string()
            } else {
                text
            };
            Ok((text.clone(), Some(json!({"prompt": text}))))
        }
        "shakeits_stamp" => {
            let Some(path) = args.get("path").and_then(Value::as_str) else {
                return Err("shakeits_stamp needs `path`".into());
            };
            let i = load(&json!({"path": path}))?;
            let module =
                parse_for_context(&i.src, i.lang).map_err(|e| format!("{}: {e}", i.label))?;
            let (new_src, stamped) = stamp_contexts(&i.src, &module);
            if !stamped.is_empty() {
                std::fs::write(path, new_src).map_err(|e| format!("{path}: {e}"))?;
            }
            let text = if stamped.is_empty() {
                format!("{path}: nothing to stamp")
            } else {
                format!("{path}: stamped {}", stamped.join(", "))
            };
            Ok((text, Some(json!({"path": path, "stamped": stamped}))))
        }
        other => Err(format!("unknown tool `{other}`")),
    }
}

fn tool_lean(args: &Value, dir: &str, automatic: bool, i: Input, module: Module) -> ToolResult {
    let require = args
        .get("require_lean")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    if let Some(e) = module.errors.first() {
        return Err(format!("{}:{}: {}", i.label, e.line, e.message));
    }
    let mut checker = ProofChecker::new(Path::new(dir));
    let lean = checker.lean_available();
    if require && !lean {
        return Err("`lake` not found on PATH (require_lean is set)".into());
    }
    let mut text = i.label.clone();
    if !lean {
        text.push_str(
            "\n  note: `lake` not found on PATH; textual checks only, nothing counts as proved",
        );
    }
    let mut obs = Vec::new();
    let mut summary = ProofSummary::default();
    let mut errors = Vec::new();
    for f in plan(&module) {
        let obligations = match f.obligations {
            Ok(obs) => obs,
            Err(e) => {
                let msg = format!("{}:{}: {} skipped: {}", i.label, e.line, f.name, e.message);
                text.push_str(&format!("\n  {msg}"));
                errors.push(msg);
                continue;
            }
        };
        for (n, ob) in obligations.iter().enumerate() {
            let st = if automatic {
                checker.prove(&f.name, n, ob)
            } else {
                checker.check(&f.name, n, ob)
            };
            summary.record(&st);
            text.push_str(&format!(
                "\n  {} obligation {} (line {}: {}): {}",
                f.name,
                n + 1,
                ob.line,
                ob.what,
                st.describe()
            ));
            obs.push(json!({
                "function": f.name, "obligation": n + 1, "line": ob.line, "what": ob.what,
                "status": st.label(), "detail": st.describe(), "generated": st == ProofStatus::Generated
            }));
        }
    }
    let ok = errors.is_empty() && summary.ok(automatic);
    let ProofSummary {
        proved,
        generated,
        preserved,
        sorry,
        missing,
        rejected,
        unchecked,
    } = summary;
    text.push_str(&format!("\n\n{proved} proved in Lean, {rejected} rejected"));
    if automatic {
        text.push_str(&format!(
            ", {generated} automatic proofs saved, {preserved} existing proofs preserved"
        ));
    }
    Ok((
        text,
        Some(json!({
            "file": i.label, "ok": ok, "lean_available": lean,
            "summary": {"proved": proved, "rejected": rejected, "generated": generated,
                        "preserved": preserved, "sorry": sorry, "missing": missing, "unchecked": unchecked},
            "errors": errors, "obligations": obs
        })),
    ))
}

fn needs_context(d: &FunctionDoc) -> bool {
    matches!(
        d.context_status(),
        ContextStatus::Missing | ContextStatus::Stale { .. }
    )
}

fn status_json(d: &FunctionDoc) -> Value {
    let (status, stamp) = match d.context_status() {
        ContextStatus::Missing => ("missing", None),
        ContextStatus::Unstamped => ("unstamped", None),
        ContextStatus::Fresh => ("fresh", None),
        ContextStatus::Stale { stamp } => ("stale", Some(stamp)),
    };
    json!({
        "name": d.name, "line": d.line, "status": status,
        "fingerprint": d.fingerprint, "stamp": stamp
    })
}

fn tool_context_status(args: &Value) -> ToolResult {
    let i = load(args)?;
    let module = parse_for_context(&i.src, i.lang).map_err(|e| format!("{}: {e}", i.label))?;
    let mut text = i.label.clone();
    let mut fns = Vec::new();
    for d in &module.docs {
        let j = status_json(d);
        text.push_str(&format!(
            "\n  {}:{} {}: {} (#{})",
            i.label,
            d.line,
            d.name,
            j["status"].as_str().unwrap_or(""),
            d.fingerprint
        ));
        fns.push(j);
    }
    Ok((text, Some(json!({"file": i.label, "functions": fns}))))
}

/// A `z3` next to this binary (the release archives bundle one), else `z3` on `PATH`.
fn default_z3() -> String {
    let name = if cfg!(windows) { "z3.exe" } else { "z3" };
    std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(|d| d.join(name)))
        .filter(|p| p.is_file())
        .map_or_else(|| "z3".into(), |p| p.to_string_lossy().into_owned())
}

fn strict_report(args: &Value, i: &Input, text: &mut String) -> Vec<Value> {
    let mut findings = Vec::new();
    if args["strict"] == true {
        for f in shakeits_syntax::strict::strict_findings(&i.src, i.lang) {
            text.push_str(&format!(
                "\n  ✗ {}:{}: [{}] {}",
                i.label, f.line, f.rule, f.message
            ));
            findings.push(json!({"line": f.line, "rule": f.rule, "message": f.message}));
        }
    }
    findings
}

fn tool_check(args: &Value, i: Input, module: Module) -> ToolResult {
    let z3 = PathBuf::from(
        args.get("z3")
            .and_then(Value::as_str)
            .map(str::to_string)
            .or_else(|| std::env::var("SHAKEITS_Z3").ok())
            .unwrap_or_else(default_z3),
    );
    let timeout = args.get("timeout").and_then(Value::as_u64).unwrap_or(10) as u32;
    let float = args.get("float").and_then(Value::as_bool).unwrap_or(false);
    let want_lean = args.get("lean").and_then(Value::as_bool).unwrap_or(false);
    let lean_all = args
        .get("lean_all")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let mut lean_out: Vec<Value> = Vec::new();
    let mut lean_names = shakeits_verify::ExportNames::default();
    let mut lean_text = String::new();
    let file = &i.label;
    let (mut proved, mut failed, mut unknown, mut skipped) = (0u32, 0u32, 0u32, 0u32);
    let mut text = file.clone();
    let mut errors = Vec::new();
    for e in &module.errors {
        text.push_str(&format!("\n  ! {file}:{}: {}", e.line, e.message));
        errors.push(json!({"line": e.line, "message": e.message}));
        failed += 1;
    }
    let strict_findings = strict_report(args, &i, &mut text);
    failed += strict_findings.len() as u32;
    let mut functions = Vec::new();
    for f in plan_with(&module, shakeits_verify::Options { float }) {
        let context = module
            .docs
            .iter()
            .find(|d| d.name == f.name)
            .map(status_json);
        let obligations = match f.obligations {
            Err(e) => {
                skipped += 1;
                text.push_str(&format!(
                    "\n  - {} skipped: {file}:{}: {}",
                    f.name, e.line, e.message
                ));
                functions.push(json!({
                    "name": f.name, "line": f.line, "status": "skipped",
                    "reason": e.message, "reason_line": e.line,
                    "obligations": [], "context": context
                }));
                continue;
            }
            Ok(o) => o,
        };
        let mut ok = true;
        let mut details = String::new();
        let mut obs = Vec::new();
        for (n, ob) in obligations.iter().enumerate() {
            let result = check(ob, &z3, timeout);
            if want_lean && (lean_all || result != Verdict::Proved) {
                let name = lean_names.claim(theorem_name(&f.name, n + 1));
                let note = match &result {
                    Verdict::Proved => "Z3 proved this obligation; exported for completeness.".to_string(),
                    Verdict::Refuted(_) => "REFUTED: Z3 found a counterexample, so this statement is false and has no proof. Fix the code or its contract.".to_string(),
                    Verdict::Unknown(why) => format!("Z3 could not decide this obligation: {why}."),
                };
                match to_lean(ob, &name, &note) {
                    Ok(t) => {
                        lean_text.push_str(&format!("\n\n-- Obligations/{name}.lean\n{t}"));
                        lean_out.push(
                            json!({"name": name, "function": f.name, "line": ob.line, "text": t}),
                        );
                    }
                    Err(e) => {
                        lean_text.push_str(&format!("\n\n-- {name}: not exportable to Lean: {e}"))
                    }
                }
            }
            let (verdict, cex, reason) = match result {
                Verdict::Proved => {
                    proved += 1;
                    ("proved", Value::Null, Value::Null)
                }
                Verdict::Refuted(model) => {
                    ok = false;
                    failed += 1;
                    let m: serde_json::Map<String, Value> =
                        model.iter().map(|(k, v)| (k.clone(), json!(v))).collect();
                    let s: Vec<String> = model.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                    details.push_str(&format!(
                        "\n      ✗ {file}:{}: {} — counterexample: {}",
                        ob.line,
                        ob.what,
                        s.join(", ")
                    ));
                    ("refuted", Value::Object(m), Value::Null)
                }
                Verdict::Unknown(why) => {
                    ok = false;
                    unknown += 1;
                    details.push_str(&format!(
                        "\n      ? {file}:{}: {} — {why}",
                        ob.line, ob.what
                    ));
                    ("unknown", Value::Null, json!(why))
                }
            };
            obs.push(json!({
                "line": ob.line, "description": ob.what, "verdict": verdict,
                "counterexample": cex, "reason": reason
            }));
        }
        let terminates = ok && (f.loops > 0 || f.recursive) && f.terminates;
        text.push_str(&format!(
            "\n  {} {} ({} obligations{}){details}",
            if ok { "✓" } else { "✗" },
            f.name,
            obligations.len(),
            if terminates { ", terminates" } else { "" }
        ));
        functions.push(json!({
            "name": f.name, "line": f.line,
            "status": if ok { "proved" } else { "failed" },
            "obligations": obs, "context": context, "terminates": terminates
        }));
    }
    let mut stale = Vec::new();
    for d in module.docs.iter().filter(|d| needs_context(d)) {
        let j = status_json(d);
        if j["status"] == "stale" {
            text.push_str(&format!(
                "\n  ⚠ {} {file}:{}: @context is stale (stamped #{}, code is now #{})",
                d.name,
                d.line,
                j["stamp"].as_str().unwrap_or(""),
                d.fingerprint
            ));
        }
        stale.push(j);
    }
    text.push_str(&format!(
        "\n\n{proved} proved, {failed} failed, {unknown} unknown, {skipped} functions skipped"
    ));
    text.push_str(&lean_text);
    let mut structured = json!({
        "file": file,
        "ok": failed == 0 && unknown == 0 && skipped == 0,
        "summary": {"proved": proved, "failed": failed, "unknown": unknown, "skipped": skipped},
        "errors": errors,
        "strict": strict_findings,
        "functions": functions,
        "contexts_needing_work": stale
    });
    if want_lean {
        structured["lean"] = Value::Array(lean_out);
    }
    Ok((text, Some(structured)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rpc(method: &str, params: Value) -> Value {
        handle(&json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})).unwrap()
    }

    fn z3_available() -> bool {
        std::process::Command::new("z3")
            .arg("--version")
            .output()
            .is_ok()
    }

    fn check_source(src: &str) -> Value {
        rpc(
            "tools/call",
            json!({"name": "shakeits_check", "arguments": {"source": src, "lang": "sts"}}),
        )["result"]
            .clone()
    }

    #[test]
    fn skipped_contract_is_not_a_success() {
        let src = "@verify\nfunction f(): number { throw 1; }";
        let r = check_source(src);
        let report = &r["structuredContent"];
        assert_eq!(report["ok"], false);
        assert_eq!(report["functions"][0]["status"], "skipped");
        assert_eq!(report["summary"]["skipped"], 1);
        assert_eq!(report["summary"]["failed"], 0);
    }

    #[test]
    fn initialize_reports_version_and_tools_capability() {
        let r = rpc("initialize", json!({}));
        assert_eq!(r["result"]["protocolVersion"], PROTOCOL_VERSION);
        assert!(r["result"]["capabilities"]["tools"].is_object());
    }

    #[test]
    fn notifications_get_no_reply() {
        assert!(
            handle(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"})).is_none()
        );
    }

    #[test]
    fn ping_and_unknown_method() {
        assert_eq!(rpc("ping", json!({}))["result"], json!({}));
        assert_eq!(rpc("nope", json!({}))["error"]["code"], -32601);
    }

    #[test]
    fn tools_list_names() {
        let r = rpc("tools/list", json!({}));
        let names: Vec<&str> = r["result"]["tools"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| t["name"].as_str().unwrap())
            .collect();
        assert_eq!(
            names,
            [
                "shakeits_check",
                "shakeits_build",
                "shakeits_context_status",
                "shakeits_context_prompt",
                "shakeits_lean_check",
                "shakeits_lean_prove",
                "shakeits_stamp"
            ]
        );
    }

    #[test]
    fn only_verification_tools_advertise_compiler_options() {
        for tool in tool_list().as_array().unwrap() {
            let props = &tool["inputSchema"]["properties"];
            if matches!(
                tool["name"].as_str().unwrap(),
                "shakeits_check" | "shakeits_lean_check" | "shakeits_lean_prove"
            ) {
                assert_eq!(props["typed"]["type"], "boolean");
                assert_eq!(props["project"]["type"], "string");
                assert_eq!(props["buffers"]["type"], "array");
                assert_eq!(props["buffers"]["minItems"], 1);
                assert_eq!(
                    props["buffers"]["items"]["required"],
                    json!(["path", "source"])
                );
                assert_eq!(
                    tool["inputSchema"]["dependentRequired"]["buffers"],
                    json!(["project", "path"])
                );
            } else {
                assert!(props.get("typed").is_none() && props.get("project").is_none());
                assert!(props.get("buffers").is_none());
            }
        }
    }

    #[test]
    fn typed_buffers_use_the_original_path_for_imports() {
        let args = json!({"source": "new text", "path": "src/module.mjs", "project": "configs/tsconfig.json"});
        let typed = typed_input(&args).unwrap().unwrap();
        assert_eq!(typed.input.label, "src/module.mjs");
        assert_eq!(typed.input.src, "new text");
        assert_eq!(typed.input.lang, Lang::JavaScript);
        assert_eq!(typed.project, Some(Path::new("configs/tsconfig.json")));
        assert!(typed.buffers.is_empty());
        let mut args = args;
        args["buffers"] = json!([
            {"path":"lib/first.sts","source":"type N = number;"},
            {"path":"lib/second.mts","source":""},
            {"path":"lib/third.cjs","source":"// JS"}
        ]);
        let typed = typed_input(&args).unwrap().unwrap();
        assert_eq!(
            typed.buffers,
            [
                (
                    "lib/first.sts".into(),
                    "type N = number;".into(),
                    Lang::ShakeTs
                ),
                ("lib/second.mts".into(), String::new(), Lang::TypeScript),
                ("lib/third.cjs".into(), "// JS".into(), Lang::JavaScript),
            ]
        );
        for lang in ["sts", "ts", "js"] {
            let args = json!({"source": "", "lang": lang, "typed": true});
            let typed = typed_input(&args).unwrap().unwrap();
            assert_eq!(typed.input.label, format!("__shakeits_mcp.{lang}"));
            assert!(typed.project.is_none());
        }
        assert!(typed_input(&json!({"source": ""})).unwrap().is_none());
        assert!(
            typed_input(&json!({"source": "", "typed": false}))
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn project_buffers_require_a_project_path_and_explicit_source_text() {
        let mut args = json!({"source":"", "buffers":[{"path":"extra.ts","source":""}]});
        assert!(typed_input(&args).is_err());
        args["project"] = json!("tsconfig.json");
        assert!(typed_input(&args).is_err());
        args["path"] = json!("target.sts");
        for invalid in [
            json!(null),
            json!({}),
            json!([]),
            json!([null]),
            json!([{"path":"  ", "source":""}]),
            json!([{"path":"lib.ts"}]),
            json!([{"path":"lib.ts", "source":42}]),
            json!([{"path":"lib.ts", "source":"", "lang":"js"}]),
        ] {
            args["buffers"] = invalid;
            assert!(
                matches!(typed_input(&args), Err(msg) if msg.contains("buffers")),
                "{args}"
            );
        }
    }

    #[test]
    fn invalid_compiler_arguments_are_tool_errors() {
        for mut args in [
            json!({"typed": "false"}),
            json!({"typed": false, "project": "tsconfig.json", "path": "src.ts"}),
            json!({"project": "tsconfig.json"}),
            json!({"project": ""}),
            json!({"project": true}),
            json!({"typed": true, "path": "src.ts", "lang": "js"}),
            json!({"typed": true, "source": false, "path": "src.ts"}),
            json!({"typed": true, "path": ""}),
        ] {
            if args.get("source").is_none() {
                args["source"] = json!("");
            }
            args["dir"] = json!("proofs");
            for name in [
                "shakeits_check",
                "shakeits_lean_check",
                "shakeits_lean_prove",
            ] {
                let r = rpc("tools/call", json!({"name": name, "arguments": args}));
                assert_eq!(r["result"]["isError"], true, "{r}");
            }
        }
    }

    #[test]
    fn typed_errors_preserve_positions_and_block_proofs() {
        let analysis = compiler::Analysis {
            module: Module::default(),
            issues: vec![
                compiler::Issue {
                    line: 2,
                    column: 17,
                    message: "TS2551: typo".into(),
                },
                compiler::Issue {
                    line: 4,
                    column: 31,
                    message: "TS2339: missing".into(),
                },
            ],
        };
        let args = json!({"typed": true, "source": "let n: any = 0;", "lang": "ts", "strict": true, "lean": true, "lean_all": true});
        let i = typed_input(&args).unwrap().unwrap().input;
        let files = [(i.label.clone(), analysis)];
        for name in [
            "shakeits_check",
            "shakeits_lean_check",
            "shakeits_lean_prove",
        ] {
            let (text, structured) = typed_failure(name, &args, &i, &files);
            let report = structured.unwrap();
            assert!(text.contains("__shakeits_mcp.ts:2:17: TS2551"));
            assert!(text.contains("__shakeits_mcp.ts:4:31: TS2339"));
            assert_eq!(report["ok"], false);
            assert_eq!(
                report["errors"][1],
                json!({"line":4, "column":31, "message":"TS2339: missing"})
            );
            assert_eq!(report["summary"]["proved"], 0);
            if name == "shakeits_check" {
                assert_eq!(report["functions"], json!([]));
                assert_eq!(report["lean"], json!([]));
                assert_eq!(report["strict"][0]["rule"], "no-any");
                assert_eq!(report["summary"]["failed"], 3);
            } else {
                assert_eq!(report["obligations"], json!([]));
                assert_eq!(report["summary"]["generated"], 0);
            }
        }
    }

    #[test]
    fn tool_errors_are_results() {
        let r = rpc(
            "tools/call",
            json!({"name": "shakeits_check", "arguments": {}}),
        );
        assert_eq!(r["result"]["isError"], true);
        let r = rpc("tools/call", json!({"name": "nope", "arguments": {}}));
        assert_eq!(r["result"]["isError"], true);
    }

    #[test]
    fn check_proves_good_source() {
        if !z3_available() {
            eprintln!("z3 not found: skipping");
            return;
        }
        let r = check_source(
            "@requires 0 <= x\n@ensures result >= x\nfunction f(x: number): number {\n  return x + 1;\n}\n",
        );
        assert_eq!(r["isError"], false);
        assert_eq!(r["structuredContent"]["ok"], true);
        assert_eq!(r["structuredContent"]["functions"][0]["status"], "proved");
    }

    #[test]
    fn strict_flag_reports_holes_without_z3() {
        let call = |strict: Option<bool>| {
            let mut args = json!({"source": "let x: any = 1;\n", "lang": "ts"});
            if let Some(v) = strict {
                args["strict"] = json!(v);
            }
            rpc(
                "tools/call",
                json!({"name": "shakeits_check", "arguments": args}),
            )
        };
        let off = call(None);
        assert_eq!(off["result"]["structuredContent"]["strict"], json!([]));
        assert_eq!(off["result"]["structuredContent"]["ok"], true);
        let on = call(Some(true));
        let s = &on["result"]["structuredContent"];
        assert_eq!(s["ok"], false);
        assert_eq!(s["strict"][0]["rule"], "no-any");
        assert_eq!(s["strict"][0]["line"], 1);
    }

    #[test]
    fn check_refutes_bad_source() {
        if !z3_available() {
            eprintln!("z3 not found: skipping");
            return;
        }
        let r =
            check_source("@ensures result > x\nfunction f(x: number): number {\n  return x;\n}\n");
        assert_eq!(r["isError"], false);
        let s = &r["structuredContent"];
        assert_eq!(s["ok"], false);
        assert_eq!(s["functions"][0]["status"], "failed");
        assert_eq!(s["functions"][0]["obligations"][0]["verdict"], "refuted");
        assert!(s["functions"][0]["obligations"][0]["counterexample"].is_object());
        assert!(
            r["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("counterexample")
        );
    }

    #[test]
    fn lean_export_names_are_distinct_on_case_insensitive_disks() {
        let src = "@ensures result === 1\nfunction Label(): number { return 1; }\n\
                   @ensures result === 2\nfunction label(): number { return 2; }\n";
        let r = rpc(
            "tools/call",
            json!({"name":"shakeits_check",
            "arguments":{"source":src,"lang":"sts","lean":true,"lean_all":true}}),
        );
        let lean = &r["result"]["structuredContent"]["lean"];
        assert_eq!(lean[0]["name"], "Label_1", "{r}");
        assert_eq!(lean[1]["name"], "label_1_2", "{r}");
        assert!(
            lean[1]["text"]
                .as_str()
                .unwrap()
                .contains("theorem label_1_2")
        );
    }

    #[test]
    fn check_returns_lean_for_unproved_only() {
        if !z3_available() {
            eprintln!("z3 not found: skipping");
            return;
        }
        let src = "@ensures result > x\nfunction f(x: number): number {\n  return x;\n}\n";
        let call = |extra: Value| {
            let mut a = json!({"source": src, "lang": "sts"});
            for (k, v) in extra.as_object().unwrap() {
                a[k] = v.clone();
            }
            rpc(
                "tools/call",
                json!({"name": "shakeits_check", "arguments": a}),
            )["result"]
                .clone()
        };
        let r = call(json!({}));
        assert!(r["structuredContent"]["lean"].is_null());
        let r = call(json!({"lean": true}));
        let lean = r["structuredContent"]["lean"].as_array().unwrap();
        assert_eq!(lean.len(), 1);
        let t = lean[0]["text"].as_str().unwrap();
        assert!(t.contains("theorem f_1") && t.contains("REFUTED") && t.contains("sorry"));
        assert!(
            r["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("import Mathlib")
        );
    }

    #[test]
    fn lean_check_reports_missing_and_sorry() {
        let src =
            "@requires x > 0\n@ensures result >= 0\nfunction f(x: number): number { return x; }\n";
        let dir = std::env::temp_dir().join(format!("shakeits-mcp-lc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let call = |dir: &std::path::Path| {
            rpc(
                "tools/call",
                json!({"name": "shakeits_lean_check", "arguments": {"source": src, "dir": dir.to_str().unwrap()}}),
            )["result"]["structuredContent"]
                .clone()
        };
        let r = call(&dir);
        assert_eq!(r["obligations"][0]["status"], "missing");
        // Fill the exported theorem with a sorry: still unfinished, not rejected.
        let ob = plan(&parse_module_as(src, Lang::ShakeTs))
            .remove(0)
            .obligations
            .unwrap()
            .remove(0);
        std::fs::create_dir_all(dir.join("Obligations")).unwrap();
        std::fs::write(
            dir.join("Obligations/f_1.lean"),
            to_lean(&ob, "f_1", "").unwrap(),
        )
        .unwrap();
        let r = call(&dir);
        assert_eq!(r["obligations"][0]["status"], "sorry");
        assert_eq!(r["ok"], true);
        let proof = dir.join("Obligations/f_1.lean");
        let auto = || {
            rpc(
                "tools/call",
                json!({"name": "shakeits_lean_prove", "arguments": {"source": src, "dir": dir}}),
            )["result"]["structuredContent"]
                .clone()
        };
        for (text, status) in [
            (to_lean(&ob, "f_1", "REFUTED: example").unwrap(), "refuted"),
            (
                to_lean(&ob, "f_1", "")
                    .unwrap()
                    .replace("  sorry", "  linarith"),
                "preserved",
            ),
        ] {
            std::fs::write(&proof, &text).unwrap();
            let r = auto();
            assert_eq!(r["ok"], false);
            assert_eq!(r["summary"]["generated"], 0);
            assert_eq!(r["obligations"][0]["status"], status);
            assert_eq!(std::fs::read_to_string(&proof).unwrap(), text);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn context_status_and_prompt() {
        let src = "function f(x: number): number {\n  return x;\n}\n";
        let r = rpc(
            "tools/call",
            json!({"name": "shakeits_context_status", "arguments": {"source": src}}),
        );
        assert_eq!(
            r["result"]["structuredContent"]["functions"][0]["status"],
            "missing"
        );
        let r = rpc(
            "tools/call",
            json!({"name": "shakeits_context_prompt", "arguments": {"source": src}}),
        );
        assert!(
            r["result"]["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("`f`")
        );
    }

    #[test]
    fn build_blanks_contracts() {
        let r = rpc(
            "tools/call",
            json!({"name": "shakeits_build", "arguments": {"source": "@requires x > 0\nfunction f(x: number): number { return x; }\n"}}),
        );
        let ts = r["result"]["structuredContent"]["typescript"]
            .as_str()
            .unwrap();
        assert!(!ts.contains("@requires"));
        assert_eq!(ts.lines().count(), 2);
    }

    #[test]
    fn malformed_annotations_are_tool_errors() {
        for name in [
            "shakeits_build",
            "shakeits_context_status",
            "shakeits_context_prompt",
        ] {
            let r = rpc(
                "tools/call",
                json!({"name": name, "arguments": {"source": "@verify\n"}}),
            );
            assert_eq!(r["result"]["isError"], true, "{name}: {r}");
            assert!(
                r["result"]["content"][0]["text"]
                    .as_str()
                    .unwrap()
                    .contains("not followed by")
            );
        }
    }
}
