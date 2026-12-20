//! Type-check one buffer and its contracts in their original module context.
//! Only the pristine program supplies resolved types and runtime syntax.
//! The second overlay contains synthetic predicates and a deliberate type
//! error. Its positions must never be used for the function signatures.

use crate::ir::{Module, Ty};
use crate::signatures::{
    Class, Local, Method, Parameter, Reference, References, Signature, Signatures,
};
use crate::typecheck::{Synthetic, synthesize_with_returns};
use crate::{Lang, contracts, parse_typed};
use serde::Deserialize;
use std::collections::HashMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

mod project;
mod shapes;
pub use project::{CheckedSource, analyze_buffers, analyze_project};
use shapes::{Shape, checked_type};

#[derive(Debug, Deserialize)]
struct Report {
    version: u32,
    files: Vec<SourceFile>,
    diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SourceFile {
    path: PathBuf,
    root: Option<bool>,
    is_module: Option<bool>,
    byte_length: usize,
    fnv1a64: String,
    functions: Vec<Function>,
    #[serde(default)]
    classes: Vec<ClassFacts>,
    #[serde(default)]
    locals: Vec<LocalFacts>,
    references: Option<Vec<Reference>>,
}

#[derive(Debug, Deserialize)]
struct LocalFacts {
    annotated: bool,
    #[serde(flatten)]
    binding: Param,
}

#[derive(Debug, Deserialize)]
struct ClassFacts {
    name: String,
    start: u32,
    end: u32,
    fields: Vec<Param>,
    methods: Vec<MethodFacts>,
}

#[derive(Debug, Deserialize)]
struct MethodFacts {
    #[serde(rename = "static")]
    is_static: bool,
    #[serde(flatten)]
    signature: Function,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Function {
    name: String,
    start: u32,
    end: u32,
    parameters: Vec<Param>,
    return_type: Option<String>,
    return_shape: Option<Shape>,
    body: Option<shakeits_body::Body>,
}

#[derive(Debug, Deserialize)]
struct Param {
    name: String,
    start: u32,
    end: u32,
    ty: Option<String>,
    shape: Option<Shape>,
}

#[derive(Debug, Deserialize)]
struct Diagnostic {
    path: Option<PathBuf>,
    start: Option<usize>,
    end: Option<usize>,
    line: Option<u32>,
    column: Option<u32>,
    code: u32,
    message: String,
}

pub struct Issue {
    pub line: u32,
    pub column: u32,
    pub message: String,
}

pub struct Analysis {
    pub module: Module,
    pub issues: Vec<Issue>,
}

pub fn checker() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("SHAKEITS_TSC") {
        return Some(PathBuf::from(p));
    }
    let name = format!("shakeits-tsc{}", std::env::consts::EXE_SUFFIX);
    if let Some(dir) = std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(PathBuf::from))
    {
        let p = dir.join(&name);
        if p.is_file() {
            return Some(p);
        }
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join(&name))
            .find(|p| p.is_file())
    })
}

const NEED_HELPER: &str = "--typed needs a matching shakeits-tsc helper with --shakeits-facts support (shakeits update --with-tsc)";

// Match tsc's path normalization even on Unix, where std::path::absolute
// retains parent components. An editor buffer need not exist on disk.
fn compiler_path(path: &Path) -> Result<PathBuf, String> {
    let path = std::path::absolute(path).map_err(|e| e.to_string())?;
    let mut result = PathBuf::new();
    for part in path.components() {
        if part == std::path::Component::ParentDir {
            result.pop();
        } else {
            result.push(part);
        }
    }
    Ok(result)
}

// Match the helper's compiler filesystem and tspath.to_file_name_lower_case.
// Lowercase each character independently (no contextual mappings), leaving
// dotted capital I distinct. Never use this key to open or display a file.
fn path_key(path: &Path) -> PathBuf {
    if cfg!(any(windows, target_os = "macos"))
        && let Some(text) = path.to_str()
    {
        let key: String = text
            .chars()
            .map(|c| match c {
                '\u{0130}' => c,
                _ => c.to_lowercase().next().unwrap_or(c),
            })
            .collect();
        return PathBuf::from(key);
    }
    path.to_owned()
}

fn same_path(a: &Path, b: &Path) -> bool {
    a == b || (cfg!(any(windows, target_os = "macos")) && path_key(a) == path_key(b))
}

fn query(helper: &Path, file: &Path, text: &str, project: Option<&Path>) -> Result<Report, String> {
    let mut cmd = Command::new(helper);
    cmd.arg("--shakeits-facts");
    if let Some(config) = project {
        cmd.arg("--project").arg(config);
    }
    invoke(cmd.arg("--stdin").arg(file), text.as_bytes())
}

fn invoke(cmd: &mut Command, payload: &[u8]) -> Result<Report, String> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{NEED_HELPER}: {e}"))?;
    let mut input = child.stdin.take().expect("piped stdin");
    // Drain the helper output even if it rejects a large input before reading it.
    let (out, sent) = std::thread::scope(|scope| {
        let send = scope.spawn(move || input.write_all(payload));
        (child.wait_with_output(), send.join())
    });
    let out = out.map_err(|e| e.to_string())?;
    if !matches!(out.status.code(), Some(0 | 1)) {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{NEED_HELPER}. {}: {}", out.status, stderr.trim()));
    }
    sent.map_err(|_| "input thread failed")?
        .map_err(|e| format!("{NEED_HELPER}: {e}"))?;
    let report: Report = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("{NEED_HELPER}. Invalid response: {e}"))?;
    report.validate(out.status.success())
}

fn ty(name: &str) -> Result<Ty, String> {
    let primitive = |t: &str| match t {
        "number" => Ok(Ty::Number),
        "boolean" => Ok(Ty::Boolean),
        "string" => Ok(Ty::String),
        _ => Err(format!("unknown compiler type `{name}`")),
    };
    if let Some(element) = name.strip_suffix("[]") {
        let inner = primitive(element.strip_prefix("readonly ").unwrap_or(element))?;
        Ok(Ty::Array(Box::new(inner)))
    } else if name == "void" {
        Ok(Ty::Void)
    } else {
        primitive(name)
    }
}

fn source_id(text: &str) -> String {
    // Matches the helper's change detector. The checker binary must be trusted.
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    });
    format!("{hash:016x}")
}

impl SourceFile {
    fn check_text(&self, text: &str) -> Result<(), String> {
        if self.byte_length != text.len() || self.fnv1a64 != source_id(text) {
            return Err("stale compiler facts for this file".into());
        }
        Ok(())
    }
}

impl Report {
    fn validate(self, success: bool) -> Result<Self, String> {
        if self.version != 2 {
            return Err(format!(
                "{NEED_HELPER}. Expected compiler protocol 2, got {}",
                self.version
            ));
        }
        if self.diagnostics.is_empty() != success || (!success && !self.files.is_empty()) {
            return Err(format!("{NEED_HELPER}. Invalid compiler status"));
        }
        for file in &self.files {
            let methods = file
                .classes
                .iter()
                .flat_map(|c| c.methods.iter().map(|m| &m.signature));
            if file.references.is_none()
                || file
                    .functions
                    .iter()
                    .chain(methods)
                    .any(|f| f.body.is_none())
            {
                return Err(format!(
                    "{NEED_HELPER}. Missing compiler references or body syntax"
                ));
            }
        }
        Ok(self)
    }

    fn checked_file(self, path: &Path, text: &str) -> Result<SourceFile, String> {
        let mut matches = self.files.into_iter().filter(|f| same_path(&f.path, path));
        let file = matches
            .next()
            .ok_or("missing compiler facts for this file")?;
        if matches.next().is_some() {
            return Err("duplicate compiler facts for this file".into());
        }
        file.check_text(text)?;
        Ok(file)
    }
}

impl Param {
    fn checked(self) -> Result<Parameter, String> {
        Ok(Parameter {
            name: self.name,
            span: self.start..self.end,
            ty: checked_type(self.ty.as_deref(), self.shape)?,
        })
    }
}

impl Function {
    fn checked(
        self,
        owner: Option<&str>,
        returns: &mut HashMap<String, String>,
    ) -> Result<Signature, String> {
        let result = checked_type(self.return_type.as_deref(), self.return_shape)?;
        let name = match owner {
            Some(owner) => format!("{owner}.{}", self.name),
            None => self.name.clone(),
        };
        // A static method and instance method can share a name. If
        // ambiguous, let the compiler resolve ReturnType at the site.
        // Record non-primitive results too, so neither order overwrites
        // a complex return type with a primitive one.
        returns
            .entry(name)
            .and_modify(|old| old.clear())
            .or_insert_with(|| self.return_type.unwrap_or_default());
        Ok(Signature {
            name: self.name,
            span: self.start..self.end,
            parameters: self
                .parameters
                .into_iter()
                .map(Param::checked)
                .collect::<Result<_, _>>()?,
            result,
            body: self.body,
        })
    }
}

impl SourceFile {
    fn signatures(self) -> Result<(Signatures, HashMap<String, String>), String> {
        let mut signatures = Signatures {
            references: self
                .references
                .map(|refs| References::checked(refs, self.byte_length, self.is_module))
                .transpose()?,
            ..Default::default()
        };
        let mut returns = HashMap::new();
        for l in self.locals {
            let start = l.binding.start;
            let local = Local {
                binding: l.binding.checked()?,
                annotated: l.annotated,
            };
            if signatures.locals.insert(start, local).is_some() {
                return Err("duplicate local variable position in compiler response".into());
            }
        }
        for f in self.functions {
            let start = f.start;
            let sig = f.checked(None, &mut returns)?;
            if signatures.functions.insert(start, sig).is_some() {
                return Err("duplicate function position in compiler response".into());
            }
        }
        for c in self.classes {
            let mut fields = HashMap::new();
            let mut methods = HashMap::new();
            for field in c.fields {
                if fields.insert(field.start, field.checked()?).is_some() {
                    return Err("duplicate field position in compiler response".into());
                }
            }
            for m in c.methods {
                let start = m.signature.start;
                let method = Method {
                    is_static: m.is_static,
                    signature: m.signature.checked(Some(&c.name), &mut returns)?,
                };
                if methods.insert(start, method).is_some() {
                    return Err("duplicate method position in compiler response".into());
                }
            }
            let class = Class {
                name: c.name,
                span: c.start..c.end,
                fields,
                methods,
            };
            if signatures.classes.insert(c.start, class).is_some() {
                return Err("duplicate class position in compiler response".into());
            }
        }
        returns.retain(|_, value| !value.is_empty());
        Ok((signatures, returns))
    }
}

impl Diagnostic {
    fn offset(&self, path: &Path, text: &str) -> Result<usize, String> {
        if self.path.as_deref().is_some_and(|p| same_path(p, path))
            && let (Some(start), Some(end)) = (self.start, self.end)
            && text.get(start..end).is_some()
        {
            return Ok(start);
        }
        // A global error, a diagnostic from an import or a malformed span
        // cannot be assigned to a local predicate.
        let label = self
            .path
            .as_deref()
            .and_then(Path::to_str)
            .unwrap_or("compiler");
        let location = match (self.line, self.column) {
            (Some(line), Some(col)) if line > 0 && col > 0 => format!("{label}:{line}:{col}"),
            _ => label.to_owned(),
        };
        Err(format!("{location}: TS{}: {}", self.code, self.message))
    }

    fn issue(&self, path: &Path, text: &str) -> Issue {
        match self.offset(path, text) {
            Ok(start) => {
                let prefix = &text[..start];
                let col = prefix.rsplit('\n').next().unwrap_or("");
                Issue {
                    line: 1 + prefix.matches('\n').count() as u32,
                    column: 1 + col.encode_utf16().count() as u32,
                    message: format!("TS{}: {}", self.code, self.message),
                }
            }
            Err(message) => Issue {
                line: 1,
                column: 1,
                message,
            },
        }
    }
}

fn contract_issues(
    synthetic: &Synthetic,
    mapped: &[(usize, u32, String)],
) -> Result<Vec<Issue>, String> {
    Ok(synthetic
        .checked_overlay(mapped)?
        .into_iter()
        .map(|d| Issue {
            line: d.line,
            column: d.column,
            message: format!(
                "@{} of {}: TS{}: {} (in `{}`)",
                d.clause_kind, d.function, d.code, d.message, d.clause
            ),
        })
        .collect())
}

/// Check the exact supplied buffer. It may be an unsaved editor document.
pub fn analyze(
    path: &Path,
    source: &str,
    lang: Lang,
    project: Option<&Path>,
) -> Result<Analysis, String> {
    let helper = checker().ok_or(NEED_HELPER)?;
    let mut file = compiler_path(path)?;
    let stripped;
    let original = if lang == Lang::ShakeTs {
        stripped = contracts::strip_native(source);
        if !stripped.errors.is_empty() {
            return Ok(Analysis {
                module: Module {
                    errors: stripped.errors,
                    ..Module::default()
                },
                issues: vec![],
            });
        }
        file.set_extension("sts.ts");
        stripped.source.as_str()
    } else {
        source
    };
    let report = query(&helper, &file, original, project)?;
    if !report.diagnostics.is_empty() {
        let issues = report
            .diagnostics
            .iter()
            .map(|d| d.issue(&file, original))
            .collect();
        return Ok(Analysis {
            module: Module::default(),
            issues,
        });
    }
    let (signatures, returns) = report.checked_file(&file, original)?.signatures()?;
    let synthetic = synthesize_with_returns(source, lang, &returns);
    let mut issues = Vec::new();
    if !synthetic.is_empty() {
        let overlay = synthetic.checker_input();
        let diagnostics = query(&helper, &file, &overlay, project)?.diagnostics;
        let mut mapped = Vec::new();
        for d in diagnostics {
            mapped.push((d.offset(&file, &overlay)?, d.code, d.message));
        }
        issues = contract_issues(&synthetic, &mapped)?;
    }
    // Do not plan proofs against ill-typed predicates, which would produce
    // misleading counterexamples or duplicate diagnostics for the same typo.
    let mut module = if issues.is_empty() {
        parse_typed(source, lang, &signatures)
    } else {
        Module::default()
    };
    // A single project buffer follows the same rule as a project batch:
    // one lowering error also blocks its successfully lowered siblings.
    if project.is_some() && !module.errors.is_empty() {
        module.functions.clear();
    }
    Ok(Analysis { module, issues })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn compiler_path_identity_follows_the_helpers_platform_rules() {
        let insensitive = cfg!(any(windows, target_os = "macos"));
        assert_eq!(
            same_path(Path::new("Src/ÉΣ.ts"), Path::new("src/éσ.ts")),
            insensitive
        );
        assert!(!same_path(Path::new("İ.ts"), Path::new("i.ts")));
        assert!(!same_path(Path::new("İ.ts"), Path::new("i\u{0307}.ts")));
        assert!(!same_path(Path::new("a/X.ts"), Path::new("b/x.ts")));
    }

    #[test]
    fn only_exact_file_matches_and_fresh_contents_are_accepted() {
        let path = Path::new("module.ts");
        let text = "export function f(x: number) { return x }";
        let source = json!({
            "path":path, "functions":[], "fnv1a64":source_id(text), "byteLength":text.len(),
        });
        let report = |files| Report {
            version: 2,
            files,
            diagnostics: vec![],
        };
        let record = || serde_json::from_value(source.clone()).unwrap();
        assert!(report(vec![record()]).checked_file(path, text).is_ok());
        assert!(
            report(vec![record(), record()])
                .checked_file(path, text)
                .is_err()
        );
        assert!(
            report(vec![record()])
                .checked_file(Path::new("other.ts"), text)
                .is_err()
        );
        assert!(
            report(vec![record()])
                .checked_file(path, &text.replace('x', "y"))
                .is_err()
        );
        assert!(
            report(vec![record()])
                .checked_file(path, &format!("{text}\n"))
                .is_err()
        );
    }

    #[test]
    fn offsets_are_bytes_and_editor_columns_are_utf16() {
        let src = "one\r\n😀name";
        let file = Path::new("f.ts");
        let mut d = Diagnostic {
            line: None,
            column: None,
            path: Some(file.to_owned()),
            start: Some(9),
            end: Some(13),
            code: 2304,
            message: "unknown name".into(),
        };
        let issue = d.issue(file, src);
        assert_eq!((issue.line, issue.column), (2, 3));
        assert!(d.offset(Path::new("other.ts"), src).is_err());
        d.end = Some(14);
        assert!(d.offset(file, src).is_err());
        d.end = Some(9);
        d.start = Some(7);
        assert!(d.offset(file, src).is_err());
    }

    #[test]
    fn types_spans_and_names_must_match_before_lowering() {
        let text = "/** @ensures result === x */\nfunction f(x: Count) { return x; }";
        let a = text.find("f(").unwrap() as u32;
        let b = text.find("x:").unwrap() as u32;
        let record = json!({
            "path":"test.ts","byteLength":text.len(),"fnv1a64":source_id(text),
            "functions":[{"name":"f","start":a,"end":a+1,"returnType":"number",
            "parameters":[{"name":"x","start":b,"end":b+1,"ty":"number"}]}]
        });
        let file: SourceFile = serde_json::from_value(record).unwrap();
        let (mut sigs, _) = file.signatures().unwrap();
        let parse = |s: &Signatures| parse_typed(text, Lang::TypeScript, s);
        let module = parse(&sigs);
        assert!(module.errors.is_empty(), "{:?}", module.errors);
        assert_eq!(module.functions[0].ret, Ty::Number);
        assert_eq!(module.functions[0].params[0].1, Ty::Number);
        sigs.functions.get_mut(&a).unwrap().parameters[0].span.end += 1;
        assert!(!parse(&sigs).errors.is_empty());
        sigs.functions.get_mut(&a).unwrap().name = "other".into();
        assert!(!parse(&sigs).errors.is_empty());
        assert!(!parse(&Signatures::default()).errors.is_empty());
    }

    #[test]
    fn classes_require_matching_owners_fields_method_spans_and_dispatch() {
        let text = "class C { x: number = 1;\n/** @ensures result === this.x */\nread() {return this.x;} }";
        let class = text.find('C').unwrap() as u32;
        let field = text.find("x:").unwrap() as u32;
        let method = text.find("read(").unwrap() as u32;
        let record = json!({
            "path":"test.ts","byteLength":text.len(),"fnv1a64":source_id(text),
            "functions":[], "classes":[{
                "name":"C","start":class,"end":class+1,
                "fields":[{"name":"x","start":field,"end":field+1,"ty":"number"}],
                "methods":[{"name":"read","start":method,"end":method+4,"parameters":[],
                    "returnType":"number","static":false}]
            }]
        });
        let parse = |record| {
            let file: SourceFile = serde_json::from_value(record).unwrap();
            let (sigs, _) = file.signatures().unwrap();
            parse_typed(text, Lang::TypeScript, &sigs)
        };
        let valid = parse(record.clone());
        assert!(valid.errors.is_empty(), "{:?}", valid.errors);
        assert_eq!(valid.functions[0].name, "C.read");
        for (where_, value) in [
            ("/classes/0/name", json!("Other")),
            ("/classes/0/fields", json!([])),
            ("/classes/0/fields/0/end", json!(field + 2)),
            ("/classes/0/fields/0/ty", json!(null)),
            ("/classes/0/methods/0/name", json!("other")),
            ("/classes/0/methods/0/static", json!(true)),
            ("/classes/0/methods/0/end", json!(method + 2)),
            ("/classes/0/methods", json!([])),
            ("/classes", json!([])),
        ] {
            let mut stale = record.clone();
            *stale.pointer_mut(where_).unwrap() = value;
            assert!(!parse(stale).errors.is_empty(), "{where_}");
        }
    }

    #[test]
    fn typed_local_types_are_matched_by_identifier_and_span() {
        let text = "/** @verify */ function keep(){ const xs: Readings = []; return xs; }";
        let f = text.find("keep").unwrap() as u32;
        let x = text.find("xs").unwrap() as u32;
        let local = json!({"name":"xs","start":x,"end":x+2,"annotated":true,"ty":"number[]"});
        let check = |locals| {
            let file: SourceFile = serde_json::from_value(json!({
                "path":"keep.ts","byteLength":text.len(),"fnv1a64":source_id(text),
                "functions":[{"name":"keep","start":f,"end":f+4,"parameters":[],"returnType":"number[]"}],
                "locals":locals
            })).unwrap();
            let (sigs, _) = file.signatures()?;
            let m = parse_typed(text, Lang::TypeScript, &sigs);
            assert!(m.errors.is_empty(), "{:?}", m.errors);
            Ok::<_, String>(
                m.functions[0]
                    .body
                    .as_ref()
                    .err()
                    .map(|e| e.message.clone()),
            )
        };
        assert_eq!(check(json!([local])).unwrap(), None);
        assert!(check(json!([local, local])).is_err());
        for (key, value) in [
            ("name", json!("other")),
            ("end", json!(x + 3)),
            ("annotated", json!(false)),
        ] {
            let mut stale = local.clone();
            stale[key] = value;
            assert!(check(json!([stale])).unwrap().is_some());
        }
        assert!(check(json!([])).unwrap().is_some());
    }

    fn value_report() -> (&'static str, serde_json::Value) {
        let text =
            "/** @verify */\r\nexport function value(): number { /* 🦀 */\r\n  return 3 - 2;\r\n}";
        let f = text.find("value").unwrap();
        let lhs = text.find('3').unwrap();
        (
            text,
            json!({
                "version":2, "diagnostics":[],
                "files":[{"path":"num.ts","byteLength":text.len(),"fnv1a64":source_id(text),
                    "references":[],
                    "functions":[{
                        "name":"value","start":f,"end":f+5,"parameters":[],"returnType":"number",
                        "body":{"Parsed":[
                            {"at":text.find('{').unwrap(),"op":{"Block":1}},
                            {"at":text.find("return").unwrap(),"op":{"Return":true}},
                            {"at":lhs,"op":{"Binary":"-"}},
                            {"at":lhs,"op":{"Number":3_f64.to_bits()}},
                            {"at":text.find('2').unwrap(),"op":{"Number":2_f64.to_bits()}}
                        ]}
                    }]
                }]
            }),
        )
    }

    #[test]
    fn incomplete_or_old_compiler_responses_cannot_bypass_the_syntax_check() {
        let (_, report) = value_report();
        for (pointer, bad) in [
            ("/version", json!(1)),
            ("/files/0/references", json!(null)),
            ("/files/0/functions/0/body", json!(null)),
        ] {
            let mut value = report.clone();
            *value.pointer_mut(pointer).unwrap() = bad;
            let response: Report = serde_json::from_value(value).unwrap();
            assert!(response.validate(true).is_err(), "{pointer}");
        }
        let mut value = report;
        value["files"][0]["classes"] = json!([{
            "name":"Counter","start":0,"end":7,"fields":[],"methods":[{
                "name":"read","start":10,"end":14,"parameters":[],"static":true
            }]
        }]);
        let response: Report = serde_json::from_value(value).unwrap();
        assert!(response.validate(true).is_err());
    }

    #[test]
    fn a_different_runtime_tree_cannot_reach_the_verifier() {
        let (text, report) = value_report();
        let parse = |json| {
            let report: Report = serde_json::from_value(json).unwrap();
            let file = report
                .validate(true)
                .unwrap()
                .checked_file(Path::new("num.ts"), text)
                .unwrap();
            let (signatures, _) = file.signatures().unwrap();
            parse_typed(text, Lang::TypeScript, &signatures)
        };
        let valid = parse(report.clone());
        assert!(valid.errors.is_empty(), "{:?}", valid.errors);
        assert!(valid.functions[0].verify);
        let expected = &report["files"][0]["functions"][0]["body"]["Parsed"];
        let mut extra = expected.as_array().unwrap().clone();
        extra.push(json!({"at":0,"op":"Empty"}));
        for (path, replacement) in [
            ("", json!("Unsupported")),
            ("/Parsed", json!([])),
            ("/Parsed", json!(extra)),
            ("/Parsed", json!(&expected.as_array().unwrap()[..4])),
            ("/Parsed/0/op/Block", json!(2)),
            ("/Parsed/1/op/Return", json!(false)),
            ("/Parsed/2/op/Binary", json!("+")),
            ("/Parsed/3/op/Number", json!(4_f64.to_bits())),
            ("/Parsed/4/at", json!(0)),
        ] {
            let mut stale = report.clone();
            *stale["files"][0]["functions"][0]["body"]
                .pointer_mut(path)
                .unwrap() = replacement;
            let bad = parse(stale);
            assert!(bad.functions.is_empty(), "{path}");
            assert_eq!(bad.errors.len(), 1, "{path}");
            assert!(bad.errors[0].message.contains("body of `value`"), "{path}");
            if path.starts_with("/Parsed/") && !path.starts_with("/Parsed/0/") {
                assert_eq!(bad.errors[0].line, 3);
            }
        }
    }

    #[test]
    fn compiler_references_match_both_identifiers_and_the_initializer() {
        use crate::ir::{Expr, ExprKind, Stmt};
        let text = "const fee = 3;\n/** @verify */ export function get(){ return fee; }";
        let f = text.find("get").unwrap();
        let r = text.rfind("fee").unwrap();
        let reference = json!({
            "name":"fee", "start":r, "end":r+3,
            "declaration":{"name":"fee","start":6,"end":9},
            "constant":{"number":3}
        });
        let report = json!({
            "path":"get.ts","byteLength":text.len(),"fnv1a64":source_id(text),"isModule":true,
            "functions":[{"name":"get","start":f,"end":f+3,"parameters":[],"returnType":"number"}],
            "references":[reference]
        });
        let parse = |record| -> Result<_, String> {
            let file: SourceFile = serde_json::from_value(record).map_err(|e| e.to_string())?;
            let (sigs, _) = file.signatures()?;
            let mut module = parse_typed(text, Lang::TypeScript, &sigs);
            assert!(module.errors.is_empty(), "{:?}", module.errors);
            module.functions.remove(0).body.map_err(|e| e.message)
        };
        assert!(matches!(
            parse(report.clone()).unwrap()[0],
            Stmt::Return {
                value: Some(Expr {
                    kind: ExprKind::Num(3.0),
                    ..
                }),
                ..
            }
        ));
        for (path, change) in [
            ("/references", json!([])),
            ("/references", json!([reference, reference])),
            ("/isModule", json!(false)),
            ("/references/0/name", json!("bar")),
            ("/references/0/start", json!(r - 1)),
            ("/references/0/end", json!(r + 2)),
            ("/references/0/end", json!(text.len() + 1)),
            ("/references/0/declaration", json!(null)),
            ("/references/0/declaration/name", json!("bar")),
            ("/references/0/declaration/start", json!(7)),
            ("/references/0/declaration/end", json!(8)),
            ("/references/0/constant", json!(null)),
            ("/references/0/constant", json!({"boolean":true})),
            ("/references/0/constant", json!({"number":4})),
            (
                "/references/0/constant",
                json!({"number":9_007_199_254_740_992_u64}),
            ),
            ("/references/0/constant", json!({"string":[65536]})),
        ] {
            let mut stale = report.clone();
            *stale.pointer_mut(path).unwrap() = change;
            assert!(parse(stale).is_err(), "{path}");
        }
        // With a manually built signature and no references, the syntax
        // library leaves the name unresolved. The CLI requires protocol 2.
        let mut legacy = report;
        legacy.as_object_mut().unwrap().remove("references");
        assert!(matches!(&parse(legacy).unwrap()[0], Stmt::Return {
            value: Some(Expr { kind: ExprKind::Var(name), .. }), ..
        } if name == "fee"));
    }

    #[test]
    fn an_outer_literal_cannot_replace_a_parameter_of_the_same_name() {
        let text =
            "const fee = 3;\n/** @verify */ export function read(fee: number){ return fee; }";
        let f = text.find("read").unwrap();
        let p = text.find("fee:").unwrap();
        let r = text.rfind("fee").unwrap();
        let mut record = json!({
            "path":"read.ts","byteLength":text.len(),"fnv1a64":source_id(text),
            "functions":[{"name":"read","start":f,"end":f+4,"returnType":"number",
                "parameters":[{"name":"fee","start":p,"end":p+3,"ty":"number"}]}],
            "references":[{"name":"fee","start":r,"end":r+3,
                "declaration":{"name":"fee","start":6,"end":9}, "constant":{"number":3}}]
        });
        let valid = |record| {
            let file: SourceFile = serde_json::from_value(record).unwrap();
            let (sigs, _) = file.signatures().unwrap();
            let module = parse_typed(text, Lang::TypeScript, &sigs);
            module.functions[0].body.is_ok()
        };
        assert!(!valid(record.clone()));
        record["references"][0]["declaration"] = json!({"name":"fee","start":p,"end":p+3});
        assert!(!valid(record.clone()));
        record["references"][0]["constant"] = json!(null);
        assert!(valid(record));
    }

    #[test]
    fn unknown_wire_types_and_parameter_defaults_are_rejected() {
        for bad in ["unknown", "any", "string[][]", "void[]", "readonly boolean"] {
            assert!(ty(bad).is_err());
        }
        assert!(matches!(ty("readonly number[]"), Ok(Ty::Array(_))));
        let m = crate::parse_module("@verify\nfunction f(x: number = 1): number { return x; }");
        assert!(m.errors[0].message.contains("default values"));
    }
}
