//! Type-check one buffer and its contracts in their original module context.
//! Only the pristine program supplies resolved types to the proof engine.
//! The second overlay contains synthetic predicates and a deliberate type
//! error. Its positions must never be used for the function signatures.

use crate::ir::{Module, Ty};
use crate::signatures::{Parameter, Signature, Signatures};
use crate::typecheck::synthesize_with_returns;
use crate::{Lang, contracts, parse_typed};
use serde::Deserialize;
use std::collections::HashMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

mod shapes;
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
    byte_length: usize,
    fnv1a64: String,
    functions: Vec<Function>,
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

fn query(helper: &Path, file: &Path, text: &str, project: Option<&Path>) -> Result<Report, String> {
    let mut cmd = Command::new(helper);
    cmd.arg("--shakeits-facts");
    if let Some(config) = project {
        cmd.arg("--project").arg(config);
    }
    let mut child = cmd
        .arg("--stdin")
        .arg(file)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{NEED_HELPER}: {e}"))?;
    let mut input = child.stdin.take().expect("piped stdin");
    // Drain the helper output even if it rejects a large input before reading it.
    let (out, sent) = std::thread::scope(|scope| {
        let send = scope.spawn(move || input.write_all(text.as_bytes()));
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
    if report.version != 1
        || report.diagnostics.is_empty() != out.status.success()
        || (!out.status.success() && !report.files.is_empty())
    {
        return Err(format!("{NEED_HELPER}. Invalid compiler status"));
    }
    Ok(report)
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

impl Report {
    fn checked_file(self, path: &Path, text: &str) -> Result<SourceFile, String> {
        let mut matches = self.files.into_iter().filter(|f| f.path == path);
        let file = matches
            .next()
            .ok_or("missing compiler facts for this file")?;
        if matches.next().is_some()
            || file.byte_length != text.len()
            || file.fnv1a64 != source_id(text)
        {
            return Err("duplicate or stale compiler facts for this file".into());
        }
        Ok(file)
    }
}

impl SourceFile {
    fn signatures(self) -> Result<(Signatures, HashMap<String, String>), String> {
        let mut signatures = Signatures::new();
        let mut returns = HashMap::new();
        for f in self.functions {
            let result = checked_type(f.return_type.as_deref(), f.return_shape)?;
            if let Some(ret) = f.return_type {
                returns.insert(f.name.clone(), ret);
            }
            let mut parameters = Vec::new();
            for p in f.parameters {
                parameters.push(Parameter {
                    name: p.name,
                    span: p.start..p.end,
                    ty: checked_type(p.ty.as_deref(), p.shape)?,
                });
            }
            let sig = Signature {
                name: f.name,
                span: f.start..f.end,
                parameters,
                result,
            };
            if signatures.insert(f.start, sig).is_some() {
                return Err("duplicate function position in compiler response".into());
            }
        }
        Ok((signatures, returns))
    }
}

impl Diagnostic {
    fn offset(&self, path: &Path, text: &str) -> Result<usize, String> {
        if self.path.as_deref() == Some(path)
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

/// Check the exact supplied buffer. It may be an unsaved editor document.
pub fn analyze(
    path: &Path,
    source: &str,
    lang: Lang,
    project: Option<&Path>,
) -> Result<Analysis, String> {
    let helper = checker().ok_or(NEED_HELPER)?;
    let mut file = std::path::absolute(path).map_err(|e| e.to_string())?;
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
        for d in synthetic.checked_overlay(&mapped)? {
            issues.push(Issue {
                line: d.line,
                column: d.column,
                message: format!(
                    "@{} of {}: TS{}: {} (in `{}`)",
                    d.clause_kind, d.function, d.code, d.message, d.clause
                ),
            });
        }
    }
    // Do not plan proofs against ill-typed predicates, which would produce
    // misleading counterexamples or duplicate diagnostics for the same typo.
    let module = if issues.is_empty() {
        parse_typed(source, lang, &signatures)
    } else {
        Module::default()
    };
    Ok(Analysis { module, issues })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn only_exact_file_matches_and_fresh_contents_are_accepted() {
        let path = Path::new("module.ts");
        let text = "export function f(x: number) { return x }";
        let source = json!({
            "path":path, "functions":[], "fnv1a64":source_id(text), "byteLength":text.len(),
        });
        let report = |files| Report {
            version: 1,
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
        sigs.get_mut(&a).unwrap().parameters[0].span.end += 1;
        assert!(!parse(&sigs).errors.is_empty());
        sigs.get_mut(&a).unwrap().name = "other".into();
        assert!(!parse(&sigs).errors.is_empty());
        assert!(!parse(&Signatures::new()).errors.is_empty());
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
