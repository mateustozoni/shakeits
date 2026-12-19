//! Machine-readable output of `shakeits check --json`.

use serde_json::{Value, json};
use shakeits_syntax::ir::ContextStatus;
use shakeits_syntax::strict::StrictFinding;
use shakeits_verify::Verdict;

pub struct Summary {
    pub proved: u32,
    pub failed: u32,
    pub unknown: u32,
    pub skipped: u32,
}

pub struct FileReport {
    pub path: String,
    /// (line, optional UTF-16 column, message) parse or contract errors.
    pub errors: Vec<(u64, Option<u32>, String)>,
    pub functions: Vec<FunctionReport>,
    /// Functions outside the verified set whose @context is stale.
    pub stale_context: Vec<String>,
    /// `--strict` findings (empty unless strict mode is on).
    pub strict: Vec<StrictFinding>,
}

pub struct FunctionReport {
    pub name: String,
    pub line: u64,
    pub ok: bool,
    /// (line, message) when the function was skipped.
    pub skipped: Option<(u64, String)>,
    /// (line, description, verdict)
    pub obligations: Vec<(u64, String, Verdict)>,
    pub context: Option<&'static str>,
    /// Indices into `obligations` that Z3 could not decide but a checked Lean proof closed.
    pub by_lean: Vec<usize>,
    /// Every loop has a proved `@decreases` (and nothing else can diverge).
    pub terminates: bool,
}

impl FileReport {
    pub fn new(path: &str) -> Self {
        Self {
            path: path.to_string(),
            errors: vec![],
            functions: vec![],
            stale_context: vec![],
            strict: vec![],
        }
    }
}

impl FunctionReport {
    pub fn new(name: &str, line: u64) -> Self {
        Self {
            name: name.to_string(),
            line,
            ok: true,
            skipped: None,
            obligations: vec![],
            context: None,
            by_lean: vec![],
            terminates: false,
        }
    }
}

pub fn context_label(s: &ContextStatus) -> &'static str {
    match s {
        ContextStatus::Fresh => "fresh",
        ContextStatus::Unstamped => "unstamped",
        ContextStatus::Missing => "missing",
        ContextStatus::Stale { .. } => "stale",
    }
}

fn obligation(line: u64, what: &str, v: &Verdict) -> Value {
    match v {
        Verdict::Proved => json!({"line": line, "what": what, "verdict": "proved"}),
        Verdict::Refuted(model) => {
            let cex: serde_json::Map<String, Value> = model
                .iter()
                .map(|(k, v)| (k.clone(), Value::String(v.clone())))
                .collect();
            json!({"line": line, "what": what, "verdict": "refuted", "counterexample": cex})
        }
        Verdict::Unknown(why) => {
            json!({"line": line, "what": what, "verdict": "unknown", "reason": why})
        }
    }
}

fn function(f: &FunctionReport) -> Value {
    if let Some((line, msg)) = &f.skipped {
        return json!({
            "name": f.name, "line": f.line, "status": "skipped",
            "skipped": {"line": line, "message": msg},
        });
    }
    json!({
        "name": f.name,
        "line": f.line,
        "status": if f.ok { "ok" } else { "failed" },
        "context": f.context,
        "terminates": f.terminates,
        "obligations": f.obligations.iter().enumerate().map(|(i, (l, w, v))| {
            let mut o = obligation(*l, w, v);
            if f.by_lean.contains(&i) {
                o["proved_by"] = json!("lean");
            }
            o
        }).collect::<Vec<_>>(),
    })
}

pub fn report(version: &str, ok: bool, s: &Summary, files: &[FileReport]) -> Value {
    json!({
        "shakeits": version,
        "ok": ok,
        "summary": {
            "proved": s.proved, "failed": s.failed,
            "unknown": s.unknown, "skipped": s.skipped,
        },
        "files": files.iter().map(|f| json!({
            "path": f.path,
            "errors": f.errors.iter().map(|(l, col, m)| {
                let mut error = json!({"line": l, "message": m});
                if let Some(column) = col {
                    error["column"] = json!(column);
                }
                error
            }).collect::<Vec<_>>(),
            "stale_context": f.stale_context,
            "strict": f.strict.iter().map(|x| json!({"line": x.line, "rule": x.rule, "message": x.message})).collect::<Vec<_>>(),
            "functions": f.functions.iter().map(function).collect::<Vec<_>>(),
        })).collect::<Vec<_>>(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn report_shape() {
        let mut file = FileReport::new("a.sts");
        file.errors.push((3, None, "bad".into()));
        file.errors.push((5, Some(8), "wrong type".into()));
        file.strict.push(StrictFinding {
            line: 4,
            rule: "no-any",
            message: "any".into(),
        });
        let mut f = FunctionReport::new("abs", 7);
        f.ok = false;
        f.context = Some("stale");
        f.obligations
            .push((8, "postcondition".into(), Verdict::Proved));
        f.obligations.push((
            9,
            "index in bounds".into(),
            Verdict::Refuted(vec![("xs.length".into(), "0".into())]),
        ));
        f.obligations
            .push((10, "other".into(), Verdict::Unknown("timeout".into())));
        file.functions.push(f);
        let mut g = FunctionReport::new("skip", 20);
        g.skipped = Some((21, "statement not supported in v0".into()));
        file.functions.push(g);
        let s = Summary {
            proved: 1,
            failed: 1,
            unknown: 1,
            skipped: 1,
        };
        let v = report("0.0.1", false, &s, &[file]);
        assert_eq!(v["ok"], false);
        assert_eq!(v["summary"]["failed"], 1);
        let fns = &v["files"][0]["functions"];
        assert_eq!(fns[0]["status"], "failed");
        assert_eq!(fns[0]["context"], "stale");
        assert_eq!(fns[0]["obligations"][0]["verdict"], "proved");
        assert_eq!(fns[0]["obligations"][1]["counterexample"]["xs.length"], "0");
        assert_eq!(fns[0]["obligations"][2]["reason"], "timeout");
        assert_eq!(fns[1]["status"], "skipped");
        assert_eq!(v["files"][0]["errors"][0]["line"], 3);
        assert!(v["files"][0]["errors"][0].get("column").is_none());
        assert_eq!(v["files"][0]["errors"][1]["column"], 8);
        assert_eq!(v["files"][0]["strict"][0]["rule"], "no-any");
        assert_eq!(v["files"][0]["strict"][0]["line"], 4);
    }
}
