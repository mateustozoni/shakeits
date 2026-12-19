//! `shakeits-mcp`: ShakeITS as a Model Context Protocol server.
//!
//! Speaks newline-delimited JSON-RPC 2.0 over stdio (protocol version
//! 2025-06-18). Synchronous: one request is handled at a time.

use std::io::{BufRead, Write};
use std::path::PathBuf;

use serde_json::{Value, json};
use shakeits_syntax::ir::{ContextStatus, FunctionDoc};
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
            "inputSchema": input(Value::Object(check_props), true)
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
            "inputSchema": input(json!({
                "dir": {"type": "string", "description": "Lake project directory holding Obligations/*.lean."},
                "require_lean": {"type": "boolean", "description": "Treat a missing `lake` as an error (default false: the textual checks still run and proofs are reported `unchecked`)."}
            }), true)
        },
        {
            "name": "shakeits_lean_prove",
            "description": "Try arithmetic tactics on untouched exported Lean placeholders in a trusted Lake project. Runs lake and replaces only successful, checked placeholders. Leaves hand-written proofs for shakeits_lean_check. Refuted goals and failed attempts stay unproved. Returns ok=false if no automatic proof passes.",
            "inputSchema": input(json!({
                "dir": {"type": "string", "description": "Trusted Lake project with Mathlib and exported Obligations/*.lean."}
            }), true)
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
    let lang = match args.get("lang").and_then(Value::as_str).unwrap_or("sts") {
        "sts" => Lang::ShakeTs,
        "ts" => Lang::TypeScript,
        "js" => Lang::JavaScript,
        other => return Err(format!("unknown lang `{other}` (use sts, ts or js)")),
    };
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

type ToolResult = Result<(String, Option<Value>), String>;

fn call_tool(name: &str, args: &Value) -> ToolResult {
    match name {
        "shakeits_check" => tool_check(args),
        "shakeits_build" => {
            let i = load(args)?;
            if i.lang != Lang::ShakeTs {
                return Err("shakeits_build takes .sts source (use lang \"sts\")".into());
            }
            let ts = try_build(&i.src).map_err(|e| format!("{}:{e}", i.label))?;
            Ok((ts.clone(), Some(json!({"typescript": ts}))))
        }
        "shakeits_lean_check" => tool_lean(args, false),
        "shakeits_lean_prove" => tool_lean(args, true),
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

fn tool_lean(args: &Value, automatic: bool) -> ToolResult {
    let i = load(args)?;
    let Some(dir) = args.get("dir").and_then(Value::as_str) else {
        return Err("Lean tools need `dir`".into());
    };
    let require = args
        .get("require_lean")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let module = parse_module_as(&i.src, i.lang);
    if let Some(e) = module.errors.first() {
        return Err(format!("{}:{}: {}", i.label, e.line, e.message));
    }
    let mut checker = ProofChecker::new(std::path::Path::new(dir));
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

fn tool_check(args: &Value) -> ToolResult {
    let i = load(args)?;
    let z3 = PathBuf::from(
        args.get("z3")
            .and_then(Value::as_str)
            .map(str::to_string)
            .or_else(|| std::env::var("SHAKEITS_Z3").ok())
            .unwrap_or_else(default_z3),
    );
    let timeout = args.get("timeout").and_then(Value::as_u64).unwrap_or(10) as u32;
    let strict = args.get("strict").and_then(Value::as_bool).unwrap_or(false);
    let float = args.get("float").and_then(Value::as_bool).unwrap_or(false);
    let want_lean = args.get("lean").and_then(Value::as_bool).unwrap_or(false);
    let lean_all = args
        .get("lean_all")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let mut lean_out: Vec<Value> = Vec::new();
    let mut lean_text = String::new();
    let module = parse_module_as(&i.src, i.lang);
    let file = &i.label;
    let (mut proved, mut failed, mut unknown, mut skipped) = (0u32, 0u32, 0u32, 0u32);
    let mut text = file.clone();
    let mut errors = Vec::new();
    for e in &module.errors {
        text.push_str(&format!("\n  ! {file}:{}: {}", e.line, e.message));
        errors.push(json!({"line": e.line, "message": e.message}));
        failed += 1;
    }
    let mut strict_findings = Vec::new();
    if strict {
        for f in shakeits_syntax::strict::strict_findings(&i.src, i.lang) {
            text.push_str(&format!(
                "\n  ✗ {file}:{}: [{}] {}",
                f.line, f.rule, f.message
            ));
            strict_findings.push(json!({"line": f.line, "rule": f.rule, "message": f.message}));
            failed += 1;
        }
    }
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
                let name = theorem_name(&f.name, n + 1);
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
