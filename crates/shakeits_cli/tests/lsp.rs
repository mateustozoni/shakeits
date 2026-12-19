//! Spawns `shakeits lsp` and talks to it over stdio. Needs z3 on PATH.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use serde_json::{Value, json};

fn z3_available() -> bool {
    Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn send(w: &mut impl Write, v: &Value) {
    let body = v.to_string();
    write!(w, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
    w.flush().unwrap();
}

fn recv(r: &mut impl BufRead) -> Option<Value> {
    let mut len = 0usize;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line).unwrap() == 0 {
            return None;
        }
        let line = line.trim();
        if line.is_empty() {
            break;
        }
        if let Some(v) = line.strip_prefix("Content-Length:") {
            len = v.trim().parse().unwrap();
        }
    }
    let mut body = vec![0; len];
    r.read_exact(&mut body).unwrap();
    Some(serde_json::from_slice(&body).unwrap())
}

#[test]
fn bugs_sts_publishes_one_error_per_failure() {
    if !z3_available() {
        eprintln!("skipping: z3 not on PATH");
        return;
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/bugs.sts");
    let path = path.canonicalize().unwrap();
    let text = std::fs::read_to_string(&path).unwrap();
    let uri = format!("file://{}", path.display());

    let mut child = Command::new(env!("CARGO_BIN_EXE_shakeits"))
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    send(
        &mut stdin,
        &json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}),
    );
    let init = recv(&mut stdout).unwrap();
    assert_eq!(init["id"], 1);
    assert_eq!(
        init["result"]["capabilities"]["textDocumentSync"]["change"],
        1
    );
    send(
        &mut stdin,
        &json!({"jsonrpc":"2.0","method":"initialized","params":{}}),
    );
    send(
        &mut stdin,
        &json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{
            "uri": uri, "languageId": "shakeits", "version": 1, "text": text}}}),
    );

    let diagnostics = loop {
        let m = recv(&mut stdout).expect("server closed before publishing diagnostics");
        if m["method"] == "textDocument/publishDiagnostics" {
            break m["params"].clone();
        }
    };
    assert_eq!(diagnostics["uri"], uri);
    assert_eq!(diagnostics["version"], 1);
    let list = diagnostics["diagnostics"].as_array().unwrap();
    let errors: Vec<&Value> = list.iter().filter(|d| d["severity"] == 1).collect();
    // As many errors as `shakeits check` reports failures for the same file,
    // so adding a case to bugs.sts does not break this test.
    let out = Command::new(env!("CARGO_BIN_EXE_shakeits"))
        .args(["check", "--json"])
        .arg(&path)
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let failed = report["summary"]["failed"].as_u64().unwrap() as usize;
    assert!(failed > 0);
    assert_eq!(errors.len(), failed, "{list:#?}");
    assert!(
        errors
            .iter()
            .all(|d| d["message"].as_str().unwrap().contains("counterexample"))
    );

    send(
        &mut stdin,
        &json!({"jsonrpc":"2.0","id":2,"method":"shutdown"}),
    );
    loop {
        let m = recv(&mut stdout).unwrap();
        if m["id"] == 2 {
            break;
        }
    }
    send(&mut stdin, &json!({"jsonrpc":"2.0","method":"exit"}));
    assert!(child.wait().unwrap().success());
}
