use std::process::Command;

use serde_json::{Value, json};

#[test]
fn only_an_opted_in_skip_fails_the_check() {
    let dir = std::env::temp_dir().join(format!("shakeits-skipped-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run = |src: &str, flags: &[&str]| {
        std::fs::write(dir.join("input.sts"), src).unwrap();
        Command::new(env!("CARGO_BIN_EXE_shakeits"))
            .current_dir(&dir)
            .args(["check", "input.sts"])
            .args(flags)
            .output()
            .unwrap()
    };
    // Keep an unrelated function outside the verifiable subset.
    let plain = "function other(): number { throw 0; }\n";
    let output = run(plain, &["--json"]);
    assert!(output.status.success());
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["files"][0]["functions"], json!([]));

    let src = format!(
        "{plain}@verify\nfunction f(): number {{ throw 1; }}\n@verify\nfunction g(): void {{}}"
    );
    let output = run(&src, &[]);
    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stdout).contains("f skipped"));
    let output = run(&src, &["--json", "--require-termination"]);
    assert_eq!(output.status.code(), Some(1));
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["ok"], false);
    assert_eq!(report["summary"]["skipped"], 1);
    assert_eq!(report["summary"]["failed"], 0);
    assert_eq!(report["files"][0]["functions"][0]["status"], "skipped");
    assert_eq!(report["files"][0]["functions"][1]["status"], "ok");
    std::fs::remove_dir_all(dir).unwrap();
}
