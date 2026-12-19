//! `shakeits context --fill` end to end, with `printf` as the fake model.
#![cfg(unix)]

use std::path::PathBuf;
use std::process::{Command, Output};

fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("shakeits-fill-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run(dir: &PathBuf, cmd: Option<&str>, args: &[&str]) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_shakeits"));
    c.current_dir(dir)
        .args(args)
        .env_remove("SHAKEITS_CONTEXT_CMD");
    if let Some(cmd) = cmd {
        c.env("SHAKEITS_CONTEXT_CMD", cmd);
    }
    c.output().unwrap()
}

const TS: &str = "/**\n * @context #00000000 old words\n * @end\n */\nexport function stale(a: number): number { return a + 1; }\n\nexport function missing(a: number): number { return a; }\n";

#[test]
fn fills_missing_and_stale_then_everything_is_fresh() {
    let dir = tmp("ok");
    std::fs::write(dir.join("a.ts"), TS).unwrap();
    let out = run(
        &dir,
        Some("printf 'Fake text.\\n'"),
        &["context", "--fill", "a.ts"],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("- old words") && stdout.contains("+ Fake text."),
        "{stdout}"
    );
    assert!(stdout.contains("filled 2 context(s), 0 failed"), "{stdout}");
    let again = run(&dir, None, &["context", "a.ts"]);
    assert!(
        again.status.success(),
        "{}",
        String::from_utf8_lossy(&again.stdout)
    );
    // A second fill finds nothing to do and does not call the command.
    let out = run(&dir, Some("false"), &["context", "--fill", "a.ts"]);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("filled 0"));
}

#[test]
fn dry_run_changes_nothing() {
    let dir = tmp("dry");
    std::fs::write(dir.join("a.ts"), TS).unwrap();
    let out = run(
        &dir,
        Some("printf 'Fake text.\\n'"),
        &["context", "--fill", "--dry-run", "a.ts"],
    );
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("would fill 2"));
    assert_eq!(std::fs::read_to_string(dir.join("a.ts")).unwrap(), TS);
}

#[test]
fn fresh_functions_are_left_alone() {
    let dir = tmp("fresh");
    std::fs::write(dir.join("a.ts"), TS).unwrap();
    run(
        &dir,
        Some("printf 'First.\\n'"),
        &["context", "--fill", "a.ts"],
    );
    let before = std::fs::read_to_string(dir.join("a.ts")).unwrap();
    // Change only one function: the other must keep its text.
    let edited = before.replace("return a;", "return a * 2;");
    std::fs::write(dir.join("a.ts"), &edited).unwrap();
    run(
        &dir,
        Some("printf 'Second.\\n'"),
        &["context", "--fill", "a.ts"],
    );
    let after = std::fs::read_to_string(dir.join("a.ts")).unwrap();
    assert_eq!(after.matches("First.").count(), 1, "{after}");
    assert_eq!(after.matches("Second.").count(), 1, "{after}");
}

#[test]
fn refuses_bad_output_and_failures() {
    let dir = tmp("bad");
    std::fs::write(dir.join("a.ts"), TS).unwrap();
    for cmd in [
        "printf ''",
        "printf 'a */ b'",
        "printf 'a\\n@end\\nb'",
        "false",
    ] {
        let out = run(&dir, Some(cmd), &["context", "--fill", "a.ts"]);
        assert_eq!(out.status.code(), Some(1), "{cmd}");
        assert_eq!(
            std::fs::read_to_string(dir.join("a.ts")).unwrap(),
            TS,
            "{cmd}"
        );
    }
}

#[test]
fn times_out() {
    let dir = tmp("slow");
    std::fs::write(dir.join("a.ts"), TS).unwrap();
    let out = run(
        &dir,
        Some("sleep 5"),
        &["context", "--fill", "--timeout", "1", "a.ts"],
    );
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stdout).contains("timed out"));
}

#[test]
fn no_command_explains_itself() {
    let dir = tmp("none");
    std::fs::write(dir.join("a.ts"), TS).unwrap();
    let out = run(&dir, None, &["context", "--fill", "a.ts"]);
    assert_eq!(out.status.code(), Some(2));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("context --prompt") && err.contains("MCP"),
        "{err}"
    );
}

#[test]
fn config_command_and_sts_build() {
    let dir = tmp("sts");
    std::fs::write(
        dir.join("shakeits.toml"),
        "[context]\ncommand = \"printf 'From config.'\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("a.sts"),
        "@requires a > 0\nexport function f(a: number): number { return a; }\n",
    )
    .unwrap();
    let out = run(&dir, None, &["build", "--fill-context", "a.sts"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let ts = String::from_utf8_lossy(&out.stdout);
    assert!(ts.contains("From config."), "{ts}");
    let sts = std::fs::read_to_string(dir.join("a.sts")).unwrap();
    assert!(
        sts.starts_with("@context #") && sts.contains("@end\n@requires a > 0"),
        "{sts}"
    );
}
