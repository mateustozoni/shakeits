use std::process::Command;

#[test]
fn help_is_a_successful_request_on_stdout() {
    for arg in ["--help", "-h", "help"] {
        let output = Command::new(env!("CARGO_BIN_EXE_shakeits"))
            .arg(arg)
            .output()
            .unwrap();
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        assert!(String::from_utf8_lossy(&output.stdout).contains("shakeits check"));
    }
}

#[test]
fn unknown_command_is_still_a_usage_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_shakeits"))
        .arg("chek")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("USAGE:"));
}
