//! Run platform-native installer fixtures without downloading anything.
use std::process::Command;

#[test]
fn installer_verifies_every_requested_archive_before_writing() {
    let mut cmd = if cfg!(windows) {
        let mut cmd = Command::new("powershell.exe");
        cmd.args([
            "-NoProfile",
            "-NonInteractive",
            "-File",
            "crates/shakeits_cli/tests/installers.ps1",
        ])
        // Windows PowerShell 5.1 must discover its own modules even when
        // Cargo was launched by PowerShell 7.
        .env_remove("PSModulePath")
        .env("SHAKEITS_TEST_EXE", env!("CARGO_BIN_EXE_shakeits"));
        cmd
    } else {
        let mut cmd = Command::new("sh");
        cmd.arg("crates/shakeits_cli/tests/installers.sh");
        cmd
    };
    let out = cmd.current_dir("../..").output().unwrap();
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
