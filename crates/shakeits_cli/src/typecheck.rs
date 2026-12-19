//! `shakeits check --typecheck-contracts`: type-check `@requires` /
//! `@ensures` and loop invariants with a TypeScript checker subprocess.
//!
//! The checker is `shakeits-tsc` (tsc-rs, built from `crates/shakeits_tscheck`,
//! see docs/tsc-rs.md), found next to this binary or on PATH. Set
//! `SHAKEITS_TSC` to use another `tsc`-compatible command (`tsc`, `tsgo`, ...).

use std::path::PathBuf;
use std::process::Command;

use shakeits_syntax::Lang;
use shakeits_syntax::typecheck::{ContractDiagnostic, synthesize};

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

pub fn check_contracts(source: &str, lang: Lang) -> Result<Vec<ContractDiagnostic>, String> {
    let synthetic = synthesize(source, lang);
    if synthetic.is_empty() {
        return Ok(Vec::new());
    }
    let bin = checker().ok_or(
        "--typecheck-contracts needs the `shakeits-tsc` helper (see docs/tsc-rs.md) \
         or SHAKEITS_TSC=<tsc-compatible command>",
    )?;
    let bin = if bin.components().count() > 1 {
        std::path::absolute(&bin).map_err(|e| e.to_string())?
    } else {
        bin
    };
    // Never reuse an old directory, or recursively delete its contents.
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("shakeits_tsc_{}_{nonce}", std::process::id()));
    let builder = &mut std::fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(builder, 0o700);
    builder.create(&dir).map_err(|e| e.to_string())?;
    let mut cmd = Command::new(&bin);
    cmd.current_dir(&dir)
        .args([
            "--noEmit", "--strict", "--target", "es2022", "--lib", "es2022",
        ])
        // Isolate global @types packages. Ordinary tsc rejects --types "".
        .args(["--typeRoots", "./empty", "--pretty", "false"]);
    let name = if lang == Lang::JavaScript {
        cmd.args(["--allowJs", "--checkJs"]);
        "contracts.js"
    } else {
        "contracts.ts"
    };
    let file = dir.join(name);
    let out =
        std::fs::write(&file, synthetic.checker_input()).and_then(|()| cmd.arg(name).output());
    let _ = std::fs::remove_file(&file);
    let _ = std::fs::remove_dir(&dir);
    let out = out.map_err(|e| format!("could not run {}: {e}", bin.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    // One diagnostic is expected even for a clean input (the type-check probe).
    if out.status.success() {
        return Err(format!(
            "{} did not type-check the probe (check the checker and @ts-nocheck)",
            bin.display()
        ));
    }
    if !matches!(out.status.code(), Some(1 | 2)) {
        return Err(format!(
            "{} failed ({}): {}",
            bin.display(),
            out.status,
            if stderr.trim().is_empty() {
                stdout.trim()
            } else {
                stderr.trim()
            }
        ));
    }
    synthetic
        .checked_diagnostics(name, &format!("{stdout}\n{stderr}"))
        .map_err(|e| format!("{} failed: {e}", bin.display()))
}
