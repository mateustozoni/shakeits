//! `shakeits check --typecheck-contracts`: type-check `@requires` /
//! `@ensures` clauses with a TypeScript checker running as a subprocess.
//!
//! The checker is `shakeits-tsc` (tsc-rs, built from `crates/shakeits_tscheck`,
//! see docs/tsc-rs.md), found next to this binary or on PATH. Set
//! `SHAKEITS_TSC` to use another `tsc`-compatible command (`tsc`, `tsgo`, ...).

use std::path::PathBuf;
use std::process::Command;

use shakeits_syntax::Lang;
use shakeits_syntax::typecheck::{ContractDiagnostic, map_diagnostics, synthesize};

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
    if lang == Lang::JavaScript {
        return Err("--typecheck-contracts does not support JavaScript files yet".into());
    }
    let synthetic = synthesize(source, lang);
    if synthetic.is_empty() {
        return Ok(Vec::new());
    }
    let bin = checker().ok_or(
        "--typecheck-contracts needs the `shakeits-tsc` helper (see docs/tsc-rs.md) \
         or SHAKEITS_TSC=<tsc-compatible command>",
    )?;
    let dir = std::env::temp_dir().join(format!("shakeits_tsc_{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("contracts.ts");
    std::fs::write(&file, &synthetic.source).map_err(|e| e.to_string())?;
    let out = Command::new(&bin)
        .current_dir(&dir)
        .args([
            "--noEmit", "--strict", "--target", "es2022", "--lib", "es2022",
        ])
        .args(["--types", "", "--pretty", "false", "contracts.ts"])
        .output();
    let _ = std::fs::remove_dir_all(&dir);
    let out = out.map_err(|e| format!("could not run {}: {e}", bin.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let diags = map_diagnostics(&synthetic, &text);
    if diags.is_empty() && out.status.code().is_none_or(|c| c >= 70) {
        return Err(format!(
            "{} failed: {}",
            bin.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(diags)
}
