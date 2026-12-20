//! `shakeits doctor`: report what is installed and what is missing.

use std::path::Path;
use std::process::{Command, ExitCode};

use crate::{config, typecheck, update};

/// First line of `z3 --version`, or the reason it could not run.
pub fn z3_version(z3: &Path) -> Result<String, String> {
    let out = Command::new(z3)
        .arg("--version")
        .output()
        .map_err(|e| format!("could not run {}: {e}", z3.display()))?;
    if !out.status.success() {
        return Err(format!("{} --version failed", z3.display()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

pub fn run(_args: &[String]) -> ExitCode {
    let mut ok = true;
    println!("shakeits {}", env!("CARGO_PKG_VERSION"));
    println!("  target:  {}", update::target());
    if let Ok(exe) = std::env::current_exe() {
        println!("  binary:  {}", exe.display());
        let mcp = exe.with_file_name(if cfg!(windows) {
            "shakeits-mcp.exe"
        } else {
            "shakeits-mcp"
        });
        match mcp.is_file() {
            true => println!("  mcp:     {}", mcp.display()),
            false => println!("  mcp:     shakeits-mcp not next to this binary (optional)"),
        }
    }

    let (path, cfg) = match config::load() {
        Ok(v) => v,
        Err(e) => {
            println!("  config:  ✗ {e}");
            ok = false;
            (None, config::Config::default())
        }
    };
    if let Some(p) = &path {
        println!("  config:  {}", p.display());
    } else if ok {
        println!("  config:  none (run `shakeits init` to create shakeits.toml)");
    }

    let z3 = config::resolve_z3(None, &cfg);
    match z3_version(&z3) {
        Ok(v) => println!("  z3:      {v} ({})", z3.display()),
        Err(e) => {
            println!("  z3:      ✗ {e}");
            println!(
                "           install it (apt install z3, brew install z3, pip install z3-solver)"
            );
            println!(
                "           or point to it with --z3, $SHAKEITS_Z3 or [z3] path in shakeits.toml"
            );
            ok = false;
        }
    }
    match typecheck::checker() {
        Some(p) => println!(
            "  tsc:     {} (--typed requires a matching shakeits-tsc, --typecheck-contracts accepts tsc)",
            p.display()
        ),
        None => println!(
            "  tsc:     shakeits-tsc not found (optional; `shakeits update --with-tsc` installs it)"
        ),
    }
    if ok {
        println!("\nAll good.");
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
