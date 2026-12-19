//! Check or automatically prove exported obligations in a trusted Lake project.

use std::path::Path;
use std::process::ExitCode;

use serde_json::json;
use shakeits_syntax::{Lang, parse_module_as};
use shakeits_verify::{ProofChecker, ProofStatus, ProofSummary, plan};

pub const USAGE: &str = "\
USAGE:
    shakeits lean check [--require-lean] [--json] <DIR> <FILE>...
    shakeits lean prove [--json] <DIR> <FILE>...

Checks the Lean proofs in DIR (the Lake project `shakeits check --emit-lean` wrote)
of each obligation of FILE...: the theorem statement must be exactly the one
regenerated from the source, no sorry/admit/axiom/unsafe/native_decide/implemented_by,
and (when `lake` is on PATH) Lean must accept it using only the standard axioms.
Reports per obligation: proved in Lean, still sorry, statement mismatch, forbidden,
Lean error, or no proof file. Exits 1 on mismatch, forbidden or Lean error.
The prove command tries arithmetic tactics on untouched exports in a trusted
Lake project. Saves only checked proofs. Exits 1 for failed attempts, missing
Lean or no automatic proofs. Hand-written proofs are left to lean check.
    --require-lean   also exit 1 when `lake` is missing (proofs would go unchecked)
    --json           print one JSON document
";

pub fn run(args: &[String]) -> ExitCode {
    let automatic = match args.first().map(String::as_str) {
        Some("prove") => true,
        Some("check") => false,
        Some("--help" | "-h") => {
            print!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        _ => {
            eprint!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    let mut require = false;
    let mut json = false;
    let mut pos = Vec::new();
    for a in &args[1..] {
        match a.as_str() {
            "--require-lean" => require = true,
            "--json" => json = true,
            "--help" | "-h" => {
                print!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            flag if flag.starts_with('-') => {
                eprintln!("unknown option: {flag}\n{USAGE}");
                return ExitCode::from(2);
            }
            _ => pos.push(a.clone()),
        }
    }
    let Some((dir, files)) = pos.split_first().filter(|(_, f)| !f.is_empty()) else {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    };
    let mut checker = ProofChecker::new(Path::new(dir));
    let lean = checker.lean_available();
    if !lean && !json {
        println!(
            "note: `lake` not found on PATH; proofs get the textual checks only and none counts as proved"
        );
    }
    let mut summary = ProofSummary::default();
    let mut errors = Vec::new();
    let mut jout = Vec::new();
    for file in files {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: {file}: {e}");
                return ExitCode::from(2);
            }
        };
        let module = parse_module_as(&src, Lang::from_path(file));
        if !json {
            println!("{file}");
        }
        if !module.errors.is_empty() {
            errors.extend(
                module
                    .errors
                    .iter()
                    .map(|e| format!("{file}:{}: {}", e.line, e.message)),
            );
            continue;
        }
        for f in plan(&module) {
            let obligations = match f.obligations {
                Ok(obs) => obs,
                Err(e) => {
                    errors.push(format!(
                        "{file}:{}: {} skipped: {}",
                        e.line, f.name, e.message
                    ));
                    continue;
                }
            };
            for (n, ob) in obligations.iter().enumerate() {
                let status = if automatic {
                    checker.prove(&f.name, n, ob)
                } else {
                    checker.check(&f.name, n, ob)
                };
                summary.record(&status);
                if !json {
                    let mark = match &status {
                        ProofStatus::Proved | ProofStatus::Generated => "✓",
                        ProofStatus::Sorry
                        | ProofStatus::Preserved
                        | ProofStatus::Missing
                        | ProofStatus::NotExportable(_) => "-",
                        ProofStatus::Unchecked(_) => "?",
                        _ => "✗",
                    };
                    println!(
                        "  {mark} {} obligation {} ({file}:{}: {}): {}",
                        f.name,
                        n + 1,
                        ob.line,
                        ob.what,
                        status.describe()
                    );
                }
                jout.push(json!({
                    "file": file, "function": f.name, "obligation": n + 1,
                    "line": ob.line, "what": ob.what,
                    "status": status.label(), "detail": status.describe(),
                    "generated": status == ProofStatus::Generated,
                }));
            }
        }
    }
    let success = errors.is_empty() && summary.ok(automatic) && (!require || lean);
    let ProofSummary {
        proved,
        generated,
        preserved,
        sorry,
        missing,
        rejected,
        unchecked,
    } = summary;
    if json {
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "shakeits": env!("CARGO_PKG_VERSION"),
                "ok": success,
                "lean_available": lean,
                "summary": {"proved": proved, "sorry": sorry, "missing": missing,
                            "generated": generated, "preserved": preserved,
                            "rejected": rejected, "unchecked": unchecked},
                "errors": errors,
                "obligations": jout,
            }))
            .expect("report serializes")
        );
    } else {
        for error in errors {
            eprintln!("error: {error}");
        }
        if automatic {
            println!("  {generated} automatic proofs saved, {preserved} existing proofs preserved");
        }
        println!(
            "\n{proved} proved in Lean, {sorry} still sorry, {missing} without proof, {rejected} rejected, {unchecked} unchecked"
        );
        if require && !lean {
            eprintln!("error: --require-lean: `lake` not found on PATH");
        }
    }
    if success {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
