//! `shakeits lean check DIR FILE...`: check finished Lean proofs of exported
//! obligations back (see `shakeits_verify::leancheck`).

use std::path::Path;
use std::process::ExitCode;

use serde_json::json;
use shakeits_syntax::{Lang, parse_module_as};
use shakeits_verify::{ProofChecker, ProofStatus, plan};

pub const USAGE: &str = "\
USAGE:
    shakeits lean check [--require-lean] [--json] <DIR> <FILE>...

Checks the Lean proofs in DIR (the Lake project `shakeits check --emit-lean` wrote)
of each obligation of FILE...: the theorem statement must be exactly the one
regenerated from the source, no sorry/admit/axiom/unsafe/native_decide/implemented_by,
and (when `lake` is on PATH) Lean must accept it using only the standard axioms.
Reports per obligation: proved in Lean, still sorry, statement mismatch, forbidden,
Lean error, or no proof file. Exits 1 on mismatch, forbidden or Lean error.
    --require-lean   also exit 1 when `lake` is missing (proofs would go unchecked)
    --json           print one JSON document
";

pub fn run(args: &[String]) -> ExitCode {
    if args.first().map(String::as_str) != Some("check") {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }
    let mut require = false;
    let mut json = false;
    let mut pos = Vec::new();
    for a in &args[1..] {
        match a.as_str() {
            "--require-lean" => require = true,
            "--json" => json = true,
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
    let (mut proved, mut sorry, mut missing, mut bad, mut unchecked) = (0, 0, 0, 0, 0);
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
        for f in plan(&module) {
            let Ok(obligations) = f.obligations else {
                continue;
            };
            for (n, ob) in obligations.iter().enumerate() {
                let status = checker.check(&f.name, n, ob);
                match &status {
                    ProofStatus::Proved => proved += 1,
                    ProofStatus::Sorry => sorry += 1,
                    ProofStatus::Missing | ProofStatus::NotExportable(_) => missing += 1,
                    ProofStatus::Unchecked(_) => unchecked += 1,
                    _ => bad += 1,
                }
                if !json {
                    let mark = match &status {
                        ProofStatus::Proved => "✓",
                        ProofStatus::Sorry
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
                }));
            }
        }
    }
    let success = bad == 0 && !(require && !lean);
    if json {
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "shakeits": env!("CARGO_PKG_VERSION"),
                "ok": success,
                "lean_available": lean,
                "summary": {"proved": proved, "sorry": sorry, "missing": missing,
                            "rejected": bad, "unchecked": unchecked},
                "obligations": jout,
            }))
            .expect("report serializes")
        );
    } else {
        println!(
            "\n{proved} proved in Lean, {sorry} still sorry, {missing} without proof, {bad} rejected, {unchecked} unchecked"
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
