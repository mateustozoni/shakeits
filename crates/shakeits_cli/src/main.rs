//! `shakeits`: prove TypeScript and JavaScript functions meet their contracts.

use std::path::PathBuf;
use std::process::ExitCode;

use shakeits_syntax::{Lang, build, parse_module_as};
use shakeits_verify::{Verdict, check, plan};

const USAGE: &str = "\
shakeits: prove TypeScript/JavaScript functions meet their contracts

USAGE:
    shakeits check [OPTIONS] <FILE>...   verify every function that has a contract
    shakeits build <FILE.sts> [-o OUT]  turn a .sts file into plain .ts (contract lines
                                        blanked out, line numbers kept); stdout without -o

OPTIONS (check):
    --z3 <PATH>          solver binary (default: $SHAKEITS_Z3 or `z3` on PATH)
    --timeout <SECONDS>  per-obligation solver timeout (default: 10)
    --emit-smt <DIR>     also write each obligation as an SMT-LIB file into DIR
";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("check") => run_check(&args[1..]),
        Some("build") => run_build(&args[1..]),
        Some("--version" | "-V") => {
            println!("shakeits {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        _ => {
            eprint!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn run_build(args: &[String]) -> ExitCode {
    let (input, output) = match args {
        [i] => (i, None),
        [i, o, out] if o == "-o" => (i, Some(out)),
        _ => {
            eprint!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    let src = match std::fs::read_to_string(input) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {input}: {e}");
            return ExitCode::from(2);
        }
    };
    let ts = build(&src);
    match output {
        None => print!("{ts}"),
        Some(out) => {
            if let Err(e) = std::fs::write(out, ts) {
                eprintln!("error: {out}: {e}");
                return ExitCode::from(2);
            }
        }
    }
    ExitCode::SUCCESS
}

fn run_check(args: &[String]) -> ExitCode {
    let mut z3 = PathBuf::from(std::env::var("SHAKEITS_Z3").unwrap_or_else(|_| "z3".into()));
    let mut timeout = 10u32;
    let mut emit_smt: Option<PathBuf> = None;
    let mut files = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--z3" => z3 = it.next().map(PathBuf::from).unwrap_or(z3),
            "--timeout" => timeout = it.next().and_then(|t| t.parse().ok()).unwrap_or(timeout),
            "--emit-smt" => emit_smt = it.next().map(PathBuf::from),
            f => files.push(f.to_string()),
        }
    }
    if files.is_empty() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }

    let (mut proved, mut failed, mut unknown, mut skipped) = (0, 0, 0, 0);
    for file in &files {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: {file}: {e}");
                return ExitCode::from(2);
            }
        };
        let module = parse_module_as(&src, Lang::from_path(file));
        println!("{file}");
        for e in &module.errors {
            println!("  ! {file}:{}: {}", e.line, e.message);
            failed += 1;
        }
        for f in plan(&module) {
            let obligations = match f.obligations {
                Err(e) => {
                    println!("  - {} skipped: {file}:{}: {}", f.name, e.line, e.message);
                    skipped += 1;
                    continue;
                }
                Ok(o) => o,
            };
            let mut lines = Vec::new();
            let mut ok = true;
            for (n, ob) in obligations.iter().enumerate() {
                if let Some(dir) = &emit_smt {
                    let _ = std::fs::create_dir_all(dir);
                    let _ =
                        std::fs::write(dir.join(format!("{}_{}.smt2", f.name, n + 1)), &ob.script);
                }
                match check(ob, &z3, timeout) {
                    Verdict::Proved => proved += 1,
                    Verdict::Refuted(model) => {
                        ok = false;
                        failed += 1;
                        let cex: Vec<String> =
                            model.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                        lines.push(format!(
                            "      ✗ {file}:{}: {} — counterexample: {}",
                            ob.line,
                            ob.what,
                            cex.join(", ")
                        ));
                    }
                    Verdict::Unknown(why) => {
                        ok = false;
                        unknown += 1;
                        lines.push(format!("      ? {file}:{}: {} — {why}", ob.line, ob.what));
                    }
                }
            }
            let mark = if ok { "✓" } else { "✗" };
            println!("  {mark} {} ({} obligations)", f.name, obligations.len());
            for l in lines {
                println!("{l}");
            }
        }
    }
    println!("\n{proved} proved, {failed} failed, {unknown} unknown, {skipped} functions skipped");
    if failed > 0 || unknown > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
