//! `shakeits`: prove TypeScript and JavaScript functions meet their contracts.

use std::path::PathBuf;
use std::process::ExitCode;

use shakeits_syntax::ir::{ContextStatus, FunctionDoc};
use shakeits_syntax::{Lang, build, parse_module_as, stamp_contexts};
use shakeits_verify::{Verdict, check, plan};

const USAGE: &str = "\
shakeits: prove TypeScript/JavaScript functions meet their contracts

USAGE:
    shakeits check [OPTIONS] <FILE>...   verify every function that has a contract
    shakeits context [OPTIONS] <FILE>...
                                        list each function's @context: missing, unstamped,
                                        fresh, or stale (code changed since it was written)
    shakeits build <FILE.sts> [-o OUT]  turn a .sts file into plain .ts (contract lines
                                        blanked out, line numbers kept); stdout without -o

OPTIONS (check):
    --z3 <PATH>          solver binary (default: $SHAKEITS_Z3 or `z3` on PATH)
    --timeout <SECONDS>  per-obligation solver timeout (default: 10)
    --emit-smt <DIR>     also write each obligation as an SMT-LIB file into DIR
    --require-context    fail when a verified function's @context is missing or stale

OPTIONS (context):
    --stamp              after reviewing, stamp each context with the current code fingerprint
    --prompt             print a prompt asking an LLM to write or update each missing or
                         stale context (paste its answer back above the function)
";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("check") => run_check(&args[1..]),
        Some("build") => run_build(&args[1..]),
        Some("context") => run_context(&args[1..]),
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

fn run_context(args: &[String]) -> ExitCode {
    let stamp = args.iter().any(|a| a == "--stamp");
    let prompt = args.iter().any(|a| a == "--prompt");
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    if files.is_empty() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }
    let mut needs_work = false;
    for file in files {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: {file}: {e}");
                return ExitCode::from(2);
            }
        };
        let lang = Lang::from_path(file);
        let module = parse_module_as(&src, lang);
        if stamp {
            let (new_src, stamped) = stamp_contexts(&src, &module);
            if !stamped.is_empty() {
                if let Err(e) = std::fs::write(file, new_src) {
                    eprintln!("error: {file}: {e}");
                    return ExitCode::from(2);
                }
                println!("{file}: stamped {}", stamped.join(", "));
            }
            continue;
        }
        if prompt {
            for doc in &module.docs {
                if matches!(
                    doc.context_status(),
                    ContextStatus::Missing | ContextStatus::Stale { .. }
                ) {
                    print!("{}", context_prompt(file, lang, doc));
                }
            }
            continue;
        }
        println!("{file}");
        for doc in &module.docs {
            let status = match doc.context_status() {
                ContextStatus::Fresh => "fresh".to_string(),
                ContextStatus::Unstamped => "unstamped (review it, then --stamp)".to_string(),
                ContextStatus::Missing => {
                    needs_work = true;
                    "missing".to_string()
                }
                ContextStatus::Stale { stamp } => {
                    needs_work = true;
                    format!("STALE: stamped #{stamp}, code is now #{}", doc.fingerprint)
                }
            };
            println!("  {}:{} {}: {status}", file, doc.line, doc.name);
        }
    }
    if needs_work && !stamp && !prompt {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// A self-contained prompt an LLM (or a person) can answer with a new
/// `@context` block for one function.
fn context_prompt(file: &str, lang: Lang, doc: &FunctionDoc) -> String {
    let form = match lang {
        Lang::ShakeTs => {
            "ShakeITS syntax, directly above the function (above any @requires/@ensures lines):\n\n@context\n<your text>\n@end"
        }
        Lang::TypeScript | Lang::JavaScript => {
            "a tag inside the function's /** */ doc comment:\n\n * @context\n * <your text>\n * @end"
        }
    };
    let mut p = format!("=== {file}:{} `{}` ===\n", doc.line, doc.name);
    p.push_str(
        "Write the @context block for the function below. It is read by the next person or model that \
         changes this code, so explain what the code cannot say by itself: why the function exists, who \
         calls it and for what, the assumptions and facts it relies on, and what must stay true when it \
         changes. Do not restate the code or the contracts. Keep it under 10 lines.\n\n",
    );
    if let Some(old) = &doc.context {
        p.push_str("The current context was written for an older version of the code. Keep what is still true, fix what is not:\n");
        for l in old.text.lines() {
            p.push_str(&format!("> {l}\n"));
        }
        p.push('\n');
    }
    for r in &doc.requires {
        p.push_str(&format!("@requires {r}\n"));
    }
    for e in &doc.ensures {
        p.push_str(&format!("@ensures {e}\n"));
    }
    p.push_str(&format!(
        "```\n{}\n```\n\nAnswer with only the block, as {form}\n\n",
        doc.source.trim()
    ));
    p
}

fn run_check(args: &[String]) -> ExitCode {
    let mut z3 = PathBuf::from(std::env::var("SHAKEITS_Z3").unwrap_or_else(|_| "z3".into()));
    let mut timeout = 10u32;
    let mut emit_smt: Option<PathBuf> = None;
    let mut require_context = false;
    let mut files = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--z3" => z3 = it.next().map(PathBuf::from).unwrap_or(z3),
            "--timeout" => timeout = it.next().and_then(|t| t.parse().ok()).unwrap_or(timeout),
            "--emit-smt" => emit_smt = it.next().map(PathBuf::from),
            "--require-context" => require_context = true,
            f => files.push(f.to_string()),
        }
    }
    if files.is_empty() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }

    let (mut proved, mut failed, mut unknown, mut skipped) = (0, 0, 0, 0);
    let mut stale_elsewhere = 0;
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
        let verified: Vec<&str> = module
            .functions
            .iter()
            .filter(|f| f.verify)
            .map(|f| f.name.as_str())
            .collect();
        for doc in module
            .docs
            .iter()
            .filter(|d| !verified.contains(&d.name.as_str()))
        {
            if let ContextStatus::Stale { stamp } = doc.context_status() {
                stale_elsewhere += 1;
                println!(
                    "  ⚠ {} {file}:{}: @context is stale (stamped #{stamp}, code is now #{})",
                    doc.name, doc.line, doc.fingerprint
                );
                if require_context {
                    failed += 1;
                }
            }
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
            if let Some(doc) = module.docs.iter().find(|d| d.name == f.name) {
                match doc.context_status() {
                    ContextStatus::Fresh => {}
                    ContextStatus::Stale { stamp } => {
                        lines.push(format!(
                            "      ⚠ {file}:{}: @context is stale (stamped #{stamp}, code is now #{}): update it, then `shakeits context --stamp {file}`",
                            doc.context.as_ref().map_or(doc.line, |c| c.line),
                            doc.fingerprint
                        ));
                        if require_context {
                            ok = false;
                            failed += 1;
                        }
                    }
                    ContextStatus::Missing if require_context => {
                        ok = false;
                        failed += 1;
                        lines.push(format!("      ✗ {file}:{}: no @context block", doc.line));
                    }
                    ContextStatus::Unstamped if require_context => {
                        ok = false;
                        failed += 1;
                        lines.push(format!(
                            "      ✗ {file}:{}: @context was never stamped: review it, then `shakeits context --stamp {file}`",
                            doc.context.as_ref().map_or(doc.line, |c| c.line)
                        ));
                    }
                    ContextStatus::Missing | ContextStatus::Unstamped => {}
                }
            }
            let mark = if ok { "✓" } else { "✗" };
            println!("  {mark} {} ({} obligations)", f.name, obligations.len());
            for l in lines {
                println!("{l}");
            }
        }
    }
    if stale_elsewhere > 0 {
        println!(
            "\n{stale_elsewhere} other function(s) have a stale @context: see `shakeits context`"
        );
    }
    println!("\n{proved} proved, {failed} failed, {unknown} unknown, {skipped} functions skipped");
    if failed > 0 || unknown > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
