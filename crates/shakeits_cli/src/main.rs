//! `shakeits`: prove TypeScript and JavaScript functions meet their contracts.

mod config;
mod doctor;
mod fill;
mod init;
mod inputs;
mod jsonout;
mod leancmd;
mod lsp;
mod typecheck;
mod update;

use std::path::PathBuf;
use std::process::ExitCode;

use shakeits_syntax::compiler as typed;
use shakeits_syntax::ir::ContextStatus;
use shakeits_syntax::prompts::context_prompt;
use shakeits_syntax::strict::strict_findings;
use shakeits_syntax::{Lang, parse_for_context, stamp_contexts, try_build};
use shakeits_verify::{ProofStatus, Verdict, check, plan_with};

const USAGE: &str = "\
shakeits: prove TypeScript/JavaScript functions meet their contracts (research preview)

USAGE:
    shakeits check [OPTIONS] <FILE>...   verify every function that has a contract
    shakeits check --project <CONFIG> [FILE]...
                                        check selected files or all configured roots
    shakeits context [OPTIONS] <FILE>...
                                        list each function's @context: missing, unstamped,
                                        fresh, or stale (code changed since it was written)
    shakeits build [--fill-context] <FILE.sts> [-o OUT]
                                        turn a .sts file into plain .ts (contract lines
                                        blanked out, line numbers kept); stdout without -o
    shakeits lean check [--require-lean] [--json] <DIR> <FILE>...
                                        check finished Lean proofs of exported obligations
                                        (see README, \"Hard obligations: Lean 4\")
    shakeits lean prove [--json] <DIR> <FILE>...
                                        try automatic proofs on untouched exports in a
                                        trusted Lake project, saving only checked proofs
    shakeits lsp                        Language Server over stdio: diagnostics, code actions
                                        and lenses in editors (see README, \"Editor (LSP)\")
    shakeits init [--skill] [DIR]       start a project: shakeits.toml, hello.sts, AGENTS.md
                                        (--skill also installs the agent skill in .claude/skills)
    shakeits doctor                     show version, z3 and config, and what is missing
    shakeits update [--version vX.Y.Z] [--with-tsc]
                                        replace this binary with a GitHub release
                                        (--with-tsc also installs the shakeits-tsc helper)

OPTIONS (check):
    --z3 <PATH>          solver binary (default: $SHAKEITS_Z3 or `z3` on PATH)
    --timeout <SECONDS>  per-obligation solver timeout (default: 10)
    --emit-smt <DIR>     also write each obligation as an SMT-LIB file into DIR
    --emit-lean <DIR>    write each obligation Z3 did not prove (refuted ones too, marked)
                         as a Lean 4 theorem with `sorry` into a Lake project in DIR
    --lean-all           with --emit-lean, export proved obligations as well
    --lean-proofs <DIR>  obligations Z3 could not decide count as proved when DIR holds a
                         Lean proof Lean accepts for exactly that statement (needs `lake`)
    --json               print one JSON document instead of text (for tools and agents)
    --require-context    fail when a verified function's @context is missing or stale
    --require-termination
                         fail when a verified function has a loop without @decreases, or
                         is recursive or calls something that may not terminate
    --strict             also fail on TypeScript holes: any, `as` casts, non-null `!`,
                         @ts-ignore, eval, declare (see README, \"Strict mode\")
    --typed              resolve imports and inferred signatures, then check contracts
                         with the matching shakeits-tsc helper (experimental)
    --project <CONFIG>   use a strict tsconfig.json (implies --typed). With no
                         files, check its TypeScript and JavaScript roots
    --typecheck-contracts
                         require boolean @requires/@ensures/@invariant in TS or JS
                         (experimental, needs `shakeits-tsc`; see docs/tsc-rs.md)
    --float              model `number` as an IEEE 754 double (NaN, Infinity, rounding)
                         instead of a real (see README, \"Floating point\")

Settings can also live in shakeits.toml (found from the current directory upward);
flags and $SHAKEITS_Z3 win over it. `shakeits init` writes a starter file.

OPTIONS (context):
    --stamp              after reviewing, stamp each context with the current code fingerprint
    --prompt             print a prompt asking an LLM to write or update each missing or
                         stale context (paste its answer back above the function)
    --fill               write each missing or stale context with a command you configure
                         (shakeits.toml [context] command, $SHAKEITS_CONTEXT_CMD or --command),
                         then stamp it; fresh contexts are never touched
    --dry-run            with --fill: show what would be written, change nothing
    --command <CMD>      with --fill: the command (gets the prompt on stdin, prints the text)
    --timeout <SECONDS>  with --fill: per-function time limit (default: 120)

OPTIONS (build):
    --fill-context       first fill missing or stale contexts in the .sts file, as
                         `context --fill` does (also takes --dry-run, --command, --timeout)
";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("check") => run_check(&args[1..]),
        Some("build") => run_build(&args[1..]),
        Some("context") => run_context(&args[1..]),
        Some("lsp") => lsp::run(&args[1..]),
        Some("lean") => leancmd::run(&args[1..]),
        Some("init") => init::run(&args[1..]),
        Some("doctor") => doctor::run(&args[1..]),
        Some("update") => update::run(&args[1..]),
        Some("--help" | "-h" | "help") => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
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
    let mut fill_opts = FillArgs::default();
    let mut fill_context = false;
    let mut input: Option<&String> = None;
    let mut output: Option<&String> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--fill-context" => fill_context = true,
            "-o" => match it.next() {
                Some(o) if output.is_none() => output = Some(o),
                _ => {
                    eprint!("{USAGE}");
                    return ExitCode::from(2);
                }
            },
            f if fill_opts.take(f, &mut it) => {}
            f if f.starts_with('-') => {
                eprint!("{USAGE}");
                return ExitCode::from(2);
            }
            _ if input.is_none() => input = Some(a),
            _ => {
                eprint!("{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    let Some(input) = input else {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    };
    let mut src = match std::fs::read_to_string(input) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {input}: {e}");
            return ExitCode::from(2);
        }
    };
    if fill_context {
        // The build output may go to stdout, so the summary goes to stderr.
        let opts = match fill_opts.options() {
            Ok(o) => o,
            Err(code) => return code,
        };
        match fill::fill_file(input, &src, &opts, &mut |l| eprintln!("{l}")) {
            // On a dry run the build uses the file as it is.
            Ok((new_src, r)) => {
                if !opts.dry_run {
                    src = new_src;
                }
                if r.failed > 0 {
                    eprintln!("{} context(s) could not be filled", r.failed);
                }
            }
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        }
    }
    let ts = match try_build(&src) {
        Ok(ts) => ts,
        Err(e) => {
            eprintln!("error: {input}:{}: {}", e.line, e.message);
            return ExitCode::FAILURE;
        }
    };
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

/// Flags shared by `context --fill` and `build --fill-context`.
#[derive(Default)]
struct FillArgs {
    dry_run: bool,
    command: Option<String>,
    timeout: Option<u64>,
}

impl FillArgs {
    /// Consume `flag` (and its value) if it is one of ours.
    fn take<'a>(&mut self, flag: &str, it: &mut impl Iterator<Item = &'a String>) -> bool {
        match flag {
            "--dry-run" => self.dry_run = true,
            "--command" => self.command = it.next().cloned(),
            "--timeout" => self.timeout = it.next().and_then(|v| v.parse().ok()),
            _ => return false,
        }
        true
    }

    fn options(&self) -> Result<fill::Options, ExitCode> {
        let (_, cfg) = config::load().map_err(|e| {
            eprintln!("error: {e}");
            ExitCode::from(2)
        })?;
        let Some(cmd) = fill::resolve_command(self.command.as_deref(), &cfg) else {
            eprintln!("{}", fill::NO_COMMAND);
            return Err(ExitCode::from(2));
        };
        let argv = fill::split_args(&cmd).map_err(|e| {
            eprintln!("error: context command: {e}");
            ExitCode::from(2)
        })?;
        let secs = self
            .timeout
            .or(cfg.context_timeout.map(u64::from))
            .unwrap_or(fill::DEFAULT_TIMEOUT);
        Ok(fill::Options {
            argv,
            timeout: std::time::Duration::from_secs(secs),
            dry_run: self.dry_run,
        })
    }
}

fn run_context(args: &[String]) -> ExitCode {
    let stamp = args.iter().any(|a| a == "--stamp");
    let prompt = args.iter().any(|a| a == "--prompt");
    let mut fill_args = FillArgs::default();
    let mut do_fill = false;
    let mut files: Vec<&String> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--stamp" | "--prompt" => {}
            "--fill" => do_fill = true,
            f if fill_args.take(f, &mut it) => {}
            f if f.starts_with("--") => {
                eprint!("{USAGE}");
                return ExitCode::from(2);
            }
            _ => files.push(a),
        }
    }
    if files.is_empty() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }
    if do_fill {
        return run_fill(&files, &fill_args);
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
        let module = match parse_for_context(&src, lang) {
            Ok(module) => module,
            Err(e) => {
                eprintln!("error: {file}:{}: {}", e.line, e.message);
                return ExitCode::FAILURE;
            }
        };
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

fn run_fill(files: &[&String], args: &FillArgs) -> ExitCode {
    let opts = match args.options() {
        Ok(o) => o,
        Err(code) => return code,
    };
    let (mut filled, mut failed) = (0, 0);
    for file in files {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: {file}: {e}");
                return ExitCode::from(2);
            }
        };
        match fill::fill_file(file, &src, &opts, &mut |l| println!("{l}")) {
            Ok((_, r)) => {
                filled += r.filled;
                failed += r.failed;
            }
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        }
    }
    let verb = if opts.dry_run { "would fill" } else { "filled" };
    println!("{verb} {filled} context(s), {failed} failed");
    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn run_check(args: &[String]) -> ExitCode {
    let (_, cfg) = match config::load() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let mut z3_flag: Option<String> = None;
    let mut timeout = cfg.timeout.unwrap_or(10);
    let mut emit_smt: Option<PathBuf> = None;
    let mut emit_lean: Option<PathBuf> = None;
    let mut lean_all = false;
    let mut lean_proofs: Option<PathBuf> = None;
    let mut require_context = cfg.require_context.unwrap_or(false);
    let mut require_termination = cfg.require_termination.unwrap_or(false);
    let mut strict = cfg.strict.unwrap_or(false);
    let mut float = cfg.float.unwrap_or(false);
    let mut typecheck_contracts = cfg.typecheck_contracts.unwrap_or(false);
    let mut typed = cfg.typed.unwrap_or(false);
    let mut project = cfg.project.clone();
    let mut json = false;
    let mut files = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--z3" => z3_flag = it.next().cloned().or(z3_flag),
            "--timeout" => timeout = it.next().and_then(|t| t.parse().ok()).unwrap_or(timeout),
            "--emit-smt" => emit_smt = it.next().map(PathBuf::from),
            "--emit-lean" => emit_lean = it.next().map(PathBuf::from),
            "--lean-all" => lean_all = true,
            "--lean-proofs" => lean_proofs = it.next().map(PathBuf::from),
            "--require-context" => require_context = true,
            "--require-termination" => require_termination = true,
            "--strict" => strict = true,
            "--float" => float = true,
            "--typecheck-contracts" => typecheck_contracts = true,
            "--typed" => typed = true,
            "--project" => {
                let Some(p) = it.next().filter(|s| !s.is_empty() && !s.starts_with("--")) else {
                    eprintln!("error: --project needs a tsconfig path");
                    return ExitCode::from(2);
                };
                project = Some(PathBuf::from(p));
            }
            "--json" => json = true,
            f => files.push(f.to_string()),
        }
    }
    typed |= project.is_some();
    let z3 = config::resolve_z3(z3_flag.as_deref(), &cfg);
    if files.is_empty() && project.is_none() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }
    // In JSON mode nothing but the final document goes to stdout.
    macro_rules! say {
        ($($t:tt)*) => { if !json { println!($($t)*); } };
    }

    let mut lean_names = shakeits_verify::ExportNames::default();
    let mut smt_names = shakeits_verify::ExportNames::default();
    if let Some(dir) = &emit_lean {
        lean_names = match shakeits_verify::ExportNames::in_dir(&dir.join("Obligations"), "lean") {
            Ok(names) => names,
            Err(e) => {
                eprintln!("--emit-lean: {}: {e}", dir.display());
                return ExitCode::from(2);
            }
        };
    }
    if let Some(dir) = &emit_smt {
        smt_names = match shakeits_verify::ExportNames::in_dir(dir, "smt2") {
            Ok(names) => names,
            Err(e) => {
                eprintln!("--emit-smt: {}: {e}", dir.display());
                return ExitCode::from(2);
            }
        };
    }
    let mut proof_checker = lean_proofs
        .as_deref()
        .map(shakeits_verify::ProofChecker::new);
    if let Some(c) = &proof_checker
        && !c.lean_available()
    {
        eprintln!("warning: --lean-proofs: `lake` not found on PATH; Lean proofs are not checked");
    }
    let (mut proved, mut failed, mut unknown, mut skipped) = (0, 0, 0, 0);
    let mut stale_elsewhere = 0;
    let mut json_files = Vec::new();
    for input in inputs::load(&files, typed, project.as_deref()) {
        let input = match input {
            Ok(input) => input,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        };
        let file = &input.path;
        let src = input.source;
        say!("{file}");
        let mut jfile = jsonout::FileReport::new(file);
        let module = match input.analysis {
            Ok(analysis) => {
                for issue in analysis.issues {
                    say!(
                        "  ✗ {file}:{}:{}: {}",
                        issue.line,
                        issue.column,
                        issue.message
                    );
                    jfile
                        .errors
                        .push((issue.line.into(), Some(issue.column), issue.message));
                    failed += 1;
                }
                analysis.module
            }
            Err(error) => {
                say!("  ! {file}: {error}");
                jfile.errors.push((1, None, error));
                failed += 1;
                json_files.push(jfile);
                continue;
            }
        };
        for e in &module.errors {
            say!("  ! {file}:{}: {}", e.line, e.message);
            jfile.errors.push((e.line as u64, None, e.message.clone()));
            failed += 1;
        }
        if typecheck_contracts && !typed {
            match typecheck::check_contracts(&src, Lang::from_path(file)) {
                Ok(diags) => {
                    for d in diags {
                        let msg = format!(
                            "@{} of {}: TS{}: {} (in `{}`)",
                            d.clause_kind, d.function, d.code, d.message, d.clause
                        );
                        say!("  ✗ {file}:{}:{}: {msg}", d.line, d.column);
                        jfile.errors.push((d.line as u64, Some(d.column), msg));
                        failed += 1;
                    }
                }
                Err(e) => {
                    eprintln!("error: {file}: {e}");
                    return ExitCode::from(2);
                }
            }
        }
        if strict {
            for f in strict_findings(&src, Lang::from_path(file)) {
                say!("  ✗ {file}:{}: [{}] {}", f.line, f.rule, f.message);
                jfile.strict.push(f);
                failed += 1;
            }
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
                say!(
                    "  ⚠ {} {file}:{}: @context is stale (stamped #{stamp}, code is now #{})",
                    doc.name,
                    doc.line,
                    doc.fingerprint
                );
                jfile.stale_context.push(doc.name.clone());
                if require_context {
                    failed += 1;
                }
            }
        }
        for f in plan_with(&module, shakeits_verify::Options { float }) {
            let mut jfn = jsonout::FunctionReport::new(&f.name, f.line as u64);
            let obligations = match f.obligations {
                Err(e) => {
                    say!("  - {} skipped: {file}:{}: {}", f.name, e.line, e.message);
                    jfn.skipped = Some((e.line as u64, e.message.clone()));
                    jfile.functions.push(jfn);
                    skipped += 1;
                    continue;
                }
                Ok(o) => o,
            };
            let mut lines = Vec::new();
            let mut ok = true;
            for (n, ob) in obligations.iter().enumerate() {
                if let Some(dir) = &emit_smt {
                    let stem = smt_names.claim(format!("{}_{}", f.name, n + 1));
                    let path = dir.join(format!("{stem}.smt2"));
                    if let Err(e) =
                        std::fs::create_dir_all(dir).and_then(|_| std::fs::write(&path, &ob.script))
                    {
                        eprintln!("--emit-smt: {}: {e}", path.display());
                        return ExitCode::from(2);
                    }
                }
                let mut verdict = check(ob, &z3, timeout);
                let mut by_lean = false;
                if let (Some(c), Verdict::Unknown(why)) = (&mut proof_checker, &verdict) {
                    let status = c.check(&f.name, n, ob);
                    if status == ProofStatus::Proved {
                        by_lean = true;
                        verdict = Verdict::Proved;
                    } else if !matches!(status, ProofStatus::Missing | ProofStatus::Sorry) {
                        verdict = Verdict::Unknown(format!(
                            "{why}; Lean proof rejected: {}",
                            status.describe()
                        ));
                    }
                }
                if by_lean {
                    jfn.by_lean.push(n);
                }
                jfn.obligations
                    .push((ob.line as u64, ob.what.clone(), verdict.clone()));
                if let Some(dir) = &emit_lean {
                    export_lean(dir, &mut lean_names, &f.name, n, ob, &verdict, lean_all);
                }
                match verdict {
                    Verdict::Proved => {
                        proved += 1;
                        if by_lean {
                            lines.push(format!(
                                "      ✓ {file}:{}: {} — proved in Lean",
                                ob.line, ob.what
                            ));
                        }
                    }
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
                let status = doc.context_status();
                jfn.context = Some(jsonout::context_label(&status));
                match status {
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
            if require_termination && !f.terminates {
                ok = false;
                failed += 1;
                let (l, why) = f.termination_gap.clone().unwrap_or_default();
                lines.push(format!(
                    "      ✗ {file}:{l}: may not terminate: {why} (--require-termination)"
                ));
            }
            // "terminates" is a claim about loops: only made for functions
            // that have some, and only when every obligation was proved.
            let terminates = ok && (f.loops > 0 || f.recursive) && f.terminates;
            jfn.terminates = terminates;
            let mark = if ok { "✓" } else { "✗" };
            let tag = if terminates { ", terminates" } else { "" };
            say!(
                "  {mark} {} ({} obligations{tag})",
                f.name,
                obligations.len()
            );
            for l in lines {
                say!("{l}");
            }
            jfn.ok = ok;
            jfile.functions.push(jfn);
        }
        json_files.push(jfile);
    }
    if stale_elsewhere > 0 {
        say!("\n{stale_elsewhere} other function(s) have a stale @context: see `shakeits context`");
    }
    say!("\n{proved} proved, {failed} failed, {unknown} unknown, {skipped} functions skipped");
    // The plan only contains functions that opted into verification.
    // An unsupported body is a distinct outcome, never a successful check.
    let success = failed == 0 && unknown == 0 && skipped == 0;
    if json {
        let summary = jsonout::Summary {
            proved,
            failed,
            unknown,
            skipped,
        };
        println!(
            "{}",
            serde_json::to_string_pretty(&jsonout::report(
                env!("CARGO_PKG_VERSION"),
                success,
                &summary,
                &json_files
            ))
            .expect("report serializes")
        );
    }
    if success {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Write one obligation as a Lean theorem, unless Z3 proved it and `all` is off.
fn export_lean(
    dir: &std::path::Path,
    used: &mut shakeits_verify::ExportNames,
    function: &str,
    n: usize,
    ob: &shakeits_verify::Obligation,
    verdict: &Verdict,
    all: bool,
) {
    let note = match verdict {
        Verdict::Proved if all => {
            "Z3 proved this obligation; exported for completeness.".to_string()
        }
        Verdict::Proved => return,
        Verdict::Refuted(model) => {
            let cex: Vec<String> = model.iter().map(|(k, v)| format!("{k} = {v}")).collect();
            format!(
                "REFUTED: Z3 found a counterexample ({}), so this statement is false and has no proof. Fix the code or its contract.",
                cex.join(", ")
            )
        }
        Verdict::Unknown(why) => format!("Z3 could not decide this obligation: {why}."),
    };
    let name = used.claim(shakeits_verify::theorem_name(function, n + 1));
    let result = shakeits_verify::to_lean(ob, &name, &note)
        .map_err(|e| e.to_string())
        .and_then(|text| {
            shakeits_verify::write_theorem(dir, &name, &text)
                .and_then(|_| shakeits_verify::write_project(dir))
                .map_err(|e| e.to_string())
        });
    if let Err(e) = result {
        eprintln!("warning: --emit-lean: {function} obligation {}: {e}", n + 1);
    }
}
