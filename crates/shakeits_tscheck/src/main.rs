//! `shakeits-tsc FILE.ts`: type-check one TypeScript file with tsc-rs and
//! print plain-text diagnostics (`file(line,col): error TSnnnn: message`).
//!
//! This is the only part of ShakeITS that links tsc-rs. It is a separate
//! binary because tsc-rs pins exact versions of its dependencies
//! (`smallvec = "=1.15.1"`, ...) that conflict with oxc's, so the two cannot
//! share one Cargo dependency graph. `shakeits check --typecheck-contracts`
//! runs it as a subprocess. Any `tsc`-compatible command line works there
//! too (set `SHAKEITS_TSC`), this one is just fast and needs no Node.
//!
//! `--shakeits-facts` selects a separate JSON protocol (docs/typed-frontend.md).

mod facts;

use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::process::ExitCode;
use std::rc::Rc;

use ts_goport::execute::execute_tsc::{TscCompilationHooks, command_line};
use ts_goport::execute::tsc::{System, Writer, new_os_system, write_go_output};
use ts_goport::gostd::context;

struct Hooks;

impl TscCompilationHooks for Hooks {
    fn build_mode(&self) -> bool {
        false
    }

    // Never emits: the run is always --noEmit.
    fn write_file(&self) -> Option<ts_goport::emitter::program_emit::WriteFile> {
        None
    }
}

enum Invocation {
    Text(Vec<String>),
    Facts(facts::Request),
}

fn run(invocation: Invocation) -> Result<(i32, Vec<u8>), String> {
    let sys = new_os_system().map_err(|s| format!("system init failed ({})", s.code()))?;
    let buffer: Rc<RefCell<Vec<u8>>> = Rc::new(RefCell::new(Vec::new()));
    let writer: Writer = buffer.clone();
    let sys: Rc<dyn System> = Rc::new(sys.with_writer(writer));
    let args = match invocation {
        Invocation::Facts(request) => return facts::run(sys, request),
        Invocation::Text(args) => args,
    };
    let result = catch_unwind(AssertUnwindSafe(|| {
        command_line(&context::background(), sys.clone(), &args, &Hooks)
    }))
    .map_err(|_| "tsc-rs panicked".to_string())?;
    let mut text = Vec::new();
    write_go_output(&mut text, &buffer.borrow()).map_err(|e| e.to_string())?;
    Ok((result.status.code(), text))
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: shakeits-tsc FILE.ts [tsc options]");
        eprintln!(
            "       shakeits-tsc --shakeits-facts [--stdin] FILE.ts | --project tsconfig.json [--stdin FILE.ts | --buffers]"
        );
        return ExitCode::from(2);
    }
    let invocation = if args[0] == "--shakeits-facts" {
        match facts::prepare(&args[1..]) {
            Ok(request) => Invocation::Facts(request),
            Err(message) => {
                eprintln!("shakeits-tsc: {message}");
                return ExitCode::from(2);
            }
        }
    } else {
        // Defaults for contract checking; later flags win.
        let mut full: Vec<String> = [
            "--noEmit", "--strict", "--target", "es2022", "--lib", "es2022", "--types", "",
            "--pretty", "false",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        full.append(&mut args);
        Invocation::Text(full)
    };
    // tsc-rs keeps its program in thread-local state and wants a big stack.
    let worker = std::thread::Builder::new()
        .name("tsc-rs".into())
        .stack_size(ts_goport::gostd::stack::max_stack_size())
        .spawn(move || run(invocation));
    match worker.map(|w| w.join()) {
        Ok(Ok(Ok((code, text)))) => {
            use std::io::Write;
            let _ = std::io::stdout().write_all(&text);
            ExitCode::from(u8::try_from(code).unwrap_or(1))
        }
        Ok(Ok(Err(e))) => {
            eprintln!("shakeits-tsc: {e}");
            ExitCode::from(70)
        }
        _ => {
            eprintln!("shakeits-tsc: worker thread failed");
            ExitCode::from(70)
        }
    }
}
