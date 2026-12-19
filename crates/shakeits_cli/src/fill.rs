//! `shakeits context --fill`: ask a user-configured command to write the
//! `@context` of every missing or stale function, then place and stamp it.
//!
//! The command is provider-agnostic: it gets one function's prompt on stdin
//! and prints the context text on stdout (`claude -p`, `llm`, a script...).
//! It is split into arguments here and run directly, without a shell.

use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use shakeits_syntax::ir::ContextStatus;
use shakeits_syntax::prompts::context_fill_prompt;
use shakeits_syntax::{Lang, clean_context_text, parse_for_context, write_contexts};

use crate::config::Config;

pub const NO_COMMAND: &str = "\
no command configured to write @context text.
Set one of:
  shakeits.toml:               [context] command = \"claude -p\"
  environment:                 SHAKEITS_CONTEXT_CMD=\"claude -p\"
  flag:                        --command \"claude -p\"
The command gets one function's prompt on stdin and prints the text on stdout.
Without one, use `shakeits context --prompt FILE` and answer it yourself, or let an
agent do it with the MCP tools shakeits_context_prompt and shakeits_stamp.";

pub const DEFAULT_TIMEOUT: u64 = 120;

/// `--command`, then `$SHAKEITS_CONTEXT_CMD`, then `[context] command`.
pub fn resolve_command(flag: Option<&str>, cfg: &Config) -> Option<String> {
    flag.map(str::to_string)
        .or_else(|| std::env::var("SHAKEITS_CONTEXT_CMD").ok())
        .or_else(|| cfg.context_command.clone())
        .filter(|c| !c.trim().is_empty())
}

/// Split a command line into arguments: whitespace separates, `'...'` is
/// literal, `"..."` allows `\"` and `\\`, and a backslash outside quotes
/// escapes the next character. No expansion of any kind.
pub fn split_args(s: &str) -> Result<Vec<String>, String> {
    let mut args = Vec::new();
    let mut cur = String::new();
    let mut in_arg = false;
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        match c {
            c if c.is_whitespace() => {
                if in_arg {
                    args.push(std::mem::take(&mut cur));
                    in_arg = false;
                }
            }
            '\'' => {
                in_arg = true;
                loop {
                    match chars.next() {
                        Some('\'') => break,
                        Some(c) => cur.push(c),
                        None => return Err("unterminated ' in command".into()),
                    }
                }
            }
            '"' => {
                in_arg = true;
                loop {
                    match chars.next() {
                        Some('"') => break,
                        Some('\\') => match chars.next() {
                            Some(c @ ('"' | '\\')) => cur.push(c),
                            Some(c) => {
                                cur.push('\\');
                                cur.push(c);
                            }
                            None => return Err("unterminated \" in command".into()),
                        },
                        Some(c) => cur.push(c),
                        None => return Err("unterminated \" in command".into()),
                    }
                }
            }
            '\\' => {
                in_arg = true;
                match chars.next() {
                    Some(c) => cur.push(c),
                    None => cur.push('\\'),
                }
            }
            c => {
                in_arg = true;
                cur.push(c);
            }
        }
    }
    if in_arg {
        args.push(cur);
    }
    if args.is_empty() {
        return Err("empty command".into());
    }
    Ok(args)
}

/// Run `argv` with `input` on stdin; return its stdout. Kills it after `timeout`.
pub fn run_command(argv: &[String], input: &str, timeout: Duration) -> Result<String, String> {
    let mut child = Command::new(&argv[0])
        .args(&argv[1..])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run `{}`: {e}", argv[0]))?;
    let mut stdin = child.stdin.take().expect("piped");
    let input = input.to_string();
    // Feed and drain on threads so a chatty or slow child cannot deadlock us.
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let mut out = child.stdout.take().expect("piped");
    let mut err = child.stderr.take().expect("piped");
    let reader = std::thread::spawn(move || {
        let mut b = Vec::new();
        let _ = out.read_to_end(&mut b);
        b
    });
    let err_reader = std::thread::spawn(move || {
        let mut b = Vec::new();
        let _ = err.read_to_end(&mut b);
        b
    });
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s,
            Ok(None) if start.elapsed() >= timeout => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("timed out after {}s", timeout.as_secs()));
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(10)),
            Err(e) => return Err(format!("waiting for the command: {e}")),
        }
    };
    let _ = writer.join();
    let stdout = reader.join().unwrap_or_default();
    let stderr = err_reader.join().unwrap_or_default();
    if !status.success() {
        let msg = String::from_utf8_lossy(&stderr);
        let msg = msg.trim();
        let tail: String = msg
            .chars()
            .rev()
            .take(300)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect();
        return Err(format!(
            "the command failed ({status}){}{tail}",
            if tail.is_empty() { "" } else { ": " }
        ));
    }
    String::from_utf8(stdout).map_err(|_| "the command printed invalid UTF-8".to_string())
}

pub struct Options {
    pub argv: Vec<String>,
    pub timeout: Duration,
    pub dry_run: bool,
}

#[derive(Default)]
pub struct Report {
    pub filled: usize,
    pub failed: usize,
}

/// Fill every missing or stale context in `file`, reporting each step to
/// `say`. Fresh and unstamped contexts are never touched. Writes the file
/// unless `opts.dry_run`. Returns the resulting source (also when dry).
pub fn fill_file(
    file: &str,
    src: &str,
    opts: &Options,
    say: &mut dyn FnMut(&str),
) -> Result<(String, Report), String> {
    let lang = Lang::from_path(file);
    let module = parse_for_context(src, lang).map_err(|e| format!("{file}: {e}"))?;
    let mut report = Report::default();
    let mut texts: Vec<(u32, String)> = Vec::new();
    for doc in &module.docs {
        let status = doc.context_status();
        if !matches!(status, ContextStatus::Missing | ContextStatus::Stale { .. }) {
            continue;
        }
        let label = format!("{file}:{} {}", doc.line, doc.name);
        let prompt = context_fill_prompt(file, lang, doc);
        let answer =
            run_command(&opts.argv, &prompt, opts.timeout).and_then(|raw| clean_context_text(&raw));
        match answer {
            Ok(text) => {
                say(&format!(
                    "{label}: {}",
                    if doc.context.is_some() {
                        "context updated"
                    } else {
                        "context added"
                    }
                ));
                if let Some(old) = &doc.context {
                    for l in old.text.lines() {
                        say(&format!("  - {l}"));
                    }
                }
                for l in text.lines() {
                    say(&format!("  + {l}"));
                }
                texts.push((doc.line, text));
            }
            Err(why) => {
                report.failed += 1;
                say(&format!("{label}: skipped: {why}"));
            }
        }
    }
    if texts.is_empty() {
        return Ok((src.to_string(), report));
    }
    let (new_src, failed) = write_contexts(src, lang, &module, &texts);
    for (line, why) in &failed {
        report.failed += 1;
        say(&format!("{file}:{line}: not written: {why}"));
    }
    report.filled = texts.len() - failed.len();
    if !opts.dry_run && report.filled > 0 {
        parse_for_context(&new_src, lang).map_err(|e| format!("{file}: {e}"))?;
        std::fs::write(file, &new_src).map_err(|e| format!("{file}: {e}"))?;
    }
    Ok((new_src, report))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_like_a_shell_without_expanding() {
        assert_eq!(split_args("claude -p").unwrap(), ["claude", "-p"]);
        assert_eq!(
            split_args(r#"a 'b c' "d \"e\" f" g\ h"#).unwrap(),
            ["a", "b c", "d \"e\" f", "g h"]
        );
        assert_eq!(split_args("x '' y").unwrap(), ["x", "", "y"]);
        assert_eq!(split_args("echo $HOME *").unwrap(), ["echo", "$HOME", "*"]);
        assert!(split_args("a 'b").is_err());
        assert!(split_args("   ").is_err());
    }

    #[cfg(unix)]
    #[test]
    fn runs_a_command_and_times_out() {
        let argv = split_args("cat").unwrap();
        assert_eq!(
            run_command(&argv, "hi", Duration::from_secs(5)).unwrap(),
            "hi"
        );
        let argv = split_args("sleep 5").unwrap();
        let e = run_command(&argv, "", Duration::from_millis(100)).unwrap_err();
        assert!(e.contains("timed out"), "{e}");
        let argv = split_args("false").unwrap();
        assert!(run_command(&argv, "", Duration::from_secs(5)).is_err());
        assert!(run_command(&["/no/such/prog".into()], "", Duration::from_secs(1)).is_err());
    }
}
