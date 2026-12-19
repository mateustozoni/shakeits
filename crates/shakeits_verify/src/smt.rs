//! Running an SMT solver (Z3) on an obligation.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::Obligation;

#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Proved,
    /// A counterexample: (display name, value).
    Refuted(Vec<(String, String)>),
    /// The solver gave up (timeout, `unknown`) or could not run.
    Unknown(String),
}

/// Check one obligation with the Z3 binary at `z3`, `timeout_s` seconds max.
pub fn check(ob: &Obligation, z3: &Path, timeout_s: u32) -> Verdict {
    let child = Command::new(z3)
        .arg("-in")
        .arg("-smt2")
        .arg(format!("-T:{timeout_s}"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match child {
        Ok(c) => c,
        Err(e) => return Verdict::Unknown(format!("could not run {}: {e}", z3.display())),
    };
    if let Some(mut stdin) = child.stdin.take()
        && let Err(e) = stdin.write_all(ob.script.as_bytes())
    {
        return Verdict::Unknown(format!("writing to solver: {e}"));
    }
    let out = match child.wait_with_output() {
        Ok(o) => o,
        Err(e) => return Verdict::Unknown(format!("solver failed: {e}")),
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut lines = stdout.lines();
    match lines.next().map(str::trim) {
        Some("unsat") => Verdict::Proved,
        Some("sat") => {
            let rest: String = lines.collect::<Vec<_>>().join(" ");
            Verdict::Refuted(
                ob.watch
                    .iter()
                    .filter_map(|(display, term)| {
                        value_of(&rest, term).map(|v| (display.clone(), pretty(&v)))
                    })
                    .collect(),
            )
        }
        Some(other) => Verdict::Unknown(format!("solver said `{other}`")),
        None => Verdict::Unknown(format!(
            "no solver output; stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        )),
    }
}

/// Extract the value for `term` from a `(get-value ...)` response.
fn value_of(response: &str, term: &str) -> Option<String> {
    let needle = format!("({term} ");
    let start = response.find(&needle)? + needle.len();
    let mut depth = 0i32;
    for (i, ch) in response[start..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' if depth == 0 => return Some(response[start..start + i].trim().to_string()),
            ')' => depth -= 1,
            _ => {}
        }
    }
    None
}

/// Make solver numerals read like JavaScript: `(- 1.0)` → `-1`, `(/ 1.0 2.0)` → `0.5`.
fn pretty(v: &str) -> String {
    let v = v.trim();
    if let Some(inner) = v.strip_prefix("(- ").and_then(|s| s.strip_suffix(')')) {
        return format!("-{}", pretty(inner));
    }
    if let Some(inner) = v.strip_prefix("(/ ").and_then(|s| s.strip_suffix(')'))
        && let Some((a, b)) = inner.split_once(' ')
        && let (Ok(a), Ok(b)) = (a.parse::<f64>(), b.parse::<f64>())
    {
        return format!("{}", a / b);
    }
    match v.parse::<f64>() {
        Ok(n) => format!("{n}"),
        Err(_) => v.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_get_value() {
        let r = "((p_i (- 1.0)) (p_xs__len 0) (p_y (/ 1.0 2.0)))";
        assert_eq!(pretty(&value_of(r, "p_i").unwrap()), "-1");
        assert_eq!(pretty(&value_of(r, "p_xs__len").unwrap()), "0");
        assert_eq!(pretty(&value_of(r, "p_y").unwrap()), "0.5");
    }
}
