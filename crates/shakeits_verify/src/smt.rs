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
    if let Some(f) = float_value(v) {
        return f;
    }
    // Big integers (a huge length) must not round-trip through f64.
    if v.trim_start_matches('-')
        .bytes()
        .all(|b| b.is_ascii_digit())
        && !v.is_empty()
    {
        return v.to_string();
    }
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

/// A `Float64` model value (`(fp #b0 #b01111111111 #x0000000000000)`,
/// `(_ NaN 11 53)`, `(_ +oo 11 53)`, `(_ -zero 11 53)`) as JavaScript prints it.
fn float_value(v: &str) -> Option<String> {
    let inner = v.strip_prefix('(')?.strip_suffix(')')?;
    let parts: Vec<&str> = inner.split_whitespace().collect();
    match parts.as_slice() {
        ["_", "NaN", ..] => Some("NaN".into()),
        ["_", "+oo", ..] => Some("Infinity".into()),
        ["_", "-oo", ..] => Some("-Infinity".into()),
        ["_", "+zero", ..] => Some("0".into()),
        ["_", "-zero", ..] => Some("-0".into()),
        ["fp", sign, exp, sig] => {
            let bits = |s: &str| -> Option<(u64, usize)> {
                if let Some(b) = s.strip_prefix("#b") {
                    Some((u64::from_str_radix(b, 2).ok()?, b.len()))
                } else {
                    let h = s.strip_prefix("#x")?;
                    Some((u64::from_str_radix(h, 16).ok()?, h.len() * 4))
                }
            };
            let (sign, _) = bits(sign)?;
            let (exp, exp_len) = bits(exp)?;
            let (sig, sig_len) = bits(sig)?;
            if (exp_len, sig_len) != (11, 52) {
                return None;
            }
            let f = f64::from_bits((sign << 63) | (exp << 52) | sig);
            Some(js_number(f))
        }
        _ => None,
    }
}

/// `Number.prototype.toString`-like: plain digits for 1e-6 <= |x| < 1e21.
fn js_number(f: f64) -> String {
    if f == 0.0 {
        return if f.is_sign_negative() { "-0" } else { "0" }.into();
    }
    let a = f.abs();
    if (1e-6..1e21).contains(&a) {
        format!("{f}")
    } else {
        let t = format!("{f:e}");
        match t.split_once('e') {
            Some((m, e)) if !e.starts_with('-') => format!("{m}e+{e}"),
            _ => t,
        }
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

    #[test]
    fn prints_floats_like_javascript() {
        let r = "((p_a (fp #b0 #b01111111111 #x0000000000000)) (p_b (fp #b1 #b10000000000 #x8000000000000)) (p_c (_ NaN 11 53)) (p_d (_ -oo 11 53)) (p_e (_ -zero 11 53)) (p_f (fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000001)) (p_g (fp #b0 #b10001000101 #x0000000000000)))";
        let get = |t| pretty(&value_of(r, t).unwrap());
        assert_eq!(get("p_a"), "1");
        assert_eq!(get("p_b"), "-3");
        assert_eq!(get("p_c"), "NaN");
        assert_eq!(get("p_d"), "-Infinity");
        assert_eq!(get("p_e"), "-0");
        assert_eq!(get("p_f"), "1.0000000000000002");
        assert_eq!(get("p_g"), "1.1805916207174113e+21");
    }
}
