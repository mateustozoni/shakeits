//! Check finished Lean 4 proofs of exported obligations back.
//!
//! [`crate::lean`] writes each obligation as a theorem ending in `sorry`. This
//! module takes the file a human (or an agent) filled in and decides whether it
//! really proves *that* obligation:
//!
//! 1. the statement (the text from `theorem NAME` to `:=`) must equal the one
//!    regenerated from the obligation, whitespace aside, so a proof of a
//!    different statement is rejected ([`statement_of`]);
//! 2. a textual scan rejects `sorry`, `admit`, `axiom`, `unsafe`,
//!    `native_decide`, `implemented_by` and a few other ways around the kernel
//!    ([`forbidden_tokens`]). Comments are ignored, strings are not; the scan is
//!    a guard against mistakes, not against an adversary;
//! 3. when `lake` is on PATH, Lean checks the file and `#print axioms` must list
//!    only `propext`, `Classical.choice` and `Quot.sound`. This is the real
//!    guarantee; the scan only gives a faster and clearer message.
//!
//! The translation from SMT-LIB to Lean stays trusted.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::{Obligation, theorem_name, to_lean};

/// Axioms a finished proof may depend on.
const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Words that must not appear (outside comments) in a proof file.
const FORBIDDEN: &[&str] = &[
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "unsafe",
    "native_decide",
    "implemented_by",
    "extern",
    "ofReduceBool",
    "opaque",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "instance",
    "namespace",
    "run_cmd",
    "initialize",
];

/// Outcome of checking one obligation's proof file.
#[derive(Clone, Debug, PartialEq)]
pub enum ProofStatus {
    /// Lean accepted the proof and it uses no axiom beyond the standard three.
    Proved,
    /// The file still has `sorry` (or depends on `sorryAx`).
    Sorry,
    /// The statement in the file differs from the obligation's.
    Mismatch,
    /// The file uses a forbidden construct (the words or axioms found).
    Forbidden(Vec<String>),
    /// Lean rejected the file.
    LeanError(String),
    /// No proof file for this obligation in the directory.
    Missing,
    /// The obligation cannot be written in Lean (e.g. strings).
    NotExportable(String),
    /// The file passed the textual checks, but Lean did not run (reason).
    Unchecked(String),
}

impl ProofStatus {
    /// Short machine-readable name.
    pub fn label(&self) -> &'static str {
        match self {
            ProofStatus::Proved => "proved",
            ProofStatus::Sorry => "sorry",
            ProofStatus::Mismatch => "statement-mismatch",
            ProofStatus::Forbidden(_) => "forbidden",
            ProofStatus::LeanError(_) => "lean-error",
            ProofStatus::Missing => "missing",
            ProofStatus::NotExportable(_) => "not-exportable",
            ProofStatus::Unchecked(_) => "unchecked",
        }
    }

    /// Human-readable one-liner.
    pub fn describe(&self) -> String {
        match self {
            ProofStatus::Proved => "proved in Lean".into(),
            ProofStatus::Sorry => "still sorry".into(),
            ProofStatus::Mismatch => {
                "statement mismatch: the theorem differs from the obligation".into()
            }
            ProofStatus::Forbidden(t) => format!("forbidden: {}", t.join(", ")),
            ProofStatus::LeanError(e) => format!("Lean error: {e}"),
            ProofStatus::Missing => "no proof file".into(),
            ProofStatus::NotExportable(e) => format!("not exportable to Lean: {e}"),
            ProofStatus::Unchecked(why) => format!("not checked by Lean: {why}"),
        }
    }
}

/// Replace Lean comments (`-- ...` and nested `/- ... -/`) with spaces.
pub fn strip_comments(src: &str) -> String {
    let c: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut depth = 0usize;
    while i < c.len() {
        if depth == 0 && c[i] == '-' && c.get(i + 1) == Some(&'-') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if c[i] == '/' && c.get(i + 1) == Some(&'-') {
            depth += 1;
            out.push(' ');
            i += 2;
        } else if depth > 0 && c[i] == '-' && c.get(i + 1) == Some(&'/') {
            depth -= 1;
            out.push(' ');
            i += 2;
        } else if depth > 0 {
            out.push(if c[i] == '\n' { '\n' } else { ' ' });
            i += 1;
        } else {
            out.push(c[i]);
            i += 1;
        }
    }
    out
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?'
}

/// The forbidden words found in `src` (comments ignored), sorted and unique.
pub fn forbidden_tokens(src: &str) -> Vec<String> {
    let text = strip_comments(src);
    let mut found: Vec<String> = text
        .split(|c: char| !is_ident_char(c))
        .filter(|t| FORBIDDEN.contains(t))
        .map(str::to_string)
        .collect();
    found.sort();
    found.dedup();
    found
}

/// The theorem statement of `theorem NAME`: from the keyword up to the `:=`
/// that starts the proof, with comments removed and whitespace collapsed.
/// `None` if there is no such theorem or no `:=`.
pub fn statement_of(src: &str, name: &str) -> Option<String> {
    let text = strip_comments(src);
    let mut from = 0;
    while let Some(p) = text[from..].find("theorem") {
        let at = from + p;
        from = at + "theorem".len();
        let before_ok = text[..at]
            .chars()
            .next_back()
            .is_none_or(|c| !is_ident_char(c));
        let rest = &text[from..];
        let trimmed = rest.trim_start();
        if !before_ok || trimmed.len() == rest.len() {
            continue;
        }
        let ident_end = trimmed
            .find(|c: char| !is_ident_char(c))
            .unwrap_or(trimmed.len());
        if &trimmed[..ident_end] != name {
            continue;
        }
        let end = text[at..].find(":=")? + at;
        return Some(
            text[at..end]
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" "),
        );
    }
    None
}

/// Is `lake` runnable?
pub fn lake_available() -> bool {
    Command::new("lake")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Run Lean on `text` inside the Lake project `dir` and return the axioms
/// theorem `name` depends on. `Err` carries Lean's error output.
fn run_lean(dir: &Path, name: &str, text: &str) -> Result<Vec<String>, String> {
    let tmp = dir.join(".shakeits-check");
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let file = tmp.join(format!("{name}.lean"));
    std::fs::write(
        &file,
        format!("{text}\n\nset_option pp.fullNames true in\n#print axioms {name}\n"),
    )
    .map_err(|e| e.to_string())?;
    let out = Command::new("lake")
        .args(["env", "lean"])
        .arg(&file)
        .current_dir(dir)
        .output();
    let _ = std::fs::remove_file(&file);
    let _ = std::fs::remove_dir(&tmp);
    let out = out.map_err(|e| format!("cannot run lake: {e}"))?;
    let all = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    parse_lean_output(&all, name, out.status.success())
}

/// Read Lean's output for a file ending in `#print axioms NAME`.
fn parse_lean_output(all: &str, name: &str, success: bool) -> Result<Vec<String>, String> {
    let errors: Vec<&str> = all.lines().filter(|l| l.contains("error")).collect();
    if !success || !errors.is_empty() {
        let msg: Vec<&str> = if errors.is_empty() {
            all.lines().take(5).collect()
        } else {
            errors.into_iter().take(5).collect()
        };
        return Err(msg.join(" | "));
    }
    if all.contains(&format!("'{name}' does not depend on any axioms")) {
        return Ok(Vec::new());
    }
    let key = format!("'{name}' depends on axioms: [");
    let Some(p) = all.find(&key) else {
        return Err(format!("unexpected Lean output: {}", all.trim()));
    };
    let rest = &all[p + key.len()..];
    let end = rest.find(']').unwrap_or(rest.len());
    Ok(rest[..end]
        .split(',')
        .map(|s| s.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|s| !s.is_empty())
        .collect())
}

/// Check one proof file against the statement it must prove.
///
/// `expected` is the freshly generated theorem text (see [`to_lean`]), `proof`
/// the file's content. With `lean_dir` set, Lean runs in that Lake project.
pub fn check_proof_text(
    name: &str,
    expected: &str,
    proof: &str,
    lean_dir: Option<&Path>,
) -> ProofStatus {
    let want = statement_of(expected, name);
    if want.is_none() || statement_of(proof, name) != want {
        return ProofStatus::Mismatch;
    }
    let bad = forbidden_tokens(proof);
    if bad.iter().any(|t| t == "sorry" || t == "sorryAx")
        && bad.len()
            == bad
                .iter()
                .filter(|t| *t == "sorry" || *t == "sorryAx")
                .count()
    {
        return ProofStatus::Sorry;
    }
    if !bad.is_empty() {
        return ProofStatus::Forbidden(bad);
    }
    let Some(dir) = lean_dir else {
        return ProofStatus::Unchecked("`lake` not found on PATH".into());
    };
    match run_lean(dir, name, proof) {
        Err(e) => ProofStatus::LeanError(e),
        Ok(axioms) => {
            if axioms.iter().any(|a| a == "sorryAx") {
                return ProofStatus::Sorry;
            }
            let bad: Vec<String> = axioms
                .into_iter()
                .filter(|a| !ALLOWED_AXIOMS.contains(&a.as_str()))
                .collect();
            if bad.is_empty() {
                ProofStatus::Proved
            } else {
                ProofStatus::Forbidden(bad)
            }
        }
    }
}

/// Checks proofs in one directory, remembering which files are already
/// claimed by an obligation so equal function names across files stay apart.
pub struct ProofChecker {
    dir: PathBuf,
    lake: bool,
    claimed: HashSet<String>,
}

impl ProofChecker {
    /// `dir` is the Lake project written by `--emit-lean`.
    pub fn new(dir: &Path) -> Self {
        Self {
            dir: dir.to_path_buf(),
            lake: lake_available(),
            claimed: HashSet::new(),
        }
    }

    /// Is Lean going to run?
    pub fn lean_available(&self) -> bool {
        self.lake
    }

    /// Check the proof of obligation number `n` (0-based) of `function`.
    ///
    /// The file is `Obligations/<function>_<n+1>.lean`, or the `_2`, `_3`, ...
    /// variant `--emit-lean` uses when two functions share a name: the first
    /// unclaimed candidate whose statement matches wins.
    pub fn check(&mut self, function: &str, n: usize, ob: &Obligation) -> ProofStatus {
        let base = theorem_name(function, n + 1);
        let mut candidates = vec![base.clone()];
        candidates.extend((2..10).map(|k| format!("{base}_{k}")));
        let mut first: Option<ProofStatus> = None;
        for name in candidates {
            if self.claimed.contains(&name) {
                continue;
            }
            let path = self.dir.join("Obligations").join(format!("{name}.lean"));
            let Ok(proof) = std::fs::read_to_string(&path) else {
                continue;
            };
            let expected = match to_lean(ob, &name, "") {
                Ok(t) => t,
                Err(e) => return ProofStatus::NotExportable(e),
            };
            let status =
                check_proof_text(&name, &expected, &proof, self.lake.then_some(&*self.dir));
            if status == ProofStatus::Mismatch {
                first.get_or_insert(status);
                continue;
            }
            self.claimed.insert(name);
            return status;
        }
        if let Some(s) = first {
            return s;
        }
        match to_lean(ob, &base, "") {
            Err(e) => ProofStatus::NotExportable(e),
            Ok(_) => ProofStatus::Missing,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const THM: &str = "import Mathlib\n\n/-- doc -/\ntheorem f_1\n    (x : ℝ)\n    (h1 : (x > 0))\n    : (x ≥ 0) := by\n  sorry\n";

    #[test]
    fn statement_ignores_proof_whitespace_and_comments() {
        let proved = "import Mathlib\n-- note\ntheorem  f_1 (x : ℝ) (h1 : (x > 0)) /- c -/ : (x ≥ 0) := by\n  linarith\n";
        assert_eq!(statement_of(THM, "f_1"), statement_of(proved, "f_1"));
        assert!(statement_of(THM, "f_1").unwrap().ends_with("(x ≥ 0)"));
        assert_eq!(statement_of(THM, "f_2"), None);
    }

    #[test]
    fn changed_statement_is_a_mismatch() {
        let weaker = THM.replace("(x ≥ 0)", "True").replace("sorry", "trivial");
        assert_eq!(
            check_proof_text("f_1", THM, &weaker, None),
            ProofStatus::Mismatch
        );
        let dropped = THM
            .replace("(h1 : (x > 0))", "")
            .replace("sorry", "trivial");
        assert_eq!(
            check_proof_text("f_1", THM, &dropped, None),
            ProofStatus::Mismatch
        );
        // The statement hidden in a comment does not count.
        let hidden = "/- theorem f_1 (x : ℝ) (h1 : (x > 0)) : (x ≥ 0) := by -/\ntheorem f_1 : True := by trivial\n";
        assert_eq!(
            check_proof_text("f_1", THM, hidden, None),
            ProofStatus::Mismatch
        );
    }

    #[test]
    fn sorry_and_forbidden_words() {
        assert_eq!(check_proof_text("f_1", THM, THM, None), ProofStatus::Sorry);
        let axiom = THM
            .replace("sorry", "exact ax")
            .replace("theorem", "axiom ax : False\ntheorem");
        assert_eq!(
            check_proof_text("f_1", THM, &axiom, None),
            ProofStatus::Forbidden(vec!["axiom".into()])
        );
        let nd = THM.replace("sorry", "native_decide");
        assert_eq!(
            check_proof_text("f_1", THM, &nd, None),
            ProofStatus::Forbidden(vec!["native_decide".into()])
        );
        assert_eq!(
            forbidden_tokens("@[implemented_by foo] unsafe def x := admit"),
            vec!["admit", "implemented_by", "unsafe"]
        );
        // Words inside comments and longer identifiers are fine.
        assert!(
            forbidden_tokens("-- sorry\n/- axiom /- unsafe -/ -/\nexact my_sorry_lemma").is_empty()
        );
    }

    #[test]
    fn clean_proof_without_lean_is_unchecked() {
        let proved = THM.replace("sorry", "linarith");
        assert!(matches!(
            check_proof_text("f_1", THM, &proved, None),
            ProofStatus::Unchecked(_)
        ));
    }

    #[test]
    fn lean_output_parsing() {
        assert_eq!(
            parse_lean_output(
                "'f_1' depends on axioms: [propext, Classical.choice,\n Quot.sound]\n",
                "f_1",
                true
            ),
            Ok(vec![
                "propext".into(),
                "Classical.choice".into(),
                "Quot.sound".into()
            ])
        );
        assert_eq!(
            parse_lean_output("'f_1' does not depend on any axioms\n", "f_1", true),
            Ok(vec![])
        );
        assert_eq!(
            parse_lean_output("a.lean:3:2: error: linarith failed\n", "f_1", false),
            Err("a.lean:3:2: error: linarith failed".into())
        );
        let s = parse_lean_output("'f_1' depends on axioms: [propext, sorryAx]\n", "f_1", true)
            .unwrap();
        assert!(s.contains(&"sorryAx".to_string()));
    }

    #[test]
    fn checker_finds_files_and_reports_missing() {
        let ob = Obligation {
            function: "f".into(),
            what: "post".into(),
            line: 1,
            script: "(declare-const x Real)\n(assert (> x 0.0))\n(assert (not (>= x 0.0)))\n(check-sat)\n".into(),
            watch: Vec::new(),
        };
        let dir = std::env::temp_dir().join(format!("shakeits-lc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut c = ProofChecker::new(&dir);
        assert_eq!(c.check("f", 0, &ob), ProofStatus::Missing);
        let text = to_lean(&ob, "f_1", "").unwrap();
        std::fs::create_dir_all(dir.join("Obligations")).unwrap();
        std::fs::write(dir.join("Obligations/f_1.lean"), &text).unwrap();
        let mut c = ProofChecker::new(&dir);
        assert_eq!(c.check("f", 0, &ob), ProofStatus::Sorry);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
