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

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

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
    /// The automatic proof was checked and the placeholder was replaced.
    Generated,
    /// Automatic proving does not run or replace hand-written proofs.
    Preserved,
    /// The exported file was marked as refuted by Z3.
    Refuted,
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
    /// The obligation cannot be written in Lean (e.g. floating point).
    NotExportable(String),
    /// The file passed the textual checks, but Lean did not run (reason).
    Unchecked(String),
}

impl ProofStatus {
    /// Short machine-readable name.
    pub fn label(&self) -> &'static str {
        match self {
            ProofStatus::Proved | ProofStatus::Generated => "proved",
            ProofStatus::Preserved => "preserved",
            ProofStatus::Refuted => "refuted",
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
            ProofStatus::Generated => "proved in Lean (saved automatic proof)".into(),
            ProofStatus::Preserved => {
                "existing proof preserved; use `lean check` to check it".into()
            }
            ProofStatus::Refuted => "refuted by Z3; fix the counterexample and re-export".into(),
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

/// Shared counts and exit rules for the CLI and MCP Lean commands.
#[derive(Default)]
pub struct ProofSummary {
    pub proved: usize,
    pub generated: usize,
    pub preserved: usize,
    pub sorry: usize,
    pub missing: usize,
    pub rejected: usize,
    pub unchecked: usize,
}

impl ProofSummary {
    pub fn record(&mut self, status: &ProofStatus) {
        match status {
            ProofStatus::Proved => self.proved += 1,
            ProofStatus::Generated => {
                self.generated += 1;
                self.proved += 1;
            }
            ProofStatus::Preserved => self.preserved += 1,
            ProofStatus::Sorry => self.sorry += 1,
            ProofStatus::Missing | ProofStatus::NotExportable(_) => self.missing += 1,
            ProofStatus::Unchecked(_) => self.unchecked += 1,
            _ => self.rejected += 1,
        }
    }

    /// Most obligations have no file: the default export omits Z3 successes.
    /// An automatic run must actually prove something and leave no failed attempt.
    pub fn ok(&self, automatic: bool) -> bool {
        self.rejected == 0
            && (!automatic || (self.proved > 0 && self.unchecked == 0 && self.sorry == 0))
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
    lake_available_in(Path::new("."))
}

fn lake_available_in(dir: &Path) -> bool {
    Command::new("lake")
        .current_dir(dir)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Private scratch file in the project, never a shared per-theorem path.
/// Also used for staging a verified proof before replacing its placeholder.
struct Scratch(PathBuf);

impl Scratch {
    fn create(dir: &Path, text: &str) -> io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!("ShakeITSCheck{}_{id}.lean", std::process::id()));
        let mut file = fs::File::create_new(&path)?;
        let scratch = Self(path);
        file.write_all(text.as_bytes())?;
        file.flush()?;
        Ok(scratch)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Also have Lean check the actual declaration against the regenerated type.
/// The fast textual scan alone could match theorem text in a string literal.
fn expected_type(expected: &str, name: &str) -> Option<String> {
    let (_, declaration) = expected.rsplit_once(&format!("\ntheorem {name}"))?;
    let (binders, goal) = declaration
        .strip_suffix(" := by\n  sorry\n")?
        .rsplit_once("\n    : ")?;
    Some(if binders.is_empty() {
        goal.to_string()
    } else {
        format!(
            "∀ {}, {goal}",
            binders.split_whitespace().collect::<Vec<_>>().join(" ")
        )
    })
}

/// Run Lean on `text` inside the Lake project `dir` and return the axioms
/// theorem `name` depends on. `Err` carries Lean's error output.
fn run_lean(dir: &Path, name: &str, expected: &str, text: &str) -> Result<Vec<String>, String> {
    let ty = expected_type(expected, name).ok_or("cannot recover the exported theorem type")?;
    let file = Scratch::create(
        dir,
        &format!("{text}\n\nexample : {ty} := @{name}\n\nset_option pp.fullNames true in\n#print axioms {name}\n"),
    )
    .map_err(|e| e.to_string())?;
    let out = Command::new("lake")
        .args(["env", "lean"])
        // lake runs *in* dir, which may itself be a relative path.
        .arg(file.0.file_name().expect("scratch file has a name"))
        .current_dir(dir)
        .output()
        .map_err(|e| format!("cannot run lake: {e}"))?;
    let all = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    parse_lean_output(&all, name, out.status.success())
}

/// Read Lean's output for a file ending in `#print axioms NAME`.
fn parse_lean_output(all: &str, name: &str, success: bool) -> Result<Vec<String>, String> {
    let errors: Vec<&str> = all.lines().filter(|l| l.contains("error:")).collect();
    if !success || !errors.is_empty() {
        let msg: Vec<&str> = if errors.is_empty() {
            all.lines().take(5).collect()
        } else {
            errors.into_iter().take(5).collect()
        };
        return Err(if msg.is_empty() {
            "lake exited unsuccessfully".into()
        } else {
            msg.join(" | ")
        });
    }
    // Require one complete, unambiguous report. In particular a truncated
    // list must not look like the empty list or a permitted prefix.
    let key = format!("'{name}' ");
    let mut reports = all
        .match_indices(&key)
        .filter(|(i, _)| *i == 0 || all[..*i].ends_with('\n'));
    let malformed = || format!("unexpected Lean output: {}", all.trim());
    let Some((start, _)) = reports.next() else {
        return Err(malformed());
    };
    if reports.next().is_some() {
        return Err(malformed());
    }
    let report = &all[start + key.len()..];
    if report.lines().next() == Some("does not depend on any axioms") {
        return Ok(Vec::new());
    }
    let Some((list, tail)) = report
        .strip_prefix("depends on axioms: [")
        .and_then(|s| s.split_once(']'))
    else {
        return Err(malformed());
    };
    if !tail.lines().next().unwrap_or_default().trim().is_empty()
        || list.split(',').any(|s| s.trim().is_empty())
    {
        return Err(malformed());
    }
    Ok(list.split(',').map(|s| s.trim().to_string()).collect())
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
    match run_lean(dir, name, expected, proof) {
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

/// One Lean invocation per obligation. Each branch must close *all* goals
/// or backtrack, including tactics like simp that can make partial progress.
const TACTICS: &str = "  first
  | assumption
  | rfl
  | (simp_all <;> done)
  | omega
  | (norm_num at * <;> first | positivity | linarith | nlinarith)
  | linarith
  | positivity
  | (ring <;> done)
  | nlinarith
  | (constructor <;> linarith)
  | (split_ifs at * <;> linarith)
  | (split_ifs at * <;> constructor <;> linarith)
";

struct ProofFile {
    name: String,
    path: PathBuf,
    expected: String,
    text: String,
}

impl ProofFile {
    /// Only the exporter's template and its optional Z3 note are eligible.
    /// Never evaluate additional commands, imports or hand-written tactics.
    fn automatic(&self, check: impl FnOnce(&str) -> ProofStatus) -> ProofStatus {
        let status = check_proof_text(&self.name, &self.expected, &self.text, None);
        let unchanged = match status {
            ProofStatus::Sorry => ProofStatus::Sorry,
            ProofStatus::Unchecked(_) => ProofStatus::Preserved,
            other => return other,
        };
        let text = self.text.replace("\r\n", "\n");
        let (doc, template) = self
            .expected
            .split_once("\n-/\n")
            .expect("exported theorem");
        let Some((note, body)) = text.strip_prefix(doc).and_then(|s| s.split_once("\n-/\n")) else {
            return unchanged;
        };
        if note.starts_with("\n\nREFUTED:") {
            return ProofStatus::Refuted;
        }
        if !note.is_empty()
            && note != "\n\nZ3 proved this obligation; exported for completeness."
            && !(note.starts_with("\n\nZ3 could not decide this obligation: ")
                && note.ends_with('.')
                && !note.contains("/-")
                && !note.contains("-/"))
        {
            return unchanged;
        }
        let statement = template
            .strip_suffix("  sorry\n")
            .expect("exported placeholder");
        let generated = format!("{statement}{TACTICS}");
        if body == generated {
            return check(&self.text);
        }
        if body != template {
            return unchanged;
        }
        let mut candidate = format!("{doc}{note}\n-/\n{generated}");
        if self.text.contains("\r\n") {
            candidate = candidate.replace('\n', "\r\n");
        }
        let status = check(&candidate);
        if status != ProofStatus::Proved {
            return status;
        }
        match self.save(&candidate) {
            Ok(()) => ProofStatus::Generated,
            Err(e) => ProofStatus::LeanError(format!("cannot save {}: {e}", self.path.display())),
        }
    }

    fn save(&self, candidate: &str) -> io::Result<()> {
        let parent = self.path.parent().expect("Obligations directory");
        if !fs::symlink_metadata(parent)?.is_dir() {
            return Err(io::Error::other("expected a regular Obligations directory"));
        }
        let staged = Scratch::create(parent, candidate)?;
        // Recheck after Lean returns. Editors can save a real proof while
        // Mathlib loads. Never truncate a proof in place or write through a link.
        if !fs::symlink_metadata(&self.path)?.is_file()
            || fs::read_to_string(&self.path)? != self.text
        {
            return Err(io::Error::other("proof file changed during checking"));
        }
        fs::rename(&staged.0, &self.path)
    }
}

/// Checks proofs in one directory, remembering which files are already
/// claimed by an obligation so equal function names across files stay apart.
pub struct ProofChecker {
    dir: PathBuf,
    lake: bool,
    claimed: HashSet<String>,
    files: io::Result<HashMap<String, Vec<String>>>,
}

// Index exact spellings once. Probing a guessed path can read a different
// theorem on Windows, and probing a fixed range misses sparse suffixes.
fn proof_files(dir: &Path) -> io::Result<HashMap<String, Vec<String>>> {
    let mut files: HashMap<String, Vec<String>> = HashMap::new();
    for name in crate::lean::export_stems(&dir.join("Obligations"), "lean")? {
        files.entry(name.clone()).or_default().push(name.clone());
        if let Some((base, suffix)) = name.rsplit_once('_')
            && let Ok(k) = suffix.parse::<usize>()
            && k >= 2
            && suffix == k.to_string()
        {
            files.entry(base.to_owned()).or_default().push(name);
        }
    }
    // Within a base name, suffix length then text gives numeric order.
    for names in files.values_mut() {
        names.sort_unstable_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    }
    Ok(files)
}

impl ProofChecker {
    /// Index the filenames in the Lake project written by `--emit-lean`.
    /// The contents are read again for each check.
    pub fn new(dir: &Path) -> Self {
        Self {
            dir: dir.to_path_buf(),
            lake: if dir.is_dir() {
                lake_available_in(dir)
            } else {
                lake_available()
            },
            claimed: HashSet::new(),
            files: proof_files(dir),
        }
    }

    /// Is `lake --version` available for this project?
    pub fn lean_available(&self) -> bool {
        self.lake
    }

    /// Check the proof of obligation number `n` (0-based) of `function`.
    ///
    /// The file is `Obligations/<function>_<n+1>.lean`, or the `_2`, `_3`, ...
    /// variant `--emit-lean` uses when two functions share a name: the first
    /// unclaimed candidate whose statement matches wins.
    pub fn check(&mut self, function: &str, n: usize, ob: &Obligation) -> ProofStatus {
        let file = match self.find(function, n, ob) {
            Ok(file) => file,
            Err(status) => return status,
        };
        check_proof_text(
            &file.name,
            &file.expected,
            &file.text,
            self.lake.then_some(&self.dir),
        )
    }

    /// Try fixed arithmetic tactics on an untouched export. Only a successful
    /// full check-back can replace a placeholder. Use trusted Lake projects.
    pub fn prove(&mut self, function: &str, n: usize, ob: &Obligation) -> ProofStatus {
        let file = match self.find(function, n, ob) {
            Ok(file) => file,
            Err(status) => return status,
        };
        file.automatic(|candidate| {
            check_proof_text(
                &file.name,
                &file.expected,
                candidate,
                self.lake.then_some(&self.dir),
            )
        })
    }

    fn find(
        &mut self,
        function: &str,
        n: usize,
        ob: &Obligation,
    ) -> Result<ProofFile, ProofStatus> {
        let base = theorem_name(function, n + 1);
        let files = self
            .files
            .as_ref()
            .map_err(|e| ProofStatus::LeanError(e.to_string()))?;
        let mut first: Option<ProofStatus> = None;
        for name in files.get(&base).into_iter().flatten() {
            if self.claimed.contains(name) {
                continue;
            }
            let path = self.dir.join("Obligations").join(format!("{name}.lean"));
            let text = match fs::read_to_string(&path) {
                Ok(t) => t,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(ProofStatus::LeanError(format!("{}: {e}", path.display()))),
            };
            let expected = to_lean(ob, name, "").map_err(ProofStatus::NotExportable)?;
            if statement_of(&text, name) != statement_of(&expected, name) {
                first.get_or_insert(ProofStatus::Mismatch);
                continue;
            }
            self.claimed.insert(name.clone());
            return Ok(ProofFile {
                name: name.clone(),
                path,
                expected,
                text,
            });
        }
        if let Some(s) = first {
            return Err(s);
        }
        match to_lean(ob, &base, "") {
            Err(e) => Err(ProofStatus::NotExportable(e)),
            Ok(_) => Err(ProofStatus::Missing),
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
        assert_eq!(
            expected_type(THM, "f_1").as_deref(),
            Some("∀ (x : ℝ) (h1 : (x > 0)), (x ≥ 0)")
        );
        assert_eq!(
            expected_type("\ntheorem g\n    : True := by\n  sorry\n", "g").as_deref(),
            Some("True")
        );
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
        for malformed in [
            "'f_1' depends on axioms: [propext,",
            "'f_1' depends on axioms: []",
            "'f_1' depends on axioms: [propext,]",
            "'f_1' does not depend on any axioms!\n",
            "'g_1' does not depend on any axioms\n",
            "'f_1' does not depend on any axioms\n'f_1' depends on axioms: [sorryAx]",
            "a.lean:2: error: failed\n'f_1' does not depend on any axioms",
        ] {
            assert!(
                parse_lean_output(malformed, "f_1", true).is_err(),
                "{malformed}"
            );
        }
        assert!(parse_lean_output("'f_1' does not depend on any axioms", "f_1", false).is_err());
    }

    fn fixture(note: &str) -> ProofFile {
        let ob = Obligation {
            function: "f".into(),
            what: "post".into(),
            line: 1,
            script: "(declare-const x Real)(assert (> x 0.0))(assert (not (>= x 0.0)))".into(),
            watch: Vec::new(),
        };
        ProofFile {
            name: "f_1".into(),
            path: PathBuf::new(),
            expected: to_lean(&ob, "f_1", "").unwrap(),
            text: to_lean(&ob, "f_1", note).unwrap(),
        }
    }

    #[test]
    fn automatic_only_runs_untouched_exports() {
        let never = |_: &str| -> ProofStatus { panic!("edited or refuted file reached Lean") };
        assert_eq!(
            fixture("REFUTED: example").automatic(never),
            ProofStatus::Refuted
        );
        let mut f = fixture("");
        for (text, expected) in [
            (f.text.replace("sorry", "linarith"), ProofStatus::Preserved),
            (f.text.replace("sorry", "skip\n  sorry"), ProofStatus::Sorry),
            (
                f.text.replace("sorry", "sorry -- work in progress"),
                ProofStatus::Sorry,
            ),
            (format!("import Custom\n{}", f.text), ProofStatus::Sorry),
            (f.text.replace("≥", ">"), ProofStatus::Mismatch),
            (
                f.text.replace("sorry", "native_decide"),
                ProofStatus::Forbidden(vec!["native_decide".into()]),
            ),
        ] {
            f.text = text;
            assert_eq!(f.automatic(never), expected);
        }
    }

    #[test]
    fn automatic_saves_only_checked_proofs_and_preserves_concurrent_edits() {
        let mut f = fixture("Z3 could not decide this obligation: timeout.");
        let dir = std::env::temp_dir().join(format!("shakeits-auto-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        f.path = dir.join("f_1.lean");
        f.text = f.text.replace('\n', "\r\n");
        fs::write(&f.path, &f.text).unwrap();
        for failure in [
            ProofStatus::Unchecked("missing".into()),
            ProofStatus::LeanError("unsolved goals".into()),
            ProofStatus::Forbidden(vec!["bad".into()]),
            ProofStatus::Sorry,
        ] {
            assert_eq!(f.automatic(|_| failure.clone()), failure);
            assert_eq!(fs::read_to_string(&f.path).unwrap(), f.text);
        }
        let changed = f.automatic(|_| {
            fs::write(&f.path, "user edit").unwrap();
            ProofStatus::Proved
        });
        assert!(matches!(changed, ProofStatus::LeanError(_)));
        assert_eq!(fs::read_to_string(&f.path).unwrap(), "user edit");
        fs::write(&f.path, &f.text).unwrap();
        // This test exercises persistence with a controlled checker. The
        // Mathlib integration test is responsible for the tactics themselves.
        let status = f.automatic(|candidate| {
            assert_eq!(
                statement_of(candidate, "f_1"),
                statement_of(&f.expected, "f_1")
            );
            assert!(forbidden_tokens(candidate).is_empty());
            assert!(candidate.contains("omega\r\n") && candidate.contains("linarith"));
            ProofStatus::Proved
        });
        assert_eq!(status, ProofStatus::Generated);
        f.text = fs::read_to_string(&f.path).unwrap();
        assert!(!f.text.contains("sorry"));
        assert_eq!(f.automatic(|_| ProofStatus::Proved), ProofStatus::Proved);
        fs::remove_file(f.path).unwrap();
        fs::remove_dir(dir).unwrap();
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
        let suffix = to_lean(&ob, "f_1_12", "").unwrap();
        std::fs::write(dir.join("Obligations/f_1_12.lean"), suffix).unwrap();
        let mut c = ProofChecker::new(&dir);
        assert_eq!(c.find("f", 0, &ob).unwrap().name, "f_1");
        assert_eq!(c.find("f", 0, &ob).unwrap().name, "f_1_12");
        assert_eq!(c.check("f", 0, &ob), ProofStatus::Missing);
        assert_eq!(c.check("F", 0, &ob), ProofStatus::Missing);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
