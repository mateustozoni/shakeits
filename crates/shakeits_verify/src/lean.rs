//! Export obligations as Lean 4 theorems.
//!
//! An [`Obligation`] is an SMT-LIB script. When Z3 cannot close it, the same
//! statement can be proved in Lean 4 (with Mathlib, for `ℝ`). This module reads
//! the small SMT-LIB fragment that [`crate::plan`] emits and prints it as a
//! theorem whose body is `sorry`: hypotheses are the `assert`ed facts, the goal
//! is the negated final assert.
//!
//! The translation is part of the trusted base. [`crate::ProofChecker`] checks
//! finished proofs against the regenerated statement.

use std::collections::{HashMap, HashSet};
use std::io;
use std::path::Path;

use crate::Obligation;

mod strings;

/// A parsed s-expression.
#[derive(Clone, Debug, PartialEq)]
pub enum Sexp {
    Atom(String),
    /// String literals are kept as code units. A lone surrogate is not a Rust char.
    Utf16(Vec<u16>),
    List(Vec<Sexp>),
}

/// Parse every top-level s-expression in `src`. `;` starts a line comment.
pub fn parse_sexps(src: &str) -> Result<Vec<Sexp>, String> {
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    let mut chars = src.chars().peekable();
    while let Some(c) = chars.next() {
        let expr = match c {
            ';' => {
                chars.by_ref().find(|&ch| ch == '\n');
                continue;
            }
            '(' => {
                stack.push(Vec::new());
                continue;
            }
            ')' if stack.len() == 1 => return Err("unbalanced `)`".into()),
            ')' => Sexp::List(stack.pop().expect("nested frame")),
            c if c.is_whitespace() => continue,
            '"' => Sexp::Utf16(strings::read_literal(&mut chars)?),
            '|' => {
                // Quoted symbol: keep the bars off, the name is what matters.
                let mut s = String::new();
                loop {
                    match chars.next() {
                        Some('|') => break,
                        Some(c) => s.push(c),
                        None => return Err("unterminated |symbol|".into()),
                    }
                }
                Sexp::Atom(s)
            }
            _ => {
                let mut s = c.to_string();
                while let Some(&c) = chars.peek() {
                    if c.is_whitespace() || matches!(c, '(' | ')' | ';' | '"' | '|') {
                        break;
                    }
                    s.push(c);
                    chars.next();
                }
                Sexp::Atom(s)
            }
        };
        stack.last_mut().expect("top-level frame").push(expr);
    }
    if stack.len() != 1 {
        return Err("unbalanced `(`".into());
    }
    Ok(stack.pop().expect("one frame"))
}

const KEYWORDS: &[&str] = &[
    "fun",
    "at",
    "by",
    "do",
    "end",
    "from",
    "have",
    "if",
    "in",
    "let",
    "match",
    "open",
    "show",
    "then",
    "else",
    "theorem",
    "variable",
    "with",
    "where",
    "import",
    "namespace",
    "section",
    "instance",
    "def",
    "example",
    "forall",
    "exists",
    "sorry",
    "true",
    "false",
    "Type",
    "Prop",
    "Sort",
    "using",
    "this",
    "mut",
    "return",
    "for",
    "universe",
    "class",
    "structure",
    "set_option",
];

/// Make `s` a valid Lean identifier (ASCII letters, digits, `_`).
pub fn ident(s: &str) -> String {
    let mut out: String = s
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert_str(0, "x_");
    }
    if KEYWORDS.contains(&out.as_str()) {
        out.push('_');
    }
    out
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Sort {
    Real,
    Int,
    Bool,
    Array,
    StringArray,
    IntArray,
    String,
}

fn sort_of(s: &Sexp) -> Result<Sort, String> {
    match s {
        Sexp::Atom(a) if a == "Real" => Ok(Sort::Real),
        Sexp::Atom(a) if a == "Int" => Ok(Sort::Int),
        Sexp::Atom(a) if a == "Bool" => Ok(Sort::Bool),
        Sexp::List(l) => match l.as_slice() {
            [Sexp::Atom(a), Sexp::Atom(i), Sexp::Atom(r)] if a == "Array" && i == "Int" => {
                match r.as_str() {
                    "Real" => Ok(Sort::Array),
                    "String" => Ok(Sort::StringArray),
                    "Int" => Ok(Sort::IntArray),
                    _ => Err(format!("unsupported sort {s:?}")),
                }
            }
            _ => Err(format!("unsupported sort {s:?}")),
        },
        Sexp::Atom(a) if a == "String" => Ok(Sort::String),
        other => Err(format!("unsupported sort {other:?}")),
    }
}

fn lean_sort(s: Sort) -> &'static str {
    match s {
        Sort::Real => "ℝ",
        Sort::Int => "ℤ",
        Sort::Bool => "Prop",
        Sort::Array => "ℤ → ℝ",
        Sort::StringArray => "ℤ → List ℕ",
        Sort::IntArray => "ℤ → ℤ",
        Sort::String => "List ℕ",
    }
}

/// Does `e` denote a proposition (as opposed to a number)?
fn is_prop(e: &Sexp, bools: &HashSet<String>) -> bool {
    match e {
        Sexp::Utf16(_) => false,
        Sexp::Atom(a) => a == "true" || a == "false" || bools.contains(a),
        Sexp::List(l) => match l.first() {
            Some(Sexp::Atom(h)) => match h.as_str() {
                "and" | "or" | "not" | "=>" | "<" | "<=" | ">" | ">=" | "=" | "forall"
                | "exists" | "is_int" | "xor" | "distinct" | "str.in_re" | "str.prefixof"
                | "str.suffixof" | "str.contains" => true,
                "ite" => l.get(2).is_some_and(|t| is_prop(t, bools)),
                _ => false,
            },
            _ => false,
        },
    }
}

fn digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// A closed integer expression can default to ℕ in Lean. That changes
/// subtraction (e.g. 1 - 2 = 0) even when all its literals are positive.
fn untyped_integer(e: &Sexp) -> bool {
    match e {
        Sexp::Utf16(_) => false,
        Sexp::Atom(a) => digits(a),
        Sexp::List(l) => match l.as_slice() {
            [Sexp::Atom(h), _, a, b] if h == "ite" => untyped_integer(a) && untyped_integer(b),
            [Sexp::Atom(h), args @ ..] if matches!(h.as_str(), "+" | "*" | "-" | "mod") => {
                args.iter().all(untyped_integer)
            }
            _ => false,
        },
    }
}

struct Tr {
    bools: HashSet<String>,
}

impl Tr {
    fn term(&self, e: &Sexp) -> Result<String, String> {
        match e {
            Sexp::Utf16(units) => Ok(format!("({units:?} : List ℕ)")),
            Sexp::Atom(a) => {
                if a == "true" {
                    Ok("True".into())
                } else if a == "false" {
                    Ok("False".into())
                } else if digits(a) {
                    Ok(a.clone())
                } else if let Some((whole, fraction)) = a.split_once('.')
                    && digits(whole)
                    && digits(fraction)
                {
                    // Lean would otherwise infer Float for isolated decimals.
                    Ok(format!("({} : ℝ)", a.strip_suffix(".0").unwrap_or(a)))
                } else {
                    Ok(ident(a))
                }
            }
            Sexp::List(l) => {
                let Some(Sexp::Atom(head)) = l.first() else {
                    return Err(format!("unsupported term {e:?}"));
                };
                let args = &l[1..];
                match (head.as_str(), args.len()) {
                    (op, _) if op.starts_with("str.") => strings::translate(self, op, args),
                    ("and" | "or", 0) => Ok(if head == "and" { "True" } else { "False" }.into()),
                    ("and" | "or", _) => {
                        let sep = if head == "and" { " ∧ " } else { " ∨ " };
                        Ok(format!("({})", self.terms(args)?.join(sep)))
                    }
                    ("not", 1) => Ok(format!("(¬ {})", self.term(&args[0])?)),
                    ("=>", n) if n >= 2 => Ok(format!("({})", self.terms(args)?.join(" → "))),
                    ("<" | "<=" | ">" | ">=", n) if n >= 2 => {
                        let op = match head.as_str() {
                            "<=" => "≤",
                            "<" => "<",
                            ">=" => "≥",
                            _ => ">",
                        };
                        let ts = self.terms(args)?;
                        let parts: Vec<String> = ts
                            .windows(2)
                            .map(|w| format!("{} {op} {}", w[0], w[1]))
                            .collect();
                        Ok(format!("({})", parts.join(" ∧ ")))
                    }
                    ("=", 2) => {
                        let op = if is_prop(&args[0], &self.bools) || is_prop(&args[1], &self.bools)
                        {
                            "↔"
                        } else {
                            "="
                        };
                        Ok(format!(
                            "({} {op} {})",
                            self.term(&args[0])?,
                            self.term(&args[1])?
                        ))
                    }
                    ("distinct", 2) => Ok(format!(
                        "({} ≠ {})",
                        self.term(&args[0])?,
                        self.term(&args[1])?
                    )),
                    ("ite", 3) => Ok(format!(
                        "(if {} then {} else {})",
                        self.term(&args[0])?,
                        self.term(&args[1])?,
                        self.term(&args[2])?
                    )),
                    ("+" | "*", n) if n >= 1 => Ok(format!(
                        "({})",
                        self.terms(args)?.join(&format!(" {head} "))
                    )),
                    ("-", 1) => Ok(format!("(-{})", self.term(&args[0])?)),
                    ("-", n) if n >= 2 => {
                        let ty = if untyped_integer(e) { " : ℤ" } else { "" };
                        Ok(format!("({}{ty})", self.terms(args)?.join(" - ")))
                    }
                    ("/", n) if n >= 2 => Ok(format!("({} : ℝ)", self.terms(args)?.join(" / "))),
                    // SMT-LIB `mod` and Lean's `Int.emod` (`%` on ℤ) agree: the
                    // result is in [0, |b|) for every b ≠ 0.
                    ("mod", 2) => Ok(format!(
                        "({} % {})",
                        self.term(&args[0])?,
                        self.term(&args[1])?
                    )),
                    ("to_real", 1) => Ok(format!("(({} : ℤ) : ℝ)", self.term(&args[0])?)),
                    ("to_int", 1) => Ok(format!("⌊{}⌋", self.term(&args[0])?)),
                    ("is_int", 1) => Ok(format!("(∃ k : ℤ, {} = (k : ℝ))", self.term(&args[0])?)),
                    ("select", 2) => Ok(format!(
                        "({} {})",
                        self.term(&args[0])?,
                        self.term(&args[1])?
                    )),
                    ("forall" | "exists", 2) => {
                        let Sexp::List(binders) = &args[0] else {
                            return Err("quantifier without binder list".into());
                        };
                        let mut bs = Vec::new();
                        let mut inner = Tr {
                            bools: self.bools.clone(),
                        };
                        for b in binders {
                            let Sexp::List(p) = b else {
                                return Err("malformed binder".into());
                            };
                            let [Sexp::Atom(name), sort] = p.as_slice() else {
                                return Err("malformed binder".into());
                            };
                            let s = sort_of(sort)?;
                            if matches!(s, Sort::String | Sort::StringArray) {
                                return Err("unsupported quantified String binder".into());
                            }
                            if s == Sort::Bool {
                                inner.bools.insert(name.clone());
                            }
                            bs.push(format!("({} : {})", ident(name), lean_sort(s)));
                        }
                        let q = if head == "forall" { "∀" } else { "∃" };
                        Ok(format!("({q} {}, {})", bs.join(" "), inner.term(&args[1])?))
                    }
                    (h, n) => Err(format!("unsupported operator `{h}` with {n} argument(s)")),
                }
            }
        }
    }

    fn terms(&self, es: &[Sexp]) -> Result<Vec<String>, String> {
        es.iter().map(|e| self.term(e)).collect()
    }
}

const HEADER: &str =
    "import Mathlib\n\nopen Classical\n\nset_option linter.unusedVariables false\n\n/-- ";

/// Render `ob` as a standalone Lean 4 file with one theorem named `theorem`
/// (use [`theorem_name`]). `note` is extra text for the doc comment, such as
/// "Z3 refuted this obligation".
pub fn to_lean(ob: &Obligation, theorem: &str, note: &str) -> Result<String, String> {
    let cmds = parse_sexps(&ob.script)?;
    let mut tr = Tr {
        bools: HashSet::new(),
    };
    let mut binders = Vec::new();
    let mut names = HashSet::new();
    let mut asserts: Vec<&Sexp> = Vec::new();
    for c in &cmds {
        let Sexp::List(l) = c else {
            return Err("stray atom at top level".into());
        };
        match l.as_slice() {
            [Sexp::Atom(h), Sexp::Atom(name), sort] if h == "declare-const" => {
                let s = sort_of(sort)?;
                if s == Sort::Bool {
                    tr.bools.insert(name.clone());
                }
                let id = ident(name);
                if !names.insert(id.clone()) {
                    return Err(format!(
                        "multiple SMT variables map to Lean identifier `{id}`"
                    ));
                }
                binders.push(format!("({id} : {})", lean_sort(s)));
            }
            [Sexp::Atom(h), body] if h == "assert" => asserts.push(body),
            [Sexp::Atom(h), ..]
                if matches!(
                    h.as_str(),
                    "set-logic" | "set-option" | "check-sat" | "get-value" | "exit"
                ) => {}
            _ => return Err(format!("unsupported SMT command {c:?}")),
        }
    }
    // The last assert is `(not GOAL)`; without it the goal is `False`.
    let mut goal = "False".to_string();
    if let Some(last) = asserts.last()
        && let Sexp::List(l) = last
        && let [Sexp::Atom(h), g] = l.as_slice()
        && h == "not"
    {
        goal = tr.term(g)?;
        asserts.pop();
    }
    let mut out = String::from(HEADER);
    out.push_str(&format!(
        "`{}` (line {}): {}.",
        doc_text(&ob.function),
        ob.line,
        doc_text(&ob.what)
    ));
    if !note.is_empty() {
        out.push_str("\n\n");
        out.push_str(&doc_text(note));
    }
    out.push_str("\n-/\n");
    out.push_str(&format!("theorem {theorem}"));
    for b in &binders {
        out.push_str(&format!("\n    {b}"));
    }
    for (i, a) in asserts.iter().enumerate() {
        out.push_str(&format!("\n    (h{} : {})", i + 1, tr.term(a)?));
    }
    out.push_str(&format!("\n    : {goal} := by\n  sorry\n"));
    Ok(out)
}

/// Keep text from closing the doc comment early.
fn doc_text(s: &str) -> String {
    s.replace("/-", "/ -").replace("-/", "- /")
}

/// Lean theorem (and module) name of obligation number `n` (1-based) of `function`.
pub fn theorem_name(function: &str, n: usize) -> String {
    format!("{}_{n}", ident(function))
}

/// Pick distinct filenames even on a case-insensitive volume. Keep existing
/// spellings so re-exporting in a different order still finds edited proofs.
#[derive(Default)]
pub struct ExportNames {
    used: HashSet<String>,
    existing: HashMap<String, String>,
}

impl ExportNames {
    pub fn in_dir(dir: &Path, extension: &str) -> io::Result<Self> {
        let mut names = Self::default();
        for stem in export_stems(dir, extension)? {
            names.existing.insert(stem.to_lowercase(), stem);
        }
        Ok(names)
    }

    pub fn claim(&mut self, base: String) -> String {
        let mut name = base.clone();
        let mut k = 2;
        loop {
            let key = name.to_lowercase();
            if self.existing.get(&key).is_none_or(|old| *old == name) && self.used.insert(key) {
                return name;
            }
            name = format!("{base}_{k}");
            k += 1;
        }
    }
}

pub(super) fn export_stems(dir: &Path, extension: &str) -> io::Result<Vec<String>> {
    let entries = match std::fs::read_dir(dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(vec![]),
        result => result?,
    };
    let mut stems = Vec::new();
    for entry in entries {
        let path = entry?.path();
        if path.extension().is_some_and(|ext| ext == extension)
            && let Some(stem) = path.file_stem().and_then(|s| s.to_str())
        {
            stems.push(stem.to_owned());
        }
    }
    Ok(stems)
}

/// The files that turn a directory of theorems into a Lake project. The
/// theorems themselves go in `Obligations/<theorem>.lean`.
pub fn project_files() -> Vec<(&'static str, String)> {
    vec![
        ("lean-toolchain", "leanprover/lean4:v4.24.0\n".to_string()),
        (
            "lakefile.lean",
            "import Lake\nopen Lake DSL\n\n\
             package shakeits_obligations\n\n\
             require mathlib from git \"https://github.com/leanprover-community/mathlib4\" @ \"v4.24.0\"\n\n\
             @[default_target]\n\
             lean_lib Obligations where\n  globs := #[.submodules `Obligations]\n"
                .to_string(),
        ),
        ("README.md", README.to_string()),
    ]
}

fn placeholder_body(text: &str) -> Option<&str> {
    let (_, body) = text.strip_prefix(HEADER)?.split_once("\n-/\n")?;
    body.strip_suffix(" := by\n  sorry\n")
}

/// Write `text` as `<dir>/Obligations/<name>.lean`. Keep proofs whose
/// statement is unchanged, even if the line number or Z3 note changed.
/// Refresh notes on original placeholders. Returns whether the file was written.
pub fn write_theorem(dir: &Path, name: &str, text: &str) -> std::io::Result<bool> {
    let sub = dir.join("Obligations");
    std::fs::create_dir_all(&sub)?;
    let path = sub.join(format!("{name}.lean"));
    if let Ok(old) = std::fs::read_to_string(&path)
        && let Some(expected) = crate::statement_of(text, name)
        && crate::statement_of(&old, name).as_ref() == Some(&expected)
    {
        let old = old.replace("\r\n", "\n");
        if old == text
            || placeholder_body(&old).is_none()
            || placeholder_body(&old) != placeholder_body(text)
        {
            return Ok(false);
        }
    }
    std::fs::write(path, text)?;
    Ok(true)
}

/// Write the Lake project stubs into `dir`, leaving existing files alone.
pub fn write_project(dir: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    for (name, text) in project_files() {
        let path = dir.join(name);
        if !path.exists() {
            std::fs::write(path, text)?;
        }
    }
    Ok(())
}

const README: &str = "\
# ShakeITS obligations in Lean 4

Each file in `Obligations/` is one proof obligation that Z3 could not close,
written as a Lean 4 theorem whose proof is `sorry`. Hypotheses `h1`, `h2`, ...
are the facts ShakeITS assumes (preconditions, path conditions, loop
invariants); the goal after `:` is what must follow from them.

## Setup

```sh
lake update                                    # fetches Mathlib matching Lean v4.24.0
lake exe cache get                             # prebuilt Mathlib, saves an hour of compiling
```

## Filling in the proofs

In a trusted project, try `shakeits lean prove DIR FILE...` with this directory
and the source files you exported. It replaces untouched `sorry` placeholders
only when the generated arithmetic proof passes Lean and the axiom checks.
For the remaining goals:

1. Open a file and replace `sorry` with a proof. Real arithmetic is usually
   `nlinarith`, `linarith`, `positivity` or `field_simp`; integers `omega`;
   quantifiers `intro` / `obtain` / `refine ⟨_, _⟩` first.
2. Check it: `lake env lean Obligations/<name>.lean`, or `lake build`.
3. Do not edit the statement. A proof of a changed statement proves nothing
   about your code.
4. The proofs are done only when no `sorry` remains and `lake build` reports
   no `declaration uses 'sorry'` warning:
   `grep -rn sorry Obligations/` must print nothing.

## Refuted obligations

A file marked *refuted* is false: Z3 found a counterexample, so no proof exists.
Fix the code or its contract, then run `shakeits check --emit-lean` again.

## Trust

Use `shakeits lean check --require-lean DIR FILE...` to check proofs against
the source and `shakeits check --lean-proofs DIR FILE...` for the overall
verdict. The translation from SMT-LIB to Lean is trusted. Lake and Lean can
execute project code. Only check trusted projects and proof files.
";

#[cfg(test)]
mod tests {
    use super::*;

    fn ob(script: &str) -> Obligation {
        Obligation {
            function: "f".into(),
            what: "postcondition `result >= 0`".into(),
            line: 7,
            script: script.into(),
            watch: Vec::new(),
        }
    }

    fn lean(script: &str) -> String {
        to_lean(&ob(script), "f_1", "").unwrap()
    }

    /// The `: GOAL` of a one-assert script `(assert (not G))`.
    fn goal(g: &str) -> String {
        let out = lean(&format!(
            "(declare-const x Real)(declare-const n Int)(declare-const b Bool)\
             (declare-const xs (Array Int Real))(assert (not {g}))(check-sat)"
        ));
        let line = out.lines().find(|l| l.starts_with("    : ")).unwrap();
        line["    : ".len()..line.len() - " := by".len()].to_string()
    }

    #[test]
    fn sexp_parser() {
        let s = parse_sexps("(a (b c) ; comment\n d) e |q r|").unwrap();
        assert_eq!(
            s,
            vec![
                Sexp::List(vec![
                    Sexp::Atom("a".into()),
                    Sexp::List(vec![Sexp::Atom("b".into()), Sexp::Atom("c".into())]),
                    Sexp::Atom("d".into())
                ]),
                Sexp::Atom("e".into()),
                Sexp::Atom("q r".into())
            ]
        );
        assert!(parse_sexps("(a").is_err());
        assert!(parse_sexps("a)").is_err());
        assert!(parse_sexps("|a").is_err());
        assert_eq!(parse_sexps("").unwrap(), vec![]);
    }

    #[test]
    fn smt_literals_keep_code_units_and_do_not_start_comments_or_terms() {
        let units = [
            0, 10, 32, 34, 40, 41, 59, 92, 124, 0xd800, 0x2f, 0xdfff, 0xffff,
        ];
        let text = crate::smt_string(&units);
        assert_eq!(parse_sexps(&text).unwrap(), [Sexp::Utf16(units.to_vec())]);
        assert_eq!(
            parse_sexps("\"\";comment\n\"a\"\"b\"").unwrap(),
            [Sexp::Utf16(vec![]), Sexp::Utf16(vec![97, 34, 98])]
        );
        assert_eq!(
            goal(r#"(= "sorry" "a; )")"#),
            "(([115, 111, 114, 114, 121] : List ℕ) = ([97, 59, 32, 41] : List ℕ))"
        );
        for bad in [
            r#""unfinished"#,
            r#""bad\""#,
            r#""\u{}""#,
            r#""\u{1f600}""#,
            r#""\u{0xF}""#,
            r#""\u{abcd""#,
            r#""\u{000000}""#,
            r#""😀""#,
        ] {
            assert!(parse_sexps(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn strings_keep_all_range_assertions_and_compare_predicates_as_props() {
        let script = r#"
            (declare-const p_s String)
            (assert (str.in_re p_s (re.* (re.range "\u{0}" "\u{ffff}"))))
            (assert (str.in_re p_s (re.+ (re.range "0" "9"))))
            (assert (not (= (str.prefixof "x" p_s) (str.suffixof "x" p_s))))"#;
        let text = lean(script);
        assert!(text.contains("(p_s : List ℕ)"));
        assert!(text.contains("∀ c ∈ s, 0 ≤ c ∧ c ≤ 65535"));
        assert!(text.contains("s ≠ [] ∧ (∀ c ∈ s, 48 ≤ c ∧ c ≤ 57)"));
        assert!(text.contains("s = p ++ r") && text.contains("s = r ++ p"));
        assert!(text.contains(" ↔ "));
        let changed = text.replace("65535", "127");
        assert_ne!(
            crate::statement_of(&text, "f_1"),
            crate::statement_of(&changed, "f_1")
        );
    }

    #[test]
    fn slice_and_search_preserve_integer_offsets_and_empty_needle_boundary() {
        let part = goal(r#"(= (str.substr "ab" (- 1) 5) "")"#);
        assert!(part.contains("if i < 0 then ([] : List ℕ)"));
        assert!(part.contains("List.take (Int.toNat n) (List.drop (Int.toNat i) s)"));
        assert!(part.contains("([97, 98] : List ℕ) (-1) 5"));
        let search = goal(r#"(= (str.indexof "a" "" 1) 1)"#);
        assert!(search.contains("if i < 0 then (-1 : ℤ)"));
        assert!(search.contains("List.range (List.length s + 1)"));
        assert!(search.contains("i ≤ Int.ofNat k"));
        assert!(search.contains("([97] : List ℕ) ([] : List ℕ) 1"));
        assert!(goal(r#"(= (str.contains "" "") true)"#).contains(" ≥ 0) ↔ True"));
    }

    #[test]
    fn refuses_unsupported_string_expressions_even_in_hypotheses() {
        for term in [
            r#"(str.in_re s (re.* (str.to_re "x")))"#,
            r#"(str.in_re s (re.* (re.range "ab" "c")))"#,
            r#"(str.in_re s (re.union re.allchar re.none))"#,
            r#"(= (str.replace s "x" "y") s)"#,
            r#"(= (str.from_int 0) "0")"#,
            r#"(str.< s "z")"#,
            r#"(str.at s)"#,
            r#"(exists ((t String)) (= t s))"#,
        ] {
            let script = format!("(declare-const s String)(assert {term})(assert (not true))");
            let error = to_lean(&ob(&script), "f_1", "").unwrap_err();
            assert!(error.contains("unsupported"), "{error}");
        }
    }

    #[test]
    fn identifiers() {
        assert_eq!(ident("p_xs"), "p_xs");
        assert_eq!(ident("a$b"), "a_b");
        assert_eq!(ident("1a"), "x_1a");
        assert_eq!(ident("fun"), "fun_");
        assert_eq!(theorem_name("my-fn", 3), "my_fn_3");
    }

    #[test]
    fn sorts_and_binders() {
        let out = lean(
            "(declare-const x Real)(declare-const n Int)(declare-const b Bool)\
             (declare-const xs (Array Int Real))(assert (not true))",
        );
        assert!(out.contains("(x : ℝ)\n    (n : ℤ)\n    (b : Prop)\n    (xs : ℤ → ℝ)"));
        assert!(out.contains(": True := by\n  sorry"));
        assert!(out.starts_with("import Mathlib"));
    }

    #[test]
    fn hypotheses_numbered() {
        let out =
            lean("(declare-const n Int)(assert (> n 0))(assert (< n 5))(assert (not (= n 3)))");
        assert!(out.contains("(h1 : (n > 0))"));
        assert!(out.contains("(h2 : (n < 5))"));
        assert!(out.contains(": (n = 3) := by"));
    }

    #[test]
    fn missing_goal_is_false() {
        let out = lean("(declare-const n Int)(assert (> n 0))");
        assert!(out.contains(": False := by"));
        assert!(out.contains("(h1 : (n > 0))"));
    }

    #[test]
    fn connectives_and_comparisons() {
        assert_eq!(goal("(and (<= 0 n) (< n 3))"), "((0 ≤ n) ∧ (n < 3))");
        assert_eq!(
            goal("(or (>= x 1.0) (> x 2.0))"),
            "((x ≥ (1 : ℝ)) ∨ (x > (2 : ℝ)))"
        );
        assert_eq!(
            goal("(=> (< x 1.0) (not (= x 0.0)))"),
            "((x < (1 : ℝ)) → (¬ (x = (0 : ℝ))))"
        );
        assert_eq!(goal("(and)"), "True");
        assert_eq!(goal("(= b (> x 0.0))"), "(b ↔ (x > (0 : ℝ)))");
        assert_eq!(goal("(<= 0 n 5)"), "(0 ≤ n ∧ n ≤ 5)");
    }

    #[test]
    fn arithmetic() {
        assert_eq!(goal("(= x (+ x 1.0 2.0))"), "(x = (x + (1 : ℝ) + (2 : ℝ)))");
        assert_eq!(goal("(= x (* 2.0 x))"), "(x = ((2 : ℝ) * x))");
        assert_eq!(goal("(= x (- x))"), "(x = (-x))");
        assert_eq!(goal("(= x (- x 1.0 2.0))"), "(x = (x - (1 : ℝ) - (2 : ℝ)))");
        assert_eq!(goal("(= x (/ x 2.0))"), "(x = (x / (2 : ℝ) : ℝ))");
        assert_eq!(goal("(= x (- 1.0))"), "(x = (-(1 : ℝ)))");
        assert_eq!(goal("(= x 0.125)"), "(x = (0.125 : ℝ))");
        assert_eq!(goal("(= (- 1 2) 0)"), "((1 - 2 : ℤ) = 0)");
    }

    #[test]
    fn conversions_and_arrays() {
        assert_eq!(goal("(= x (to_real n))"), "(x = ((n : ℤ) : ℝ))");
        assert_eq!(goal("(= n (to_int x))"), "(n = ⌊x⌋)");
        assert_eq!(goal("(is_int x)"), "(∃ k : ℤ, x = (k : ℝ))");
        assert_eq!(goal("(<= (select xs n) x)"), "((xs n) ≤ x)");
        assert_eq!(goal("(<= (select xs (+ n 1)) x)"), "((xs (n + 1)) ≤ x)");
    }

    #[test]
    fn quantifiers_and_ite() {
        assert_eq!(
            goal("(forall ((k Int)) (=> (and (<= 0 k) (< k n)) (<= (select xs k) x)))"),
            "(∀ (k : ℤ), (((0 ≤ k) ∧ (k < n)) → ((xs k) ≤ x)))"
        );
        assert_eq!(
            goal("(exists ((k Int) (y Real)) (= (select xs k) y))"),
            "(∃ (k : ℤ) (y : ℝ), ((xs k) = y))"
        );
        assert_eq!(
            goal("(= x (ite (< x 0.0) (- x) x))"),
            "(x = (if (x < (0 : ℝ)) then (-x) else x))"
        );
        assert_eq!(
            goal("(ite b (> x 0.0) (< x 0.0))"),
            "(if b then (x > (0 : ℝ)) else (x < (0 : ℝ)))"
        );
    }

    #[test]
    fn unsupported_is_an_error() {
        let e = to_lean(
            &ob("(declare-const x Real)(assert (not (foo x)))"),
            "f_1",
            "",
        )
        .unwrap_err();
        assert!(e.contains("foo"));
        assert!(to_lean(&ob("(declare-const x (Array Int Bool))"), "f_1", "").is_err());
        assert!(to_lean(&ob("(declare-const p_a$b Real)(declare-const p_a_b Real)(assert (not (= p_a$b p_a_b)))"), "f_1", "").is_err());
    }

    #[test]
    fn doc_comment_cannot_be_closed_early() {
        let mut o = ob("(assert (not true))");
        o.what = "tricky -/ text".into();
        let out = to_lean(&o, "f_1", "").unwrap();
        assert!(out.contains("(line 7): tricky - / text."));
    }

    #[test]
    fn rewrite_keeps_finished_proofs() {
        let dir = std::env::temp_dir().join(format!("shakeits_lean_{}", std::process::id()));
        let stmt = "theorem t (n : ℤ) : n = n";
        assert!(write_theorem(&dir, "t", &format!("{stmt} := by\n  sorry\n")).unwrap());
        let path = dir.join("Obligations/t.lean");
        std::fs::write(&path, format!("{stmt} := by\n  rfl\n")).unwrap();
        assert!(!write_theorem(&dir, "t", &format!("{stmt} := by\n  sorry\n")).unwrap());
        assert!(std::fs::read_to_string(&path).unwrap().contains("rfl"));
        let partial = format!("-- my notes\n{stmt} := by\n  skip\n  sorry\n");
        std::fs::write(&path, &partial).unwrap();
        assert!(
            !write_theorem(&dir, "t", &format!("-- new note\n{stmt} := by\n  sorry\n")).unwrap()
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), partial);
        assert!(write_theorem(&dir, "t", "theorem t : True := by\n  sorry\n").unwrap());
        write_project(&dir).unwrap();
        assert!(dir.join("lakefile.lean").is_file());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn project_files_present() {
        let files = project_files();
        let names: Vec<&str> = files.iter().map(|(n, _)| *n).collect();
        assert_eq!(names, ["lean-toolchain", "lakefile.lean", "README.md"]);
        assert!(files[1].1.contains("require mathlib") && files[1].1.contains("@ \"v4.24.0\""));
        assert!(files[2].1.contains("sorry"));
    }
}
