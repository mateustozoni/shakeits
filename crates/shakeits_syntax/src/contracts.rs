//! Contracts: ShakeITS's own syntax, plus a JSDoc fallback.
//!
//! The primary form, in `.sts` files, is ShakeITS syntax written directly
//! above a function:
//!
//! ```text
//! @requires index >= 0 && index < xs.length
//! @ensures result === xs[index]
//! export function get(xs: number[], index: number): number { ... }
//! ```
//!
//! That is not valid TypeScript, so [`strip_native`] blanks those lines out
//! (keeping every byte offset and line number) before the file goes to the
//! TypeScript parser, and remembers which declaration each block belongs to.
//! `shakeits build` prints the same blanked file for `tsc`, `node` or a bundler.
//!
//! In `.ts` and `.js` files the same tags go inside a `/** ... */` comment,
//! so those files stay plain TypeScript / JavaScript. Consecutive tags may
//! share a line. Put a tag on its own line when it could read as prose,
//! especially a bare `@verify` or single-word predicate after a description.
//!
//! Supported tags (v0):
//! - `@requires <expr>`: precondition, may span several lines
//! - `@ensures <expr>`: postcondition; `result` names the return value
//! - `@verify`: opt in to verification without a contract (still checks
//!   array bounds, division by zero, `console.assert` and callee contracts)

use std::collections::{BTreeMap, HashMap};

use oxc_ast::Comment;
use oxc_ast::ast::{Program, Statement};
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;

mod jsdoc;
mod native;
pub use native::strip_native;

/// Contract clauses with the line each starts on.
pub type Clauses = Vec<(String, u32)>;

#[derive(Clone, Debug, Default)]
pub struct ContractText {
    /// First native annotation, including a bare `@verify`, if any.
    pub native_line: Option<u32>,
    pub requires: Vec<(String, u32)>,
    pub ensures: Vec<(String, u32)>,
    /// `@invariant` clauses, for the loop that follows.
    pub invariants: Vec<(String, u32)>,
    /// `@decreases` clauses, for the loop that follows (at most one is allowed).
    pub decreases: Vec<(String, u32)>,
    pub verify: bool,
    /// JSDoc `@param {type} name` (used for `.js` files, which have no annotations).
    pub param_types: Vec<(String, String)>,
    /// JSDoc `@returns {type}`.
    pub return_type: Option<String>,
    /// Free-text `@context` block.
    pub context: Option<ContextText>,
}

/// A `@context` block: prose for the next person or model that changes the
/// function (why it exists, what it assumes, who relies on it).
///
/// ```text
/// @context #3f2a91c0
/// Prices are in cents. Called by checkout after the cart is locked, so
/// the list never changes while we read it.
/// @end
/// ```
///
/// `#3f2a91c0` is a stamp: the fingerprint of the function's code and
/// contracts when the context was last reviewed. When the code changes, the
/// stamp no longer matches and `shakeits check` reports the context as stale,
/// which pushes whoever changed the code to update the explanation too.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ContextText {
    pub text: String,
    pub stamp: Option<String>,
    /// Line of the `@context` tag.
    pub line: u32,
}

impl ContextText {
    fn start(rest: &str, line: u32) -> ContextText {
        let rest = rest.trim();
        let (stamp, text) = match rest.strip_prefix('#') {
            Some(r) => {
                let (s, t) = r.split_once(char::is_whitespace).unwrap_or((r, ""));
                (Some(s.to_string()), t.trim())
            }
            None => (None, rest),
        };
        ContextText {
            text: text.to_string(),
            stamp,
            line,
        }
    }

    fn push_line(&mut self, line: &str) {
        if !self.text.is_empty() {
            self.text.push('\n');
        }
        self.text.push_str(line);
    }
}

/// Lines that close a `@context` block.
pub(crate) const CONTEXT_END: [&str; 4] = ["@end", "@endcontext", "@endcomment", "@end-context"];

#[derive(Clone, Copy, PartialEq)]
enum Open {
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Context,
}

impl ContractText {
    fn clause_list(&mut self, open: Open) -> Option<&mut Vec<(String, u32)>> {
        match open {
            Open::Requires => Some(&mut self.requires),
            Open::Ensures => Some(&mut self.ensures),
            Open::Invariant => Some(&mut self.invariants),
            Open::Decreases => Some(&mut self.decreases),
            Open::Context => None,
        }
    }
}

/// The `/** ... */` comment that directly precedes `stmt_start`, if any,
/// with the byte offset where it starts.
pub fn doc_comment_before<'s>(
    source: &'s str,
    comments: &[Comment],
    stmt_start: u32,
) -> Option<(&'s str, u32)> {
    let c = comments.iter().rev().find(|c| c.span.end <= stmt_start)?;
    let between = &source[c.span.end as usize..stmt_start as usize];
    if !between.trim().is_empty() {
        return None;
    }
    let text = &source[c.span.start as usize..c.span.end as usize];
    text.starts_with("/**").then_some((text, c.span.start))
}

/// Key doc comments by the first non-whitespace byte after them. A direct
/// declaration or member consumes its comment. Leftover opt-ins must not
/// disappear, even on nested declarations or unsupported exports.
pub(crate) type Docs = BTreeMap<u32, (u32, ContractText)>;

pub(crate) fn index_docs(source: &str, comments: &[Comment], lines: &crate::LineIndex) -> Docs {
    let mut docs = Docs::new();
    for c in comments {
        let text = &source[c.span.start as usize..c.span.end as usize];
        if text.starts_with("/**") && text.contains('@') {
            let rest = source[c.span.end as usize..].trim_start();
            let target = (source.len() - rest.len()) as u32;
            let line = lines.line(c.span.start);
            docs.insert(target, (line, parse_tags(text, line)));
        }
    }
    docs
}

/// Loop clauses also use JSDoc. Account for them before diagnosing leftover
/// contracts, including in unverified functions whose bodies were never lowered.
pub(crate) fn exclude_loop_docs(program: &Program<'_>, source: &str, docs: &mut Docs) {
    if !docs
        .values()
        .any(|(_, c)| !c.decreases.is_empty() || !c.invariants.is_empty())
    {
        return;
    }
    struct Loops<'s> {
        source: &'s str,
        comments: &'s [Comment],
        docs: &'s mut Docs,
    }
    impl<'a> Visit<'a> for Loops<'_> {
        fn visit_statement(&mut self, stmt: &Statement<'a>) {
            if matches!(
                stmt,
                Statement::ForStatement(_) | Statement::WhileStatement(_)
            ) {
                for (_, target) in comments_before(self.source, self.comments, stmt.span().start) {
                    if self.docs.get(&target).is_some_and(|(_, c)| !c.verify) {
                        self.docs.remove(&target);
                    }
                }
            }
            walk::walk_statement(self, stmt);
        }
    }
    Loops {
        source,
        comments: &program.comments,
        docs,
    }
    .visit_program(program);
}

/// Parse the tags of a doc comment whose first line is `first_line`.
pub fn parse_tags(comment: &str, first_line: u32) -> ContractText {
    parse_comment(comment, first_line, true)
}

fn parse_comment(comment: &str, first_line: u32, jsdoc: bool) -> ContractText {
    fn clean(raw: &str) -> &str {
        let trimmed = raw.trim();
        trimmed.strip_prefix('*').unwrap_or(trimmed).trim()
    }

    let body = comment.trim_start_matches("/**").trim_end_matches("*/");
    let mut out = ContractText::default();
    // Which tag the current (possibly multi-line) text belongs to.
    let mut current: Option<Open> = None;
    let mut fence = None;
    let mut example = false;
    let mut previous = first_line;
    let mut rows = body.lines().enumerate();
    while let Some((i, raw)) = rows.next() {
        let line_no = first_line + i as u32;
        let line = clean(raw);
        if let Some(mark) = fence {
            if line == mark {
                fence = None;
            }
            continue;
        }
        // Only a paired block can suppress later line-leading tags. A
        // single inline code span or unmatched fence must not hide a proof.
        if jsdoc
            && current.is_none()
            && let Some(mark) = ["```", "~~~"].into_iter().find(|m| line.starts_with(m))
            && !line[mark.len()..].contains(mark)
            && rows.clone().any(|(_, raw)| clean(raw) == mark)
        {
            fence = Some(mark);
            continue;
        }
        // Keep expression and context continuation lines intact. Ordinary
        // comments above loops still require tags at the start of a line.
        let parts = if jsdoc && ((current.is_none() && !example) || line.starts_with('@')) {
            jsdoc::fragments(line)
        } else {
            vec![line]
        };
        for line in parts {
            if CONTEXT_END.contains(&line) {
                current = None;
                continue;
            }
            if let Some(rest) = line.strip_prefix('@') {
                previous = line_no;
                let (tag, expr) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
                example = tag == "example";
                current = match tag {
                    "requires" | "pre" => {
                        out.requires.push((expr.trim().to_string(), line_no));
                        Some(Open::Requires)
                    }
                    "ensures" | "post" => {
                        out.ensures.push((expr.trim().to_string(), line_no));
                        Some(Open::Ensures)
                    }
                    "invariant" => {
                        out.invariants.push((expr.trim().to_string(), line_no));
                        Some(Open::Invariant)
                    }
                    "decreases" => {
                        out.decreases.push((expr.trim().to_string(), line_no));
                        Some(Open::Decreases)
                    }
                    "context" => {
                        out.context = Some(ContextText::start(expr, line_no));
                        Some(Open::Context)
                    }
                    "verify" => {
                        out.verify = true;
                        None
                    }
                    "param" | "arg" | "argument" => {
                        if let Some((ty, name)) = jsdoc_type(expr) {
                            let name = name.split_whitespace().next().unwrap_or("").to_string();
                            out.param_types.push((name, ty));
                        }
                        None
                    }
                    "returns" | "return" => {
                        out.return_type = jsdoc_type(expr).map(|(ty, _)| ty);
                        None
                    }
                    _ => None,
                };
            } else if current == Some(Open::Context) {
                if let Some(c) = out.context.as_mut() {
                    c.push_line(line);
                }
            } else if !line.is_empty() {
                let target = current
                    .and_then(|o| out.clause_list(o))
                    .and_then(|l| l.last_mut());
                if let Some((text, _)) = target {
                    // Joining lines with spaces changes both `//` and template literals.
                    text.extend(std::iter::repeat_n('\n', (line_no - previous) as usize));
                    previous = line_no;
                    text.push_str(line);
                }
            }
        }
    }
    out.verify |= !out.requires.is_empty() || !out.ensures.is_empty();
    out
}

/// Contiguous leading comments, closest first, and the offset immediately
/// following each comment and its trailing whitespace.
fn comments_before<'a>(
    source: &'a str,
    comments: &'a [Comment],
    mut end: u32,
) -> impl Iterator<Item = (&'a Comment, u32)> {
    let index = comments.partition_point(|c| c.span.end <= end);
    comments[..index].iter().rev().map_while(move |c| {
        if !source[c.span.end as usize..end as usize].trim().is_empty() {
            return None;
        }
        let target = end;
        end = c.span.start;
        Some((c, target))
    })
}

/// `@invariant` and `@decreases` clauses written in the comments directly
/// above a loop starting at `stmt_start`: `// @invariant ...` lines or a
/// `/* */` block.
pub fn loop_clauses_before(
    source: &str,
    comments: &[Comment],
    stmt_start: u32,
    line_of: impl Fn(u32) -> u32,
) -> (Clauses, Clauses) {
    let texts: Vec<_> = comments_before(source, comments, stmt_start).collect();
    let mut out = Vec::new();
    let mut decreases = Vec::new();
    for (c, _) in texts.into_iter().rev() {
        let raw = &source[c.span.start as usize..c.span.end as usize];
        let line = line_of(c.span.start);
        let (text, first) = if c.is_line() {
            (
                format!("/**\n{}\n*/", raw.trim_start_matches('/')),
                line - 1,
            )
        } else {
            (
                format!(
                    "/**{}",
                    raw.trim_start_matches("/*").trim_start_matches('*')
                ),
                line,
            )
        };
        let tags = parse_comment(&text, first, raw.starts_with("/**"));
        out.extend(tags.invariants);
        decreases.extend(tags.decreases);
    }
    (out, decreases)
}

/// `{number} x - doc` → ("number", "x - doc")
fn jsdoc_type(text: &str) -> Option<(String, String)> {
    let rest = text.trim().strip_prefix('{')?;
    // The type may itself contain braces: `{{x: number}}`.
    let mut depth = 0usize;
    for (i, c) in rest.char_indices() {
        match c {
            '{' => depth += 1,
            '}' if depth == 0 => {
                return Some((
                    rest[..i].trim().to_string(),
                    rest[i + 1..].trim().to_string(),
                ));
            }
            '}' => depth -= 1,
            _ => {}
        }
    }
    None
}

/// Result of [`strip_native`].
#[derive(Debug, Default)]
pub struct Stripped {
    /// The source with every contract line replaced by spaces (for parsing).
    pub source: String,
    /// Output of `shakeits build`: like `source`, but `@context` blocks
    /// become `/** ... */` comments, so editors still show them. Same number
    /// of lines as the input.
    pub built: String,
    /// Contracts keyed by the byte offset of the declaration they precede.
    pub contracts: HashMap<u32, ContractText>,
    /// Syntax or placement errors in native annotations. Never emit a partial file.
    pub errors: Vec<crate::ir::LowerError>,
}

impl ContractText {
    pub fn merge(&mut self, other: ContractText) {
        self.native_line = self.native_line.or(other.native_line);
        self.requires.extend(other.requires);
        self.ensures.extend(other.ensures);
        self.invariants.extend(other.invariants);
        self.decreases.extend(other.decreases);
        self.verify |= other.verify;
        if other.context.is_some() {
            self.context = other.context;
        }
        self.param_types.extend(other.param_types);
        if other.return_type.is_some() {
            self.return_type = other.return_type;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_tags_are_blanked_and_attached() {
        let src = "const k = 1;\n\n@requires index >= 0 &&\n  index < xs.length\n@ensures result === xs[index]\nexport function get(xs: number[], index: number): number {\n  return xs[index];\n}\n";
        let s = strip_native(src);
        assert_eq!(s.source.len(), src.len());
        assert_eq!(s.source.lines().count(), src.lines().count());
        assert!(!s.source.contains('@'));
        let at = src.find("export").unwrap() as u32;
        let c = &s.contracts[&at];
        assert_eq!(
            c.requires,
            vec![("index >= 0 &&\n  index < xs.length".to_string(), 3)]
        );
        assert_eq!(c.ensures, vec![("result === xs[index]".to_string(), 5)]);
    }

    #[test]
    fn tags_inside_comments_are_left_alone() {
        let src = "/*\n@requires x > 0\n*/\nfunction f(x: number): number { return x; }\n";
        let s = strip_native(src);
        assert_eq!(s.source, src);
        assert!(s.contracts.is_empty());
    }

    #[test]
    fn class_decorators_are_not_contracts() {
        let src = "@Component\nclass A {}\n";
        assert_eq!(strip_native(src).source, src);
    }

    #[test]
    fn native_context_block() {
        let src = "@context #abcd1234 Why this exists.\nSecond line, with a */ inside.\n@end\n@requires x > 0\nfunction f(x: number): number { return x; }\n";
        let s = strip_native(src);
        assert_eq!(s.source.lines().count(), src.lines().count());
        assert_eq!(s.built.lines().count(), src.lines().count());
        assert!(s.built.starts_with("/** @context #abcd1234 Why this exists.\n * Second line, with a *\\/ inside.\n */\n"), "{}", s.built);
        assert_eq!(
            s.built.lines().nth(3).unwrap(),
            " ".repeat("@requires x > 0".len())
        );
        let c = s.contracts.values().next().unwrap();
        assert_eq!(
            c.context,
            Some(ContextText {
                text: "Why this exists.\nSecond line, with a */ inside.".into(),
                stamp: Some("abcd1234".into()),
                line: 1
            })
        );
        assert_eq!(c.requires.len(), 1);
    }

    #[test]
    fn jsdoc_context_until_next_tag() {
        let c = parse_tags(
            "/**\n * @context\n *   Prices are in cents.\n *   Never negative.\n * @requires x >= 0\n */",
            1,
        );
        let ctx = c.context.unwrap();
        assert_eq!(ctx.text, "Prices are in cents.\nNever negative.");
        assert_eq!((ctx.stamp, ctx.line), (None, 2));
        assert_eq!(c.requires.len(), 1);
    }

    #[test]
    fn native_invariants_attach_to_the_loop() {
        let src = "function f(n: number): number {\n  let i = 0;\n  @invariant i <= n &&\n    i >= 0\n  while (i < n) { i = i + 1; }\n  return i;\n}\n";
        let s = strip_native(src);
        let at = src.find("while").unwrap() as u32;
        assert_eq!(
            s.contracts[&at].invariants,
            vec![("i <= n &&\n    i >= 0".to_string(), 3)]
        );
        assert!(!s.contracts[&at].verify);
    }

    #[test]
    fn comment_invariants() {
        let src = "// @invariant a > 0\n/* @invariant b > 0 */\nwhile (x) {}";
        let at = src.find("while").unwrap() as u32;
        let block = src.find("/*").unwrap() as u32;
        let comments = [
            Comment::new(0, 19, oxc_ast::CommentKind::Line),
            Comment::new(block, block + 22, oxc_ast::CommentKind::SingleLineBlock),
        ];
        let lines = |o: u32| src[..o as usize].matches('\n').count() as u32 + 1;
        let (inv, _) = loop_clauses_before(src, &comments, at, lines);
        assert_eq!(
            inv,
            vec![("a > 0".to_string(), 1), ("b > 0".to_string(), 2)]
        );
    }

    #[test]
    fn jsdoc_types() {
        let c = parse_tags(
            "/**\n * @param {number[]} xs the list\n * @param {number} i\n * @returns {number}\n */",
            1,
        );
        assert_eq!(
            c.param_types,
            vec![
                ("xs".into(), "number[]".into()),
                ("i".into(), "number".into())
            ]
        );
        assert_eq!(c.return_type.as_deref(), Some("number"));
        assert!(!c.verify);
    }

    #[test]
    fn multi_line_tags() {
        let c = parse_tags(
            "/**\n * Doc text.\n * @requires a > 0 &&\n *   b > 0\n * @ensures result > a\n * @returns ignored\n */",
            10,
        );
        assert_eq!(c.requires, vec![("a > 0 &&\nb > 0".to_string(), 12)]);
        assert_eq!(c.ensures, vec![("result > a".to_string(), 14)]);
        assert!(c.verify);
    }
}
