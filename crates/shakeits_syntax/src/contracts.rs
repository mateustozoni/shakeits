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
//! so those files stay plain TypeScript / JavaScript.
//!
//! Supported tags (v0):
//! - `@requires <expr>`: precondition, may span several lines
//! - `@ensures <expr>`: postcondition; `result` names the return value
//! - `@verify`: opt in to verification without a contract (still checks
//!   array bounds, division by zero, `console.assert` and callee contracts)

use std::collections::HashMap;

use oxc_ast::Comment;

/// Contract clauses with the line each starts on.
pub type Clauses = Vec<(String, u32)>;

#[derive(Clone, Debug, Default)]
pub struct ContractText {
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

/// Parse the tags of a doc comment whose first line is `first_line`.
pub fn parse_tags(comment: &str, first_line: u32) -> ContractText {
    let body = comment.trim_start_matches("/**").trim_end_matches("*/");
    let mut out = ContractText::default();
    // Which tag the current (possibly multi-line) text belongs to.
    let mut current: Option<Open> = None;
    for (i, raw) in body.lines().enumerate() {
        let line_no = first_line + i as u32;
        let line = raw.trim().trim_start_matches('*').trim();
        if CONTEXT_END.contains(&line) {
            current = None;
            continue;
        }
        if let Some(rest) = line.strip_prefix('@') {
            let (tag, expr) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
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
                text.push(' ');
                text.push_str(line);
            }
        }
    }
    out.verify |= !out.requires.is_empty() || !out.ensures.is_empty();
    out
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
    let mut texts = Vec::new();
    let mut end = stmt_start;
    for c in comments.iter().rev().filter(|c| c.span.end <= stmt_start) {
        if !source[c.span.end as usize..end as usize].trim().is_empty() {
            break;
        }
        texts.push(c);
        end = c.span.start;
    }
    let mut out = Vec::new();
    let mut decreases = Vec::new();
    for c in texts.into_iter().rev() {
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
        let tags = parse_tags(&text, first);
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
}

const TAGS: [&str; 8] = [
    "requires",
    "ensures",
    "pre",
    "post",
    "verify",
    "context",
    "invariant",
    "decreases",
];

/// Find ShakeITS-syntax contract lines (outside comments), blank them out and
/// attach each block to the next non-blank line.
///
/// A clause continues onto the following lines while its brackets are
/// unbalanced or it ends with a binary operator (`&&`, `||`, `+`, ...).
///
/// ASSUMPTION (v0): this is a line-based pre-pass, not a real grammar. A line
/// inside a multi-line template string that starts with `@requires` would be
/// taken as a contract. The plan is to move this into the parser (a fork of
/// tsc-rs or oxc) so contracts become real syntax nodes.
pub fn strip_native(src: &str) -> Stripped {
    let mut out = src.as_bytes().to_vec();
    let mut built = String::with_capacity(src.len());
    let mut contracts = HashMap::new();
    let mut in_context = false;
    let mut pending = ContractText::default();
    let mut has_pending = false;
    let mut in_block_comment = false;
    // Which list a continuing clause belongs to, while it continues.
    let mut continuing: Option<Open> = None;

    let mut offset = 0usize;
    for (i, line) in src.split_inclusive('\n').enumerate() {
        let line_no = i as u32 + 1;
        let start = offset;
        offset += line.len();
        let trimmed = line.trim();
        let indent = &line[..line.len() - line.trim_start().len()];
        let newline = &line[line.trim_end_matches(['\n', '\r']).len()..];

        if in_block_comment {
            if trimmed.contains("*/") {
                in_block_comment = false;
            }
            built.push_str(line);
            continue;
        }

        if in_context {
            blank(&mut out, start, line.len());
            if CONTEXT_END.contains(&trimmed) {
                in_context = false;
                built.push_str(&format!("{indent} */{newline}"));
            } else {
                if let Some(c) = pending.context.as_mut() {
                    c.push_line(trimmed);
                }
                built.push_str(&format!("{indent} * {}{newline}", comment_safe(trimmed)));
            }
            continue;
        }

        // A clause never continues into a declaration or another contract tag:
        // an unbalanced clause is reported instead of swallowing the function.
        if continuing.is_some()
            && ([
                "function ",
                "class ",
                "static ",
                "export ",
                "async ",
                "type ",
                "interface ",
                "const ",
                "let ",
            ]
            .iter()
            .any(|k| trimmed.starts_with(k))
                || trimmed
                    .strip_prefix('@')
                    .is_some_and(|r| TAGS.iter().any(|t| r.starts_with(t))))
        {
            continuing = None;
        }
        if let Some(open) = continuing {
            let list = pending.clause_list(open).expect("only clauses continue");
            let (text, _) = list.last_mut().expect("continuing clause exists");
            text.push(' ');
            text.push_str(trimmed);
            if !clause_continues(text) {
                continuing = None;
            }
            blank(&mut out, start, line.len());
            built.push_str(newline);
            continue;
        }

        if let Some(rest) = trimmed.strip_prefix('@') {
            let (tag, expr) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
            if TAGS.contains(&tag) {
                let expr = expr.trim().to_string();
                match tag {
                    "verify" => pending.verify = true,
                    "context" => {
                        let c = ContextText::start(&expr, line_no);
                        built.push_str(&format!(
                            "{indent}/** @context{}{}{newline}",
                            c.stamp
                                .as_ref()
                                .map(|s| format!(" #{s}"))
                                .unwrap_or_default(),
                            if c.text.is_empty() {
                                String::new()
                            } else {
                                format!(" {}", comment_safe(&c.text))
                            },
                        ));
                        pending.context = Some(c);
                        in_context = true;
                        has_pending = true;
                        blank(&mut out, start, line.len());
                        continue;
                    }
                    "requires" | "pre" => {
                        continuing = clause_continues(&expr).then_some(Open::Requires);
                        pending.requires.push((expr, line_no));
                    }
                    "invariant" => {
                        continuing = clause_continues(&expr).then_some(Open::Invariant);
                        pending.invariants.push((expr, line_no));
                    }
                    "decreases" => {
                        continuing = clause_continues(&expr).then_some(Open::Decreases);
                        pending.decreases.push((expr, line_no));
                    }
                    _ => {
                        continuing = clause_continues(&expr).then_some(Open::Ensures);
                        pending.ensures.push((expr, line_no));
                    }
                }
                has_pending = true;
                blank(&mut out, start, line.len());
                built.push_str(newline);
                continue;
            }
        }

        built.push_str(line);
        if trimmed.is_empty() {
            continue;
        }
        if has_pending {
            let lead = line.len() - line.trim_start().len();
            let mut c = std::mem::take(&mut pending);
            // A context-only block documents; it does not opt in to proofs.
            c.verify |= !c.requires.is_empty() || !c.ensures.is_empty();
            contracts.insert((start + lead) as u32, c);
            has_pending = false;
        }
        // Track `/* ... */` that stays open past this line.
        if let Some(pos) = trimmed.rfind("/*")
            && !trimmed[pos..].contains("*/")
        {
            in_block_comment = true;
        }
    }

    // Contracts at the end of the file with nothing after them: keep them so
    // the parser reports them instead of dropping them.
    if has_pending {
        contracts.insert(src.len() as u32, pending);
    }
    let source = String::from_utf8(out).expect("only ASCII bytes were replaced");
    Stripped {
        source,
        built,
        contracts,
    }
}

/// Keep `*/` inside context text from closing the generated comment.
fn comment_safe(text: &str) -> String {
    text.replace("*/", "*\\/")
}

/// Replace a line's bytes with spaces, keeping the newline.
fn blank(out: &mut [u8], start: usize, len: usize) {
    for b in &mut out[start..start + len] {
        if *b != b'\n' && *b != b'\r' {
            *b = b' ';
        }
    }
}

fn clause_continues(text: &str) -> bool {
    let mut depth = 0i32;
    // Brackets inside string literals do not count.
    let mut quote: Option<char> = None;
    let mut escaped = false;
    for ch in text.chars() {
        if let Some(q) = quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' | '`' => quote = Some(ch),
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
    }
    let t = text.trim_end();
    depth > 0
        || [
            "&&", "||", "+", "-", "*", "/", "<", ">", "=", "?", ":", ",", "!",
        ]
        .iter()
        .any(|op| t.ends_with(op))
}

impl ContractText {
    pub fn merge(&mut self, other: ContractText) {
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
            vec![("index >= 0 && index < xs.length".to_string(), 3)]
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
        assert!(s.built.starts_with("/** @context #abcd1234 Why this exists.\n * Second line, with a *\\/ inside.\n */\n\nfunction f"), "{}", s.built);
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
            vec![("i <= n && i >= 0".to_string(), 3)]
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
        assert_eq!(c.requires, vec![("a > 0 && b > 0".to_string(), 12)]);
        assert_eq!(c.ensures, vec![("result > a".to_string(), 14)]);
        assert!(c.verify);
    }
}
