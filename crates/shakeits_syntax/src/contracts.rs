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

#[derive(Clone, Debug, Default)]
pub struct ContractText {
    pub requires: Vec<(String, u32)>,
    pub ensures: Vec<(String, u32)>,
    pub verify: bool,
    /// JSDoc `@param {type} name` (used for `.js` files, which have no annotations).
    pub param_types: Vec<(String, String)>,
    /// JSDoc `@returns {type}`.
    pub return_type: Option<String>,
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
    // Which list the current (possibly multi-line) tag belongs to.
    let mut current: Option<bool> = None; // Some(true) = requires, Some(false) = ensures
    for (i, raw) in body.lines().enumerate() {
        let line_no = first_line + i as u32;
        let line = raw.trim().trim_start_matches('*').trim();
        if let Some(rest) = line.strip_prefix('@') {
            let (tag, expr) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
            current = match tag {
                "requires" | "pre" => {
                    out.requires.push((expr.trim().to_string(), line_no));
                    Some(true)
                }
                "ensures" | "post" => {
                    out.ensures.push((expr.trim().to_string(), line_no));
                    Some(false)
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
        } else if !line.is_empty() {
            let target = match current {
                Some(true) => out.requires.last_mut(),
                Some(false) => out.ensures.last_mut(),
                None => None,
            };
            if let Some((text, _)) = target {
                text.push(' ');
                text.push_str(line);
            }
        }
    }
    out.verify |= !out.requires.is_empty() || !out.ensures.is_empty();
    out
}

/// `{number} x - doc` → ("number", "x - doc")
fn jsdoc_type(text: &str) -> Option<(String, String)> {
    let rest = text.trim().strip_prefix('{')?;
    let (ty, after) = rest.split_once('}')?;
    Some((ty.trim().to_string(), after.trim().to_string()))
}

/// Result of [`strip_native`].
#[derive(Debug, Default)]
pub struct Stripped {
    /// The source with every contract line replaced by spaces.
    pub source: String,
    /// Contracts keyed by the byte offset of the declaration they precede.
    pub contracts: HashMap<u32, ContractText>,
}

const TAGS: [&str; 5] = ["requires", "ensures", "pre", "post", "verify"];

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
    let mut contracts = HashMap::new();
    let mut pending = ContractText::default();
    let mut has_pending = false;
    let mut in_block_comment = false;
    // Which list a continuing clause belongs to, while it continues.
    let mut continuing: Option<bool> = None;

    let mut offset = 0usize;
    for (i, line) in src.split_inclusive('\n').enumerate() {
        let line_no = i as u32 + 1;
        let start = offset;
        offset += line.len();
        let trimmed = line.trim();

        if in_block_comment {
            if trimmed.contains("*/") {
                in_block_comment = false;
            }
            continue;
        }

        if let Some(is_requires) = continuing {
            let list = if is_requires {
                &mut pending.requires
            } else {
                &mut pending.ensures
            };
            let (text, _) = list.last_mut().expect("continuing clause exists");
            text.push(' ');
            text.push_str(trimmed);
            if !clause_continues(text) {
                continuing = None;
            }
            blank(&mut out, start, line.len());
            continue;
        }

        if let Some(rest) = trimmed.strip_prefix('@') {
            let (tag, expr) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
            if TAGS.contains(&tag) {
                let expr = expr.trim().to_string();
                match tag {
                    "verify" => pending.verify = true,
                    "requires" | "pre" => {
                        continuing = clause_continues(&expr).then_some(true);
                        pending.requires.push((expr, line_no));
                    }
                    _ => {
                        continuing = clause_continues(&expr).then_some(false);
                        pending.ensures.push((expr, line_no));
                    }
                }
                has_pending = true;
                blank(&mut out, start, line.len());
                continue;
            }
        }

        if trimmed.is_empty() {
            continue;
        }
        if has_pending {
            let lead = line.len() - line.trim_start().len();
            let mut c = std::mem::take(&mut pending);
            c.verify = true;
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

    let source = String::from_utf8(out).expect("only ASCII bytes were replaced");
    Stripped { source, contracts }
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
    for ch in text.chars() {
        match ch {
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
        self.verify |= other.verify;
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
