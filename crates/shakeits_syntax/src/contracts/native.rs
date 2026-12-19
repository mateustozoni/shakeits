//! Native annotations in a TypeScript token stream.
//!
//! Make a temporary, byte-aligned copy in which `@requires x > 0` looks
//! like `a=        x > 0`. No delimiters change. Inside a comment, string,
//! regexp or template chunk that spelling remains just text. Everywhere
//! else oxc gives us both the token at the candidate offset and the full
//! expression statement span, including any continuation lines. Only those
//! spans are removed from the *original* file. The temporary code never runs.

use std::collections::HashMap;

use oxc_allocator::Allocator;
use oxc_ast::ast::{ClassElement, Statement};
use oxc_ast_visit::{Visit, walk};
use oxc_parser::{Kind, Parser, Token, config::TokensParserConfig};
use oxc_span::{GetSpan, SourceType};

use super::{CONTEXT_END, ContextText, ContractText, Stripped};
use crate::{LineIndex, ir::LowerError, top_level_class, top_level_function};

struct Tag<'s> {
    start: u32,
    line: u32,
    name: &'s str,
    context: Option<(ContextText, usize, String)>,
}

fn error(line: u32, message: impl Into<String>) -> LowerError {
    LowerError {
        line,
        message: message.into(),
    }
}

/// Find line-initial annotations and attach each to the following declaration
/// or loop. Invalid input keeps its original bytes in both output strings.
pub fn strip_native(src: &str) -> Stripped {
    let errors = match extract(src) {
        Ok(Some(stripped)) => return stripped,
        Err(e) => vec![e],
        Ok(None) => vec![],
    };
    Stripped {
        source: src.to_owned(),
        built: src.to_owned(),
        errors,
        ..Default::default()
    }
}

fn blank(text: &str) -> String {
    text.bytes()
        .map(|b| match b {
            b'\r' | b'\n' => b as char,
            _ => ' ',
        })
        .collect()
}

fn candidates<'s>(src: &'s str, probe: &mut String) -> Result<Vec<Tag<'s>>, LowerError> {
    let mut tags = Vec::new();
    let mut offset = 0;
    let mut prefix = 0;
    let mut lines = src.split_inclusive('\n').enumerate();
    while let Some((i, raw)) = lines.next() {
        offset += raw.len();
        let trimmed = raw.trim_start_matches(|c: char| c.is_whitespace() || c == '\u{feff}');
        let Some(rest) = trimmed.strip_prefix('@') else {
            continue;
        };
        let (name, arg) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
        let closes_context = CONTEXT_END.contains(&trimmed.trim_end());
        if !closes_context
            && !matches!(
                name,
                "requires"
                    | "pre"
                    | "ensures"
                    | "post"
                    | "invariant"
                    | "decreases"
                    | "verify"
                    | "context"
            )
        {
            continue;
        }
        let start = offset - trimmed.len();
        let line = i as u32 + 1;
        let flag = closes_context || matches!(name, "verify" | "context");

        // Free prose is the one part oxc cannot lex as TypeScript. Before
        // masking it, require a complete top-level prefix. Advance past each accepted
        // prefix so a file full of contexts need not be reparsed from byte 0.
        let arg = arg.trim();
        let decorator = arg.is_empty() || arg.starts_with(['(', '.', '/']);
        if name == "context" || closes_context {
            let allocator = Allocator::default();
            let parsed = Parser::new(&allocator, &probe[prefix..start], SourceType::ts()).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            prefix = start;
        }
        if decorator && name != "invariant" && class_follows(&src[offset..]) {
            continue;
        }
        let mut tag = Tag {
            start: start as u32,
            line,
            name,
            context: None,
        };
        if name == "context" {
            let mut c = ContextText::start(arg, line);
            let mut built = format!("/** {}", trimmed.replace("*/", "*\\/"));
            loop {
                let Some((_, raw)) = lines.next() else {
                    return Err(error(
                        line,
                        "unterminated `@context` block: expected `@end`",
                    ));
                };
                offset += raw.len();
                let indent = &raw[..raw.len() - raw.trim_start().len()];
                let nl = &raw[raw.trim_end_matches(['\n', '\r']).len()..];
                let t = raw.trim();
                if CONTEXT_END.contains(&t) {
                    built.push_str(&format!("{indent} */{nl}"));
                    break;
                }
                if t.split_whitespace().next() == Some("@context") {
                    return Err(error(line, "missing `@end` before the next `@context`"));
                }
                c.push_line(t);
                if !t.is_empty() {
                    built.push_str(&format!("{indent} * {}", t.replace("*/", "*\\/")));
                }
                built.push_str(nl);
            }
            tag.context = Some((c, offset, built));
            probe.replace_range(start..offset, &blank(&src[start..offset]));
        }
        let marker = if flag { "a=0" } else { "a=" };
        let end = start + 1 + name.len();
        probe.replace_range(start..end, &format!("{marker:width$}", width = end - start));
        tags.push(tag);
    }
    Ok(tags)
}

fn class_follows(src: &str) -> bool {
    let mut words = src
        .lines()
        .map(str::trim)
        .skip_while(|s| {
            s.starts_with('@') || s.starts_with("//") || s.starts_with("/*") || s.starts_with('*')
        })
        .flat_map(str::split_whitespace);
    matches!(
        words.find(|w| !matches!(*w, "export" | "default" | "abstract" | "declare")),
        Some("class")
    )
}

#[derive(Clone, Copy, PartialEq)]
enum Target {
    Function,
    Method,
    Class,
    Loop,
}

#[derive(Default)]
struct Statements {
    expressions: HashMap<u32, u32>,
    targets: HashMap<u32, Target>,
}

impl<'a> Visit<'a> for Statements {
    fn visit_statement(&mut self, stmt: &Statement<'a>) {
        match stmt {
            Statement::ExpressionStatement(e) => {
                self.expressions
                    .insert(e.span.start, e.expression.span().end);
            }
            Statement::ForStatement(_) | Statement::WhileStatement(_) => {
                self.targets.insert(stmt.span().start, Target::Loop);
            }
            _ => {}
        }
        walk::walk_statement(self, stmt);
    }
}

fn extract(src: &str) -> Result<Option<Stripped>, LowerError> {
    if !src.contains('@') {
        return Ok(None);
    }
    let mut probe = src.to_owned();
    let tags = candidates(src, &mut probe)?;
    if tags.is_empty() {
        return Ok(None);
    }
    let mut allocator = Allocator::default();
    let mut unbraced = tags
        .iter()
        .filter(|t| matches!(t.name, "invariant" | "decreases"))
        .count();
    let parsed = loop {
        let parsed = Parser::new(&allocator, &probe, SourceType::ts())
            .with_config(TokensParserConfig)
            .parse();
        let Some(d) = parsed.diagnostics.first() else {
            break parsed;
        };
        let at = d.labels.first().map_or(0, |l| l.offset());
        // In `if (p) @invariant ... while (...) {} else ...`, the temporary
        // statement occupies the then-arm, leaving a dangling else. Separate
        // the arms only in this probe. Both consumers parse the real control
        // flow again with the annotations removed.
        let keyword = at as usize..at as usize + 4;
        if unbraced > 0 && probe.get(keyword.clone()) == Some("else") {
            unbraced -= 1;
            probe.replace_range(keyword, ";   ");
            allocator.reset();
            continue;
        }
        let line = LineIndex::new(src).line(at);
        return Err(error(line, format!("syntax error: {d}")));
    };

    let mut statements = Statements::default();
    statements.visit_program(&parsed.program);
    for stmt in &parsed.program.body {
        if top_level_function(stmt).is_some() {
            statements
                .targets
                .insert(stmt.span().start, Target::Function);
        }
        if let Some(class) = top_level_class(stmt) {
            statements.targets.insert(stmt.span().start, Target::Class);
            for element in &class.body.body {
                match element {
                    ClassElement::MethodDefinition(m) => {
                        statements.targets.insert(m.span.start, Target::Method);
                    }
                    // In a class, the same temporary assignment parses as a
                    // field initializer. It is removed only at a tag offset.
                    ClassElement::PropertyDefinition(p) => {
                        if let Some(value) = &p.value {
                            statements
                                .expressions
                                .insert(p.span.start, value.span().end);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut pending = ContractText::default();
    let mut out = Stripped::default();
    let mut copied = 0;
    let tokens = &parsed.tokens;
    let mut tags = tags
        .into_iter()
        .filter_map(|tag| {
            // A lookalike inside a comment or literal has no token of its own.
            let i = tokens.binary_search_by_key(&tag.start, Token::start).ok()?;
            Some((tag, i))
        })
        .peekable();
    while let Some((tag, first)) = tags.next() {
        let Some(&end) = statements.expressions.get(&tag.start) else {
            return Err(error(
                tag.line,
                format!("`@{}` must start a separate contract clause", tag.name),
            ));
        };
        let next = tokens.partition_point(|token| token.start() < end);
        let target = tokens.get(next).map_or(src.len() as u32, Token::start);
        if tags.peek().is_some_and(|(t, _)| t.start < end) {
            return Err(error(
                tag.line,
                format!("unfinished `@{}` clause", tag.name),
            ));
        }
        if tag.context.is_some() && end != tag.start + 3 {
            return Err(error(
                tag.line,
                "unexpected code following `@context` block",
            ));
        }
        let start = tag.start as usize;
        out.source.push_str(&src[copied..start]);
        out.built.push_str(&src[copied..start]);
        pending.native_line.get_or_insert(tag.line);
        if let Some((ctx, end, built)) = tag.context {
            if pending.context.replace(ctx).is_some() {
                return Err(error(
                    tag.line,
                    "a function takes at most one `@context` block",
                ));
            }
            copied = end;
            out.built.push_str(&built);
            out.source.push_str(&blank(&src[start..copied]));
        } else {
            copied = tag.record(&mut pending, src, end as usize, &tokens[first..next])?;
            let spaces = blank(&src[start..copied]);
            out.source.push_str(&spaces);
            out.built.push_str(&spaces);
        }
        if tags.peek().is_some_and(|(t, _)| t.start == target) {
            continue;
        }
        check_attachment(&pending, statements.targets.get(&target).copied())?;
        out.contracts.insert(target, std::mem::take(&mut pending));
    }
    out.source.push_str(&src[copied..]);
    out.built.push_str(&src[copied..]);
    Ok(Some(out))
}

impl Tag<'_> {
    /// Add one clause and return the end of its spelling in the original source.
    fn record(
        &self,
        pending: &mut ContractText,
        src: &str,
        end: usize,
        tokens: &[Token],
    ) -> Result<usize, LowerError> {
        let line = self.line;
        let tag_end = self.start as usize + 1 + self.name.len();
        let list = match self.name {
            "verify" => {
                if end != self.start as usize + "a=0".len() {
                    return Err(error(line, "`@verify` does not take an expression"));
                }
                pending.verify = true;
                return Ok(tag_end);
            }
            "requires" | "pre" => &mut pending.requires,
            "ensures" | "post" => &mut pending.ensures,
            "invariant" => &mut pending.invariants,
            "decreases" => &mut pending.decreases,
            _ => return Err(error(line, "unexpected `@end` without a `@context` block")),
        };
        // A named function or class may also be a TS operand. Never let
        // an unfinished clause consume the following declaration.
        if tokens.windows(2).any(|pair| {
            let (prev, t) = (&pair[0], &pair[1]);
            matches!(t.kind(), Kind::Function | Kind::Class)
                && (t.is_on_new_line() || (prev.kind() == Kind::Async && prev.is_on_new_line()))
        }) {
            return Err(error(
                line,
                format!("unfinished `@{}` clause before declaration", self.name),
            ));
        }
        let expr = src[tag_end..end].trim();
        let alloc = Allocator::default();
        if let Err(d) = Parser::new(&alloc, expr, SourceType::ts()).parse_expression() {
            return Err(error(
                line,
                format!("cannot parse contract `@{}`: {}", self.name, d[0]),
            ));
        }
        list.push((expr.to_owned(), line));
        pending.verify |= matches!(self.name, "requires" | "pre" | "ensures" | "post");
        Ok(end)
    }
}

fn check_attachment(block: &ContractText, target: Option<Target>) -> Result<(), LowerError> {
    let line = block.native_line.expect("nonempty native block");
    if block.context.is_some() && target != Some(Target::Function) {
        return Err(error(line, "`@context` must precede a top-level function"));
    }
    if block.verify && !matches!(target, Some(Target::Function | Target::Method)) {
        return Err(error(
            line,
            "contract is not followed by a top-level function declaration, single `const` arrow or class method",
        ));
    }
    if !matches!(target, Some(Target::Loop | Target::Class))
        && let Some((_, line)) = block.invariants.first()
    {
        return Err(error(
            *line,
            "`@invariant` must be directly above a class, `while` or `for` loop",
        ));
    }
    if !block.decreases.is_empty() && !matches!(target, Some(Target::Loop | Target::Function)) {
        return Err(error(
            line,
            "`@decreases` must be directly above a function or loop",
        ));
    }
    if block.decreases.len() > 1 {
        return Err(error(
            block.decreases[1].1,
            "at most one `@decreases` measure is allowed",
        ));
    }
    Ok(())
}
