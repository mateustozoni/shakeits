//! Same-line JSDoc tags. Only split at a whitespace-delimited tag, and
//! keep each fragment on its original source line.

use oxc_allocator::Allocator;
use oxc_ast::ast::Expression;
use oxc_parser::Parser;
use oxc_span::SourceType;

fn tag(line: &str) -> Option<(&str, &str)> {
    let rest = line.strip_prefix('@')?;
    let (name, text) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
    Some((name, text.trim()))
}

fn clause(name: &str) -> bool {
    matches!(
        name,
        "requires" | "pre" | "ensures" | "post" | "invariant" | "decreases"
    )
}

fn type_tag(name: &str, text: &str) -> bool {
    matches!(name, "param" | "arg" | "argument" | "returns" | "return") && text.starts_with('{')
}

// The closing parenthesis is intentional. If we are in a string, template,
// regex or trailing // comment, the preceding text cannot close this group.
fn complete(expr: &str) -> bool {
    let allocator = Allocator::default();
    let grouped = format!("({expr})");
    Parser::new(&allocator, &grouped, SourceType::ts())
        .parse_expression()
        .is_ok()
}

// A mention in prose ("see @requires for details") isn't an opt-in. Allow
// a trailing predicate, but leave a bare word ambiguous in running text.
fn after_prose(before: &str, name: &str, expr: &str) -> bool {
    let boundary = before.ends_with(['.', ':', ';']);
    if name == "verify" {
        return boundary && expr.is_empty();
    }
    if !clause(name) || expr.is_empty() {
        return false;
    }
    // Peel off complete trailing clauses from the right. Splitting on
    // the first @ would also split inline code and quoted examples.
    let mut rest = expr;
    for (at, _) in expr.rmatch_indices('@') {
        if !expr[..at].ends_with(char::is_whitespace) {
            continue;
        }
        let (next, text) = tag(&rest[at..]).unwrap();
        let valid = (clause(next) && predicate(text, true))
            || (type_tag(next, text) && super::jsdoc_type(text).is_some())
            || (next == "verify" && text.is_empty());
        if !valid {
            break;
        }
        rest = rest[..at].trim_end();
    }
    predicate(rest, boundary)
}

fn predicate(expr: &str, boundary: bool) -> bool {
    let allocator = Allocator::default();
    match Parser::new(&allocator, expr, SourceType::ts()).parse_expression() {
        Ok(Expression::Identifier(id)) => boundary || id.name == "result",
        Ok(Expression::NumericLiteral(_)) => boundary,
        Ok(
            Expression::BooleanLiteral(_)
            | Expression::UnaryExpression(_)
            | Expression::BinaryExpression(_)
            | Expression::LogicalExpression(_)
            | Expression::ConditionalExpression(_)
            | Expression::ParenthesizedExpression(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
            | Expression::CallExpression(_),
        ) => true,
        _ => false,
    }
}

fn boundary(before: &str, name: &str, expr: &str) -> bool {
    let is_contract = clause(name) || name == "verify";
    if !is_contract && !type_tag(name, expr) {
        return false;
    }
    match tag(before) {
        Some(("context" | "example", _)) => return false,
        Some(("verify", "")) => return true,
        Some((previous, text)) if clause(previous) => return complete(text),
        Some(("param" | "arg" | "argument", text)) => {
            // A complete parameter with no description ends at its name.
            let rest = super::jsdoc_type(text).map(|(_, rest)| rest);
            if text.starts_with('{') && rest.is_none() {
                return false;
            }
            if rest.as_deref().unwrap_or(text).split_whitespace().count() == 1 {
                return true;
            }
        }
        Some(("returns" | "return" | "type", text)) if text.starts_with('{') => {
            let Some((_, rest)) = super::jsdoc_type(text) else {
                return false;
            };
            if rest.is_empty() {
                return true;
            }
        }
        _ => {}
    }
    after_prose(before, name, expr)
}

pub(super) fn fragments(line: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    for (offset, _) in line.match_indices('@') {
        if !line[..offset].ends_with(char::is_whitespace) {
            continue;
        }
        let before = line[start..offset].trim_end();
        let (name, expr) = tag(&line[offset..]).unwrap();
        if boundary(before, name, expr) {
            out.push(before);
            start = offset;
        }
    }
    out.push(&line[start..]);
    out
}
