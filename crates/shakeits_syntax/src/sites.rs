//! Contract sites: the raw source text of every `@requires` / `@ensures`
//! clause together with the text of the function signature it belongs to.
//!
//! The IR in [`crate::ir`] only keeps functions ShakeITS can lower. A type
//! checker needs the opposite: every contract, whatever the body looks like,
//! with the parameter list and return type exactly as written. That is what
//! [`contract_sites`] returns.

use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, Function, Statement};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use crate::{Lang, contracts};

/// A function with contracts, as source text.
#[derive(Clone, Debug)]
pub struct ContractSite {
    pub name: String,
    /// `<T extends X>` as written, or empty.
    pub type_params: String,
    /// The parameter list as written, without the parentheses.
    pub params: String,
    /// The return type annotation as written, if any.
    pub ret: Option<String>,
    /// `(clause text, 1-based line of the clause)`.
    pub requires: Vec<(String, u32)>,
    pub ensures: Vec<(String, u32)>,
}

/// Result of [`contract_sites`].
#[derive(Clone, Debug, Default)]
pub struct Sites {
    /// The source as TypeScript: `.sts` contract lines are blanked out (same
    /// offsets and lines), anything else is unchanged.
    pub ts_source: String,
    pub sites: Vec<ContractSite>,
}

fn slice(source: &str, span: oxc_span::Span) -> &str {
    &source[span.start as usize..span.end as usize]
}

fn line_of(source: &str, offset: u32) -> u32 {
    source.as_bytes()[..offset as usize]
        .iter()
        .filter(|b| **b == b'\n')
        .count() as u32
        + 1
}

fn site(source: &str, func: &Function, c: contracts::ContractText) -> Option<ContractSite> {
    if c.requires.is_empty() && c.ensures.is_empty() {
        return None;
    }
    let params = slice(source, func.params.span).trim();
    let params = params
        .strip_prefix('(')
        .and_then(|p| p.strip_suffix(')'))
        .unwrap_or(params);
    Some(ContractSite {
        name: func.id.as_ref().map(|i| i.name.to_string())?,
        type_params: func
            .type_parameters
            .as_ref()
            .map(|t| slice(source, t.span).to_string())
            .unwrap_or_default(),
        params: params.to_string(),
        ret: func
            .return_type
            .as_ref()
            .map(|r| slice(source, r.type_annotation.span()).to_string()),
        requires: c.requires,
        ensures: c.ensures,
    })
}

/// Find every top-level function that has `@requires` / `@ensures` clauses.
pub fn contract_sites(source: &str, lang: Lang) -> Sites {
    let stripped = match lang {
        Lang::ShakeTs => contracts::strip_native(source),
        _ => contracts::Stripped {
            source: source.to_string(),
            ..Default::default()
        },
    };
    let mut native = stripped.contracts;
    let src = stripped.source.as_str();
    let allocator = Allocator::default();
    let source_type = match lang {
        Lang::JavaScript => SourceType::mjs(),
        _ => SourceType::ts(),
    };
    let ret = Parser::new(&allocator, src, source_type).parse();
    let mut sites = Vec::new();
    if !ret.fatal_error {
        for stmt in &ret.program.body {
            let func = match stmt {
                Statement::FunctionDeclaration(f) => f,
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::FunctionDeclaration(f) => f,
                    _ => continue,
                },
                _ => continue,
            };
            let start = stmt.span().start;
            let mut c = contracts::doc_comment_before(src, &ret.program.comments, start)
                .map(|(text, at)| contracts::parse_tags(text, line_of(src, at)))
                .unwrap_or_default();
            if let Some(n) = native.remove(&start) {
                c.merge(n);
            }
            sites.extend(site(src, func, c));
        }
    }
    Sites {
        ts_source: stripped.source,
        sites,
    }
}
