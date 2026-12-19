//! ShakeITS front end.
//!
//! Parses a `.sts`, `.ts` or `.js` file with [oxc](https://oxc.rs), finds top-level
//! function declarations, reads their JSDoc contracts and lowers the
//! verifiable subset into [`ir`].
//!
//! Contracts are ShakeITS's own syntax, written above the function:
//!
//! ```text
//! @requires Number.isInteger(i) && 0 <= i && i < xs.length
//! @ensures result === xs[i]
//! export function get(xs: number[], i: number): number {
//!   return xs[i];
//! }
//! ```
//!
//! In plain `.ts` and `.js` files the same tags go inside a `/** ... */`
//! doc comment, so the file stays valid and runs unchanged.

pub mod contracts;
pub mod ir;
mod lower;

use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, Statement};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use ir::{LowerError, Module};

/// Which flavour of source file this is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang {
    /// `.sts`, the ShakeITS dialect: TypeScript plus contracts as syntax
    /// (`@requires` / `@ensures` lines above the function). Doc-comment
    /// contracts are accepted too. `shakeits build` turns it into `.ts`.
    ShakeTs,
    /// Plain `.ts`: types from annotations, contracts only in doc comments,
    /// so the file stays valid TypeScript (gradual adoption).
    TypeScript,
    /// JavaScript: types from JSDoc `@param {T}` / `@returns {T}`; contracts
    /// only in doc comments, so the file stays runnable as is.
    JavaScript,
}

impl Lang {
    /// Pick from a file name: `.sts` is the dialect, `.js`/`.mjs`/`.cjs` are
    /// JavaScript, anything else is TypeScript.
    pub fn from_path(path: &str) -> Lang {
        if path.ends_with(".sts") {
            Lang::ShakeTs
        } else if [".js", ".mjs", ".cjs"].iter().any(|e| path.ends_with(e)) {
            Lang::JavaScript
        } else {
            Lang::TypeScript
        }
    }
}

/// Parse `.sts` `source` and lower it to a [`Module`].
pub fn parse_module(source: &str) -> Module {
    parse_module_as(source, Lang::ShakeTs)
}

/// Parse `source` as `lang` and lower it to a [`Module`].
pub fn parse_module_as(source: &str, lang: Lang) -> Module {
    let stripped = match lang {
        Lang::ShakeTs => contracts::strip_native(source),
        Lang::TypeScript | Lang::JavaScript => contracts::Stripped {
            source: source.to_string(),
            ..Default::default()
        },
    };
    let mut native = stripped.contracts;
    let source = stripped.source.as_str();
    let allocator = Allocator::default();
    let source_type = match lang {
        Lang::ShakeTs | Lang::TypeScript => SourceType::ts(),
        Lang::JavaScript => SourceType::mjs(),
    };
    let ret = Parser::new(&allocator, source, source_type).parse();
    let lines = LineIndex::new(source);

    let mut module = Module::default();
    for err in &ret.diagnostics {
        let line = err
            .labels
            .first()
            .map(|l| lines.line(l.offset()))
            .unwrap_or(1);
        module.errors.push(LowerError {
            message: format!("syntax error: {err}"),
            line,
        });
    }
    if ret.fatal_error {
        return module;
    }

    for stmt in &ret.program.body {
        let func = match stmt {
            Statement::FunctionDeclaration(f) => f,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => f,
                _ => continue,
            },
            _ => continue,
        };
        let doc = contracts::doc_comment_before(source, &ret.program.comments, stmt.span().start);
        let mut contract = doc
            .map(|(text, start)| contracts::parse_tags(text, lines.line(start)))
            .unwrap_or_default();
        if let Some(c) = native.remove(&stmt.span().start) {
            contract.merge(c);
        }
        match lower::lower_function(func, &contract, &lines) {
            Ok(f) => module.functions.push(f),
            Err(e) => module.errors.push(e),
        }
    }
    for (offset, c) in native {
        let line = c
            .requires
            .iter()
            .chain(&c.ensures)
            .map(|(_, l)| *l)
            .min()
            .unwrap_or_else(|| lines.line(offset));
        module.errors.push(LowerError {
            message: "contract is not followed by a top-level function declaration".into(),
            line,
        });
    }
    module
}

/// `.sts` → `.ts`: the source with ShakeITS contract lines blanked out, so
/// line numbers and offsets stay the same (no source map needed).
pub fn build(source: &str) -> String {
    contracts::strip_native(source).source
}

/// Byte offset → 1-based line number.
pub(crate) struct LineIndex {
    pub(crate) starts: Vec<u32>,
}

impl LineIndex {
    fn new(src: &str) -> Self {
        let mut starts = vec![0];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i as u32 + 1);
            }
        }
        Self { starts }
    }

    pub(crate) fn line(&self, offset: u32) -> u32 {
        match self.starts.binary_search(&offset) {
            Ok(i) => i as u32 + 1,
            Err(i) => i as u32,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lowers_contracted_function() {
        let m = parse_module(
            "/**\n * @requires x >= 0\n * @ensures result >= x\n */\nexport function inc(x: number): number {\n  return x + 1;\n}\n",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let f = &m.functions[0];
        assert_eq!(f.name, "inc");
        assert!(f.verify);
        assert_eq!(f.requires.len(), 1);
        assert_eq!(f.ensures.len(), 1);
        assert_eq!(f.requires[0].line, 2);
        assert!(f.body.is_ok());
    }

    #[test]
    fn native_syntax() {
        let m = parse_module(
            "@requires index >= 0 && index < xs.length\n@ensures result === xs[index]\nexport function get(xs: number[], index: number): number {\n  return xs[index];\n}\n",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let f = &m.functions[0];
        assert_eq!((f.requires.len(), f.ensures.len(), f.line), (1, 1, 3));
    }

    #[test]
    fn javascript_with_jsdoc() {
        let m = parse_module_as(
            "/**\n * @param {number[]} xs\n * @param {number} i\n * @returns {number}\n * @requires Number.isInteger(i) && i >= 0 && i < xs.length\n * @ensures result === xs[i]\n */\nexport function get(xs, i) {\n  return xs[i];\n}\n",
            Lang::JavaScript,
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let f = &m.functions[0];
        assert_eq!(
            f.params,
            vec![
                ("xs".to_string(), ir::Ty::NumberArray),
                ("i".to_string(), ir::Ty::Number)
            ]
        );
        assert!(f.verify && f.body.is_ok());
    }

    #[test]
    fn plain_ts_ignores_native_syntax_lines() {
        // In .ts the `@requires` line is not ours: it reaches the TS parser.
        let m = parse_module_as(
            "@requires x > 0\nfunction f(x: number): number { return x; }\n",
            Lang::TypeScript,
        );
        assert!(!m.errors.is_empty());
    }

    #[test]
    fn readonly_array_and_non_null_index() {
        let m = parse_module_as(
            "/** @requires Number.isInteger(i) && i >= 0 && i < xs.length */\nfunction f(xs: readonly number[], i: number): number { return xs[i]!; }\n",
            Lang::TypeScript,
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert!(m.functions[0].body.is_ok());
    }

    #[test]
    fn lang_from_path() {
        assert_eq!(Lang::from_path("a.sts"), Lang::ShakeTs);
        assert_eq!(Lang::from_path("a.ts"), Lang::TypeScript);
        assert_eq!(Lang::from_path("a.mjs"), Lang::JavaScript);
    }

    #[test]
    fn dangling_contract_is_an_error() {
        let m = parse_module("@requires x > 0\nconst y = 1;\n");
        assert_eq!(m.errors.len(), 1);
    }

    #[test]
    fn unsupported_body_is_reported_not_fatal() {
        let m = parse_module("/** @verify */\nfunction f(x: number): number { while (true) {} }\n");
        assert!(m.functions[0].body.is_err());
    }

    #[test]
    fn plain_functions_are_not_opted_in() {
        let m = parse_module("function f(x: number): number { return x; }\n");
        assert!(!m.functions[0].verify);
    }
}
