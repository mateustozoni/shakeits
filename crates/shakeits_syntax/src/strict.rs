//! Strict mode: find the TypeScript holes that would make a proof meaningless.
//!
//! A proof about a function is only as good as the types and values it relies
//! on. TypeScript lets code opt out of its own type system (`any`, casts,
//! non-null assertions, `@ts-ignore`) and lets it declare values without
//! checking them (`declare`), and JavaScript lets code build new code from
//! strings (`eval`, `new Function`). Strict mode reports each of those, in the
//! whole file, not only in functions that carry a contract.
//!
//! Rules:
//! - `no-any`: an `any` type annotation.
//! - `no-cast`: an `as` cast (except `as const`) or a `<T>x` assertion.
//! - `no-non-null`: a definite assignment `!` on a field or variable, or a
//!   non-null `!` except directly on an index (`xs[i]!`) with checked bounds.
//! - `no-ts-ignore`: `@ts-ignore`, `@ts-expect-error` or `@ts-nocheck` comments.
//! - `no-eval`: `eval(...)`, `Function(...)` or `new Function(...)`.
//! - `no-declare`: a `declare` class, field, function, variable or module, whose
//!   value or shape is trusted without an implementation.

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    AccessorProperty, CallExpression, Class, Expression, Function, NewExpression,
    PropertyDefinition, TSAnyKeyword, TSAsExpression, TSExternalModuleDeclaration,
    TSGlobalDeclaration, TSNamespaceDeclaration, TSNonNullExpression, TSType, TSTypeAssertion,
    TSTypeName, VariableDeclaration, VariableDeclarator,
};
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::scope::ScopeFlags;

use crate::{Lang, LineIndex, contracts};

/// One place where the file uses a hole in TypeScript's type system.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrictFinding {
    pub line: u32,
    pub rule: &'static str,
    pub message: String,
}

/// Every strict-mode finding in `source`, in line order.
///
/// `.sts` files are read the way the checker reads them: contract lines are
/// blanked first, so line numbers match the file on disk. A file that does not
/// parse has no findings here; the syntax error is reported by the checker.
pub fn strict_findings(source: &str, lang: Lang) -> Vec<StrictFinding> {
    let stripped;
    let source = match lang {
        Lang::ShakeTs => {
            stripped = contracts::strip_native(source);
            stripped.source.as_str()
        }
        Lang::TypeScript | Lang::JavaScript => source,
    };
    let allocator = Allocator::default();
    let source_type = match lang {
        Lang::ShakeTs | Lang::TypeScript => SourceType::ts(),
        Lang::JavaScript => SourceType::mjs(),
    };
    let ret = Parser::new(&allocator, source, source_type).parse();
    if ret.fatal_error {
        return Vec::new();
    }

    let mut strict = Strict {
        lines: LineIndex::new(source),
        findings: Vec::new(),
    };
    strict.visit_program(&ret.program);
    for c in &ret.program.comments {
        let text = &source[c.span.start as usize..c.span.end as usize];
        let body = text
            .trim_start_matches("//")
            .trim_start_matches("/*")
            .trim_end_matches("*/")
            .trim_start();
        const DIRECTIVES: [&str; 3] = ["@ts-ignore", "@ts-expect-error", "@ts-nocheck"];
        if let Some(d) = DIRECTIVES.iter().find(|d| body.starts_with(**d)) {
            strict.report(
                c.span,
                "no-ts-ignore",
                format!("`{d}` turns off type checking for code the proof relies on"),
            );
        }
    }
    strict.findings.sort_by_key(|f| f.line);
    strict.findings
}

struct Strict {
    lines: LineIndex,
    findings: Vec<StrictFinding>,
}

impl Strict {
    fn definite_assignment(&mut self, span: Span) {
        self.report(
            span,
            "no-non-null",
            "definite assignment `!` skips initialization checks. Initialize the field or variable explicitly",
        );
    }

    fn report(&mut self, span: Span, rule: &'static str, message: impl Into<String>) {
        self.findings.push(StrictFinding {
            line: self.lines.line(span.start),
            rule,
            message: message.into(),
        });
    }
}

/// `as const` keeps the literal's own type: no trust is added.
fn is_const_assertion(t: &TSType) -> bool {
    match t {
        TSType::TSTypeReference(r) => {
            r.type_arguments.is_none()
                && matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name.as_str() == "const")
        }
        _ => false,
    }
}

fn is_identifier(e: &Expression, name: &str) -> bool {
    matches!(e, Expression::Identifier(id) if id.name.as_str() == name)
}

impl<'a> Visit<'a> for Strict {
    fn visit_ts_any_keyword(&mut self, it: &TSAnyKeyword) {
        self.report(
            it.span,
            "no-any",
            "`any` disables type checking: use a precise type, or `unknown` and narrow it",
        );
    }

    fn visit_ts_as_expression(&mut self, it: &TSAsExpression<'a>) {
        if !is_const_assertion(&it.type_annotation) {
            self.report(
                it.span,
                "no-cast",
                "`as` cast: the type is trusted without a check",
            );
        }
        walk::walk_ts_as_expression(self, it);
    }

    fn visit_ts_type_assertion(&mut self, it: &TSTypeAssertion<'a>) {
        self.report(
            it.span,
            "no-cast",
            "`<T>x` assertion: the type is trusted without a check",
        );
        walk::walk_ts_type_assertion(self, it);
    }

    fn visit_ts_non_null_expression(&mut self, it: &TSNonNullExpression<'a>) {
        if !matches!(it.expression, Expression::ComputedMemberExpression(_)) {
            self.report(
                it.span,
                "no-non-null",
                "non-null `!` is trusted without a check: only `xs[i]!` is allowed, because ShakeITS proves the bounds",
            );
        }
        walk::walk_ts_non_null_expression(self, it);
    }

    fn visit_call_expression(&mut self, it: &CallExpression<'a>) {
        if is_identifier(&it.callee, "eval") {
            self.report(it.span, "no-eval", "`eval` runs code the proof cannot see");
        } else if is_identifier(&it.callee, "Function") {
            self.report(
                it.span,
                "no-eval",
                "`Function(...)` runs code the proof cannot see",
            );
        }
        walk::walk_call_expression(self, it);
    }

    fn visit_new_expression(&mut self, it: &NewExpression<'a>) {
        if is_identifier(&it.callee, "Function") {
            self.report(
                it.span,
                "no-eval",
                "`new Function(...)` runs code the proof cannot see",
            );
        }
        walk::walk_new_expression(self, it);
    }

    fn visit_class(&mut self, it: &Class<'a>) {
        // In `declare class C { x: T }`, only the class carries the modifier.
        if it.declare {
            self.report(
                it.span,
                "no-declare",
                "`declare` class has no checked implementation",
            );
        }
        walk::walk_class(self, it);
    }

    fn visit_property_definition(&mut self, it: &PropertyDefinition<'a>) {
        if it.declare {
            self.report(
                it.key.span(),
                "no-declare",
                "`declare` field provides no runtime initialization",
            );
        }
        if it.definite {
            self.definite_assignment(it.key.span());
        }
        walk::walk_property_definition(self, it);
    }

    fn visit_accessor_property(&mut self, it: &AccessorProperty<'a>) {
        if it.definite {
            self.definite_assignment(it.key.span());
        }
        walk::walk_accessor_property(self, it);
    }

    fn visit_variable_declarator(&mut self, it: &VariableDeclarator<'a>) {
        if it.definite {
            self.definite_assignment(it.span);
        }
        walk::walk_variable_declarator(self, it);
    }

    fn visit_variable_declaration(&mut self, it: &VariableDeclaration<'a>) {
        if it.declare {
            self.report(
                it.span,
                "no-declare",
                "`declare` variable: its value is trusted, not computed",
            );
        }
        walk::walk_variable_declaration(self, it);
    }

    fn visit_function(&mut self, it: &Function<'a>, flags: ScopeFlags) {
        if it.declare {
            self.report(
                it.span,
                "no-declare",
                "`declare` function: its behaviour is trusted, not checked",
            );
        }
        walk::walk_function(self, it, flags);
    }

    fn visit_ts_external_module_declaration(&mut self, it: &TSExternalModuleDeclaration<'a>) {
        if it.declare {
            self.report(
                it.span,
                "no-declare",
                "`declare module`: the functions and values inside are trusted, not checked",
            );
        }
        walk::walk_ts_external_module_declaration(self, it);
    }

    fn visit_ts_namespace_declaration(&mut self, it: &TSNamespaceDeclaration<'a>) {
        if it.declare {
            self.report(
                it.span,
                "no-declare",
                "`declare namespace`: the functions and values inside are trusted, not checked",
            );
        }
        walk::walk_ts_namespace_declaration(self, it);
    }

    fn visit_ts_global_declaration(&mut self, it: &TSGlobalDeclaration<'a>) {
        if it.declare {
            self.report(
                it.span,
                "no-declare",
                "`declare global`: the values inside are trusted, not checked",
            );
        }
        walk::walk_ts_global_declaration(self, it);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rules(src: &str, lang: Lang) -> Vec<(u32, &'static str)> {
        strict_findings(src, lang)
            .into_iter()
            .map(|f| (f.line, f.rule))
            .collect()
    }

    fn ts(src: &str) -> Vec<(u32, &'static str)> {
        rules(src, Lang::TypeScript)
    }

    #[test]
    fn any_annotation() {
        assert_eq!(ts("let x: any = 1;\n"), [(1, "no-any")]);
        assert_eq!(
            ts("function f(x: Array<any>): number { return 0; }\n"),
            [(1, "no-any")]
        );
        assert!(ts("let x: unknown = 1;\nlet y: number = 2;\n").is_empty());
    }

    #[test]
    fn casts() {
        assert_eq!(ts("const n = y as number;\n"), [(1, "no-cast")]);
        assert_eq!(ts("const n = <number>y;\n"), [(1, "no-cast")]);
        assert!(ts("const xs = [1, 2] as const;\n").is_empty());
        assert!(ts("const xs = [1, 2] satisfies number[];\n").is_empty());
    }

    #[test]
    fn non_null_only_on_index() {
        assert_eq!(ts("const n = y!;\n"), [(1, "no-non-null")]);
        assert_eq!(ts("const n = xs.at(0)!;\n"), [(1, "no-non-null")]);
        assert!(ts("const n = xs[i]!;\n").is_empty());
    }

    #[test]
    fn class_fields_cannot_promise_values_without_initializing_them() {
        let src = "class Items {
  items!: string[];
  declare count: number;
  /** @ensures result === true */
  ready(): boolean { return this.items !== undefined; }
  /** @ensures result.length >= 0 */
  copy(): string[] { return this.items.slice(); }
}";
        assert_eq!(ts(src), [(2, "no-non-null"), (3, "no-declare")]);
        assert_eq!(
            ts("declare class Items { items: string[]; }"),
            [(1, "no-declare")]
        );
    }

    #[test]
    fn definite_assignment_checks_the_binding_and_still_visits_its_type() {
        let src = "class Items {
  private total!: number;
  accessor count!: number;
  readonly names!: any[];
}
let first = 1,
    next!: number;";
        assert_eq!(
            ts(src),
            [
                (2, "no-non-null"),
                (3, "no-non-null"),
                (4, "no-non-null"),
                (4, "no-any"),
                (7, "no-non-null"),
            ]
        );
    }

    #[test]
    fn optional_and_initialized_fields_still_pass_strict_mode() {
        let src = "class Items {
  title?: string;
  count = 0;
  readonly names: string[];
  constructor() { this.names = []; }
  @requires this.names.length > 0
  first(): string { return this.names[0]!; }
}";
        assert!(rules(src, Lang::ShakeTs).is_empty());
        let src = src.replace("names: string[]", "names!: string[]");
        assert_eq!(rules(&src, Lang::ShakeTs), [(4, "no-non-null")]);
    }

    #[test]
    fn ts_directive_comments() {
        assert_eq!(
            ts("// @ts-ignore\nconst a: number = 'x';\n"),
            [(1, "no-ts-ignore")]
        );
        assert_eq!(
            ts("const a = 1;\n/* @ts-expect-error */\nconst b = 2;\n"),
            [(2, "no-ts-ignore")]
        );
        assert_eq!(ts("// @ts-nocheck\n"), [(1, "no-ts-ignore")]);
        // Mentioned in prose, not a directive.
        assert!(ts("// we used to need @ts-ignore here\n").is_empty());
    }

    #[test]
    fn eval_and_function_constructor() {
        assert_eq!(ts("eval('1 + 1');\n"), [(1, "no-eval")]);
        assert_eq!(
            ts("const f = new Function('x', 'return x');\n"),
            [(1, "no-eval")]
        );
        assert_eq!(ts("const f = Function('return 1');\n"), [(1, "no-eval")]);
        assert!(ts("const e = evaluate(1);\nconst f = new Set();\n").is_empty());
    }

    #[test]
    fn declare_is_trusted() {
        assert_eq!(
            ts("declare function f(x: number): number;\n"),
            [(1, "no-declare")]
        );
        assert_eq!(ts("declare const limit: number;\n"), [(1, "no-declare")]);
        assert_eq!(
            ts("declare module 'lib' {\n  export function g(): number;\n}\n"),
            [(1, "no-declare")]
        );
        // An overload with an implementation is ordinary code.
        assert!(
            ts("function f(x: number): number;\nfunction f(x: number) { return x; }\n").is_empty()
        );
    }

    #[test]
    fn lines_are_one_based_and_sorted() {
        let src = "const a = 1;\nconst b = c as number;\nconst d: any = 2;\n";
        assert_eq!(ts(src), [(2, "no-cast"), (3, "no-any")]);
    }

    #[test]
    fn contract_lines_are_blanked_in_sts() {
        let src = "@requires xs.length > 0\n@ensures result === xs[0]\nexport function first(xs: number[]): number {\n  return xs[0]!;\n}\n";
        assert!(rules(src, Lang::ShakeTs).is_empty());
        let bad = format!(
            "@requires true\n{}",
            "export function f(x: number): number {\n  return x as number;\n}\n"
        );
        assert_eq!(rules(&bad, Lang::ShakeTs), [(3, "no-cast")]);
    }

    #[test]
    fn javascript_eval() {
        let f = strict_findings(
            "export function f(s) {\n  return eval(s);\n}\n",
            Lang::JavaScript,
        );
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].rule, "no-eval");
        assert_eq!(f[0].line, 2);
    }

    #[test]
    fn unparseable_source_has_no_findings() {
        assert!(ts("function (((\n").is_empty());
    }
}
