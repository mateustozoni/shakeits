//! ShakeITS front end.
//!
//! Parses a `.sts`, `.ts` or `.js` file with [oxc](https://oxc.rs), finds top-level
//! function declarations and single `const` arrows, reads their contracts and lowers the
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

mod body;
pub mod compiler;
pub mod contracts;
mod ctxwrite;
pub mod ir;
mod lower;
mod names;
pub mod prompts;
pub mod signatures;
pub mod sites;
pub mod strict;
pub mod typecheck;

use std::cell::RefCell;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Class, Declaration, ExportDefaultDeclarationKind, Statement, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

pub use ctxwrite::{clean_context_text, write_contexts};
use ir::{LowerError, Module};
use sites::Callable;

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

/// Entry points shared by native attachment and lowering.
fn top_level_function<'a>(stmt: &'a Statement<'a>) -> Option<Callable<'a>> {
    let decl = match stmt {
        Statement::ExportDeclaration(e) => &e.declaration,
        Statement::ExportDefaultDeclaration(e) => {
            return match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) if f.id.is_some() => {
                    Some(Callable::function(f))
                }
                _ => None,
            };
        }
        other => other.as_declaration()?,
    };
    match decl {
        Declaration::FunctionDeclaration(f) => Some(Callable::function(f)),
        Declaration::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => {
            Callable::binding(v).filter(|f| f.arrow)
        }
        _ => None,
    }
}

fn top_level_class<'a>(stmt: &'a Statement<'a>) -> Option<&'a Class<'a>> {
    match stmt {
        Statement::ClassDeclaration(c) => Some(c),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::ClassDeclaration(c) => Some(c),
            _ => None,
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(c) if c.id.is_some() => Some(c),
            _ => None,
        },
        _ => None,
    }
}

/// Parse `source` as `lang` and lower it to a [`Module`].
pub fn parse_module_as(source: &str, lang: Lang) -> Module {
    parse_source(source, lang, None).unwrap_or_else(|errors| Module {
        errors,
        ..Default::default()
    })
}

/// Lower a checked source buffer using its compiler-resolved signatures.
/// Callers must check the file identity and its byte fingerprint first.
pub fn parse_typed(source: &str, lang: Lang, signatures: &signatures::Signatures) -> Module {
    parse_source(source, lang, Some(signatures)).unwrap_or_else(|errors| Module {
        errors,
        ..Default::default()
    })
}

/// Contexts can describe functions outside the proof subset. Refuse a
/// broken file, but keep docs when only individual functions fail lowering.
pub fn parse_for_context(source: &str, lang: Lang) -> Result<Module, LowerError> {
    parse_source(source, lang, None).map_err(|mut errors| errors.remove(0))
}

fn parse_source(
    source: &str,
    lang: Lang,
    signatures: Option<&signatures::Signatures>,
) -> Result<Module, Vec<LowerError>> {
    let stripped = match lang {
        Lang::ShakeTs => contracts::strip_native(source),
        Lang::TypeScript | Lang::JavaScript => contracts::Stripped {
            source: source.to_string(),
            ..Default::default()
        },
    };
    if !stripped.errors.is_empty() {
        return Err(stripped.errors);
    }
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
    if !module.errors.is_empty() {
        return Err(module.errors);
    }

    let references = signatures.and_then(|s| s.references.as_ref());
    let mut types = lower::TypeEnv {
        defs: Default::default(),
        names: names::Bindings::collect(&ret.program, references.is_some()),
        locals: signatures.map(|s| &s.locals),
        references: references.map(|r| (r, signatures::Literals::collect(&ret.program))),
    };
    for stmt in &ret.program.body {
        let decl = match stmt {
            Statement::ExportDeclaration(e) => Some(&e.declaration),
            other => other.as_declaration(),
        };
        match decl {
            Some(Declaration::TSTypeAliasDeclaration(t)) => {
                types.defs.insert(
                    t.id.name.to_string(),
                    lower::TypeDef::Alias(&t.type_annotation),
                );
            }
            Some(Declaration::TSInterfaceDeclaration(i)) => {
                types
                    .defs
                    .insert(i.id.name.to_string(), lower::TypeDef::Interface(i));
            }
            _ => {}
        }
    }

    let mut docs = contracts::index_docs(source, &ret.program.comments, &lines);
    for stmt in &ret.program.body {
        let span = stmt.span();
        let (doc_line, mut contract) = docs.remove(&span.start).unwrap_or_default();
        if let Some(c) = native.remove(&span.start) {
            contract.merge(c);
        }
        if let Some(class) = top_level_class(stmt) {
            let loops = lower::LoopCtx {
                native: RefCell::new(&mut native),
                comments: &ret.program.comments,
                source,
            };
            let (fns, errs) = lower::lower_class(
                class, &contract, &lines, &loops, &types, &mut docs, signatures,
            );
            module.functions.extend(fns);
            module.errors.extend(errs);
            continue;
        }
        let Some(func) = top_level_function(stmt) else {
            if contract.verify || !contract.decreases.is_empty() || !contract.invariants.is_empty()
            {
                let message = match stmt {
                    Statement::ExportDefaultDeclaration(_) => {
                        "contracts on default exports require a named function or class declaration"
                    }
                    _ => {
                        "unsupported contract target: use a named top-level function or a single `const` arrow binding"
                    }
                };
                module.errors.push(LowerError {
                    line: contract.native_line.unwrap_or(doc_line),
                    message: message.into(),
                });
            }
            continue;
        };
        if let Some((_, line)) = contract.invariants.first() {
            module.errors.push(LowerError {
                line: *line,
                message: "`@invariant` belongs on a class or loop".into(),
            });
        }
        // The same tag can annotate a loop. Only a measure on the function
        // itself opts that function into verification (A10, A25).
        contract.verify |= !contract.decreases.is_empty();
        if func.arrow && !contract.verify && contract.context.is_none() {
            continue;
        }
        let code = &source[span.start as usize..span.end as usize];
        module.docs.push(ir::FunctionDoc {
            name: func
                .id
                .as_ref()
                .map(|id| id.name.to_string())
                .unwrap_or_default(),
            line: lines.line(func.span.start),
            context_insert_line: contract
                .native_line
                .unwrap_or_else(|| lines.line(span.start)),
            context: contract.context.clone(),
            fingerprint: fingerprint(code, &contract),
            source: code.to_string(),
            requires: contract.requires.iter().map(|(t, _)| t.clone()).collect(),
            ensures: contract.ensures.iter().map(|(t, _)| t.clone()).collect(),
        });
        let loops = lower::LoopCtx {
            native: RefCell::new(&mut native),
            comments: &ret.program.comments,
            source,
        };
        let lowered = lower::lower_function(
            &func,
            &contract,
            &lines,
            &loops,
            &types,
            &lower::Site::Function(signatures),
            None,
        );
        match lowered {
            Ok(f) => module.functions.push(f),
            // Functions that did not opt in may use any TypeScript at all.
            Err(e) if contract.verify => module.errors.push(e),
            Err(_) => {}
        }
    }
    contracts::exclude_loop_docs(&ret.program, source, &mut docs);
    for (line, c) in docs.into_values() {
        if c.verify || !c.decreases.is_empty() || !c.invariants.is_empty() {
            module.errors.push(LowerError {
                line,
                message: "unattached contract: place it directly above a named top-level function, single `const` arrow or class method".into(),
            });
        }
    }
    for (offset, c) in native {
        let line = c
            .requires
            .iter()
            .chain(&c.ensures)
            .chain(&c.invariants)
            .chain(&c.decreases)
            .map(|(_, l)| *l)
            .min()
            .unwrap_or_else(|| lines.line(offset));
        let message = if c.requires.is_empty() && c.ensures.is_empty() && c.context.is_none() {
            "@invariant and @decreases must be directly above a `while` or `for` loop"
        } else {
            "contract is not followed by a top-level function declaration"
        };
        module.errors.push(LowerError {
            message: message.into(),
            line,
        });
    }
    Ok(module)
}

/// `.sts` → `.ts`: the source with ShakeITS contract lines blanked out, so
/// line numbers and offsets stay the same (no source map needed).
/// `@context` blocks are kept, as `/** ... */` comments. For malformed
/// annotations the input is unchanged. Use [`try_build`] for diagnostics.
pub fn build(source: &str) -> String {
    try_build(source).unwrap_or_else(|_| source.to_owned())
}

/// Build without silently dropping invalid or unattached native annotations.
/// This checks placement and syntax only, independently of the proof subset.
pub fn try_build(source: &str) -> Result<String, LowerError> {
    let stripped = contracts::strip_native(source);
    if let Some(e) = stripped.errors.into_iter().next() {
        return Err(e);
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &stripped.built, SourceType::ts()).parse();
    if let Some(d) = parsed.diagnostics.first() {
        return Err(LowerError {
            line: LineIndex::new(&stripped.built).line(d.labels.first().map_or(0, |l| l.offset())),
            message: format!("syntax error: {d}"),
        });
    }
    Ok(stripped.built)
}

/// FNV-1a over the function's code and contract clauses, folded to 32 bits.
/// Whitespace runs are collapsed, so reformatting alone does not make a
/// context stale.
fn fingerprint(code: &str, contract: &contracts::ContractText) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let clauses = contract
        .requires
        .iter()
        .chain(&contract.ensures)
        .map(|(t, _)| t.as_str());
    for part in std::iter::once(code).chain(clauses) {
        for word in part.split_whitespace().chain(["\u{1}"]) {
            for b in word.bytes().chain(std::iter::once(b' ')) {
                h ^= u64::from(b);
                h = h.wrapping_mul(0x0100_0000_01b3);
            }
        }
    }
    format!("{:08x}", (h ^ (h >> 32)) as u32)
}

/// Rewrite the `@context` line of every function whose stamp differs from
/// its current fingerprint. Returns the new source and the names stamped.
///
/// Stamping means "I reviewed this context against the current code", so it
/// should follow an edit of the context text, not replace one.
pub fn stamp_contexts(source: &str, module: &Module) -> (String, Vec<String>) {
    let mut lines: Vec<String> = source.split_inclusive('\n').map(str::to_string).collect();
    let mut stamped = Vec::new();
    for f in &module.docs {
        let Some(ctx) = &f.context else { continue };
        if ctx.stamp.as_deref() == Some(f.fingerprint.as_str()) {
            continue;
        }
        let Some(line) = lines.get_mut(ctx.line as usize - 1) else {
            continue;
        };
        let Some(at) = line.find("@context") else {
            continue;
        };
        let after = at + "@context".len();
        let rest = &line[after..];
        let ws = rest.len() - rest.trim_start().len();
        let old_stamp_len = if rest.trim_start().starts_with('#') {
            ws + rest
                .trim_start()
                .find(char::is_whitespace)
                .unwrap_or(rest.trim_start().len())
        } else {
            0
        };
        line.replace_range(
            after..after + old_stamp_len,
            &format!(" #{}", f.fingerprint),
        );
        stamped.push(f.name.clone());
    }
    (lines.concat(), stamped)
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

    fn first_loop(m: &Module) -> (&Option<ir::Expr>, usize, usize) {
        let body = m.functions[0].body.as_ref().expect("lowered");
        for s in body {
            if let ir::Stmt::While {
                decreases,
                body,
                step,
                ..
            } = s
            {
                return (decreases, body.len(), step.len());
            }
        }
        panic!("no loop");
    }

    #[test]
    fn decreases_in_native_and_comment_syntax() {
        let native = "@verify\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i)\n  @decreases n -\n    i\n  while (i < n) { i = i + 1; }\n  return i;\n}\n";
        let m = parse_module(native);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert!(first_loop(&m).0.is_some());
        let ts = "/** @verify */\nfunction f(n: number): number {\n  let i = 0;\n  // @invariant Number.isInteger(i)\n  // @decreases n - i\n  for (; i < n; i++) { continue; }\n  return i;\n}\n";
        let m = parse_module(ts);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let (d, body, step) = first_loop(&m);
        assert!(d.is_some());
        assert_eq!((body, step), (1, 1));
        let two = native.replace(
            "  @decreases n -\n    i\n",
            "  @decreases n\n  @decreases i\n",
        );
        let m = parse_module(&two);
        assert!(
            m.functions.is_empty()
                || m.errors.iter().any(|e| e.message.contains("at most one"))
                || m.functions[0].body.is_err()
        );
    }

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
                ("xs".to_string(), ir::Ty::Array(Box::new(ir::Ty::Number))),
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
    fn context_fingerprint_and_stamping() {
        let src = "@context Adds one.\n@end\n@ensures result > x\nfunction inc(x: number): number { return x + 1; }\n";
        let m = parse_module(src);
        let f = &m.docs[0];
        assert_eq!(f.context_status(), ir::ContextStatus::Unstamped);
        assert_eq!(f.fingerprint.len(), 8);

        let (stamped, names) = stamp_contexts(src, &m);
        assert_eq!(names, vec!["inc".to_string()]);
        assert!(stamped.starts_with(&format!("@context #{} Adds one.\n", f.fingerprint)));
        let m2 = parse_module(&stamped);
        assert_eq!(m2.docs[0].context_status(), ir::ContextStatus::Fresh);
        // Stamping again changes nothing.
        assert!(stamp_contexts(&stamped, &m2).1.is_empty());

        // Reformatting keeps the fingerprint; changing the code does not.
        let reformatted =
            parse_module(&stamped.replace("{ return x + 1; }", "{\n  return x + 1;\n}"));
        assert_eq!(
            reformatted.docs[0].context_status(),
            ir::ContextStatus::Fresh
        );
        let changed = parse_module(&stamped.replace("x + 1", "x + 2"));
        assert!(matches!(
            changed.docs[0].context_status(),
            ir::ContextStatus::Stale { .. }
        ));
        // So does changing a contract.
        let changed = parse_module(&stamped.replace("result > x", "result >= x"));
        assert!(matches!(
            changed.docs[0].context_status(),
            ir::ContextStatus::Stale { .. }
        ));
    }

    #[test]
    fn context_only_block_does_not_opt_in() {
        let m = parse_module(
            "@context Just docs.\n@end\nfunction f(x: number): number { return x; }\n",
        );
        assert!(!m.functions[0].verify);
        assert_eq!(m.docs[0].context_status(), ir::ContextStatus::Unstamped);
    }

    #[test]
    fn context_tracked_outside_verifiable_subset() {
        let m = parse_module(
            "@context Greets.\n@end\nfunction hi(name: Date): Date { return name; }\n",
        );
        assert!(m.functions.is_empty());
        assert!(
            m.errors.is_empty(),
            "not opted in, so no error: {:?}",
            m.errors
        );
        assert_eq!(m.docs[0].name, "hi");
    }

    #[test]
    fn dangling_contract_is_an_error() {
        let m = parse_module("@requires x > 0\nconst y = 1;\n");
        assert_eq!(m.errors.len(), 1);
    }

    #[test]
    fn unsupported_body_is_reported_not_fatal() {
        let m =
            parse_module("/** @verify */\nfunction f(x: number): number { do {} while (true); }\n");
        assert!(m.functions[0].body.is_err());
    }

    #[test]
    fn plain_functions_are_not_opted_in() {
        let m = parse_module("function f(x: number): number { return x; }\n");
        assert!(!m.functions[0].verify);
    }

    #[test]
    fn string_type_literals_and_methods_lower() {
        let m = parse_module(
            "@ensures result.startsWith(\"a\\n\") && result.length === s.length + 1\nfunction f(s: string): string { return `a${s}`.slice(0, 2); }\n",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let f = &m.functions[0];
        assert_eq!(f.params[0].1, ir::Ty::String);
        assert_eq!(f.ret, ir::Ty::String);
        assert!(f.body.is_ok());
    }

    #[test]
    fn object_types_resolve_aliases_interfaces_and_nesting() {
        let m = parse_module(
            "type P = { readonly x: number; n: string };\ninterface Q { p: P; xs: number[]; ok: boolean }\n/** @verify */\nfunction f(q: Q): P { return { x: q.p.x, n: q.p.n }; }\n",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let f = &m.functions[0];
        let p = ir::Ty::Object(vec![
            ("x".into(), ir::Ty::Number),
            ("n".into(), ir::Ty::String),
        ]);
        assert_eq!(f.ret, p);
        assert_eq!(
            f.params[0].1,
            ir::Ty::Object(vec![
                ("p".into(), p),
                ("xs".into(), ir::Ty::Array(Box::new(ir::Ty::Number))),
                ("ok".into(), ir::Ty::Boolean)
            ])
        );
    }

    #[test]
    fn unsupported_object_types_are_rejected() {
        for ty in [
            "{ f(): number }",
            "{ x: number | string }",
            "{ xs: string[][] }",
            "Missing",
            "R",
        ] {
            let m = parse_module(&format!(
                "type R = {{ r: R }};\n/** @verify */\nfunction f(p: {ty}): number {{ return 1; }}\n"
            ));
            assert!(!m.errors.is_empty(), "{ty} should be rejected");
        }
    }

    #[test]
    fn unions_and_optionals_lower_to_types() {
        let m = parse_module(
            "type S = { kind: \"a\"; n: number } | { kind: \"b\" };\n/** @verify */\nfunction f(s: S, m: \"u\" | \"v\", o: { y?: string }, x?: number): number { return 1; }\n",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let ps = &m.functions[0].params;
        assert!(
            matches!(&ps[0].1, ir::Ty::Union { tag, variants } if tag == "kind" && variants.len() == 2)
        );
        assert_eq!(ps[3].1, ir::Ty::Optional(Box::new(ir::Ty::Number)));
        assert_eq!(
            ps[1].1,
            ir::Ty::Lits(vec![
                ir::Lit::Str(vec![b'u' as u16]),
                ir::Lit::Str(vec![b'v' as u16]),
            ])
        );
        assert_eq!(
            ps[2].1,
            ir::Ty::Object(vec![(
                "y".into(),
                ir::Ty::Optional(Box::new(ir::Ty::String))
            )])
        );
    }

    #[test]
    fn field_assignment_is_rejected_at_lowering() {
        let m = parse_module(
            "type P = { x: number };\n/** @verify */\nfunction f(p: P): number { p.x = 1; return 1; }\n",
        );
        let e = m.functions[0].body.as_ref().unwrap_err();
        assert!(e.message.contains("immutable"), "{e}");
    }

    #[test]
    fn javascript_jsdoc_objects_and_strings() {
        let m = parse_module_as(
            "/**\n * @param {{x: number, tag: string}} p\n * @returns {string}\n * @ensures result === p.tag\n */\nexport function f(p) {\n  return p.tag;\n}\n",
            Lang::JavaScript,
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert_eq!(
            m.functions[0].params[0].1,
            ir::Ty::Object(vec![
                ("x".into(), ir::Ty::Number),
                ("tag".into(), ir::Ty::String)
            ])
        );
        assert_eq!(m.functions[0].ret, ir::Ty::String);
    }

    #[test]
    fn brackets_inside_string_literals_do_not_continue_a_clause() {
        for lit in ["a[{", "@{", "(", "}}", "it's [", "`"] {
            let esc = lit.replace('\\', "\\\\").replace('"', "\\\"");
            let m = parse_module(&format!(
                "@requires s !== \"{esc}\"\n@ensures result === \"{esc}\"\nfunction f(s: string): string {{ return \"{esc}\"; }}\n"
            ));
            assert!(m.errors.is_empty(), "{lit}: {:?}", m.errors);
            assert_eq!(m.functions.len(), 1, "{lit}");
        }
    }

    #[test]
    fn a_contract_never_silently_drops_a_function() {
        // Unbalanced clause: reported, and the function still exists.
        let m = parse_module("@ensures (result === 1\nfunction f(): number { return 1; }\n");
        assert!(!m.errors.is_empty());
        // Contract at the end of the file with nothing to attach to.
        let m = parse_module("function f(): number { return 1; }\n@ensures result === 1\n");
        assert!(
            m.errors
                .iter()
                .any(|e| e.message.contains("not followed by")),
            "{:?}",
            m.errors
        );
        // Unterminated trailing clause.
        let m = parse_module("function f(): number { return 1; }\n@ensures result === (1\n");
        assert!(!m.errors.is_empty());
    }

    const CLASS: &str = "@invariant this.n >= 0\nclass C {\n  n: number;\n  @requires n >= 0\n  constructor(n: number) { this.n = n; }\n  @ensures result >= this.n\n  up(d: number): number { return this.n + (d > 0 ? d : 0); }\n  @ensures result === a\n  static id(a: number): number { return a; }\n}\n";

    #[test]
    fn class_methods_lower_to_functions_with_a_this_parameter() {
        let m = parse_module(CLASS);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let names: Vec<_> = m.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["C.constructor", "C.up", "C.id"]);
        let fields = vec![("n".to_string(), ir::Ty::Number)];
        assert_eq!(m.functions[0].ret, ir::Ty::Object(fields.clone()));
        assert_eq!(
            m.functions[1].params[0],
            ("this".into(), ir::Ty::Object(fields))
        );
        // The invariant is assumed on entry and checked on exit.
        assert_eq!(m.functions[1].requires.len(), 1);
        assert_eq!(m.functions[1].ensures.len(), 2);
        assert!(m.functions[2].params.iter().all(|(n, _)| n != "this"));
        assert!(m.functions.iter().all(|f| f.verify));
    }

    fn class_errors(src: &str) -> String {
        let m = parse_module(src);
        let mut msgs: Vec<String> = m.errors.iter().map(|e| e.message.clone()).collect();
        msgs.extend(
            m.functions
                .iter()
                .filter_map(|f| f.body.as_ref().err().map(|e| e.message.clone())),
        );
        assert!(!msgs.is_empty(), "expected an error");
        msgs.join(" | ")
    }

    #[test]
    fn class_invariants_cannot_capture_constructor_or_method_parameters() {
        let class = "class Box {
          x: number;
          constructor(x: number) { this.x = x; }
          @ensures result === x
          get(x: number): number { return this.x; }
        }";
        for invariant in [
            "this.x === x",
            "this.x === Math.abs(x)",
            "forall(0, x, i => i < this.x)",
            "forall(0, 2, i => this.x === x + i)",
            "forall(0, 2, x => x < 2) && this.x === x",
        ] {
            let m = parse_module(&format!("@invariant {invariant}\n{class}"));
            assert!(m.functions.is_empty(), "{invariant}");
            assert!(
                m.errors
                    .iter()
                    .any(|e| e.line == 1 && e.message.contains("`x` is out of scope")),
                "{:?}",
                m.errors
            );
        }
    }

    #[test]
    fn class_invariants_allow_nested_quantified_indices() {
        let m = parse_module(
            "@invariant forall(0, this.x, i => exists(0, i + 1, j => i === j))
             class Box {
               x: number;
               constructor(x: number) { this.x = x; }
               get(): number { return this.x; }
             }",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert_eq!(m.functions.len(), 2);
    }

    #[test]
    fn class_features_that_are_not_modelled_are_errors() {
        let calls = class_errors(
            "class C { n: number;\n @ensures result >= 0\n f(): number { return this.g(); }\n g(): number { return 1; } }\n",
        );
        assert!(calls.contains("calls between class methods"), "{calls}");
        let mutate = class_errors(
            "class C { n: number;\n @ensures result === 1\n f(): number { this.n = 1; return 1; } }\n",
        );
        assert!(mutate.contains("immutable"), "{mutate}");
        let ext = class_errors(
            "class B {}\nclass C extends B {\n @ensures result === 1\n f(): number { return 1; } }\n",
        );
        assert!(ext.contains("extends"), "{ext}");
        let no_ctor = class_errors("@invariant this.n >= 0\nclass C { n: number; }\n");
        assert!(no_ctor.contains("explicit constructor"), "{no_ctor}");
        let this_static = class_errors(
            "class C { n: number;\n @ensures result === this.n\n static f(): number { return 1; } }\n",
        );
        assert!(this_static.contains("`this`"), "{this_static}");
        let setter = class_errors(
            "@invariant this.n >= 0\nclass C { n: number; constructor(n: number) { this.n = n; }\n set v(x: number) { this.n = x; } }\n",
        );
        assert!(setter.contains("getters and setters"), "{setter}");
        let ctor_body = class_errors(
            "class C { n: number;\n @requires n > 0\n constructor(n: number) { console.assert(n > 0); } }\n",
        );
        assert!(ctor_body.contains("constructor"), "{ctor_body}");
    }

    #[test]
    fn classes_without_contracts_are_left_alone() {
        let m =
            parse_module("class C { x = 1; f(): number { return this.g(); } g() { return 1; } }\n");
        assert!(m.errors.is_empty() && m.functions.is_empty());
    }
}
