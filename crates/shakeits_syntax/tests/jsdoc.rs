//! The proof parser and the synthetic compiler overlay share the same tags.

use shakeits_syntax::{
    Lang,
    contracts::parse_tags,
    ir::Ty,
    parse_module_as, parse_typed,
    signatures::{Parameter, Signature, Signatures},
    sites::contract_sites,
};

#[test]
fn inferred_js_return_type_does_not_hide_an_inline_postcondition() {
    let src = "/** @param {number} x @ensures result === x + 1 */\nexport function f(x){return x;}";
    // Without compiler inference, the ordinary missing-return error applies.
    let plain = parse_module_as(src, Lang::JavaScript);
    assert!(plain.errors.iter().any(|e| e.message.contains("@returns")));

    let start = src.find("f(").unwrap() as u32;
    let param = start + 2;
    let mut signatures = Signatures::default();
    signatures.functions.insert(
        start,
        Signature {
            name: "f".into(),
            span: start..start + 1,
            parameters: vec![Parameter {
                name: "x".into(),
                span: param..param + 1,
                ty: Some(Ty::Number),
            }],
            result: Some(Ty::Number),
            body: None,
        },
    );
    let m = parse_typed(src, Lang::JavaScript, &signatures);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert!(m.functions[0].verify);
    assert_eq!(m.functions[0].ensures.len(), 1);
    assert_eq!(m.functions[0].ensures[0].line, 1);
    let sites = contract_sites(src, Lang::JavaScript);
    assert_eq!(sites.sites[0].ensures, [("result === x + 1".into(), 1)]);
}

#[test]
fn inline_jsdoc_clauses_reach_both_frontends_with_their_physical_lines() {
    let src = "// 🦊\r\n/** @param {number} x @returns {number} @requires x >= 0 @ensures result === x +\r\n * 1 */\r\nexport function f(x) { return x; }";
    let m = parse_module_as(src, Lang::JavaScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    let f = &m.functions[0];
    assert!(f.verify);
    assert_eq!(f.requires[0].line, 2);
    assert_eq!(f.ensures[0].line, 2);
    let sites = contract_sites(src, Lang::JavaScript);
    assert_eq!(sites.sites[0].requires, [("x >= 0".into(), 2)]);
    assert_eq!(sites.sites[0].ensures, [("result === x +\n1".into(), 2)]);
}

#[test]
fn clauses_on_arrows_methods_classes_and_loops_are_not_dropped() {
    let src = r#"/** @verify @ensures result === 1 */
export const f = (): number => 0;
/** Counter. @invariant this.n >= 0 */
class C {
  n: number;
  constructor(n:number) { this.n = n; }
  /** @param x @pre x >= 0 @post result === x */
  id(x: number): number { return x; }
}"#;
    let m = parse_module_as(src, Lang::TypeScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(m.functions.len(), 3);
    assert!(m.functions.iter().all(|f| f.verify));
    assert_eq!(m.functions[0].ensures.len(), 1);
    assert_eq!(m.functions[1].ensures.len(), 1);
    assert_eq!(m.functions[2].requires.len(), 2);
    assert_eq!(m.functions[2].ensures.len(), 2);

    let src = "/** @returns {number} @decreases i */\nfunction loop(i:number):number {\n/** @invariant i >= 0 @decreases i */\nwhile(i>0){i--;} return i;}";
    let m = parse_module_as(src, Lang::TypeScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert!(m.functions[0].verify && m.functions[0].decreases.is_some());
    assert!(m.functions[0].body.is_ok(), "{:?}", m.functions[0].body);
}

#[test]
fn prose_introducing_multiple_clauses_keeps_the_first_too() {
    let measure = parse_tags("/** Countdown. @decreases 1 */", 2);
    assert_eq!(measure.decreases, [("1".into(), 2)]);
    for prefix in ["A counter.", "@param {number} x - initial value"] {
        let doc = format!("/** {prefix} @ensures false @ensures true @returns {{number}} */");
        let parsed = parse_tags(&doc, 7);
        assert_eq!(parsed.ensures, [("false".into(), 7), ("true".into(), 7)]);
        assert_eq!(parsed.return_type.as_deref(), Some("number"));
    }
}

#[test]
fn inline_code_and_unclosed_examples_do_not_hide_later_contracts() {
    for sample in ["```inline```", "```ts", "~~~js"] {
        let doc = format!("/**\n * {sample}\n * @ensures false\n */");
        assert_eq!(parse_tags(&doc, 1).ensures, [("false".into(), 3)]);
    }
}

#[test]
fn tag_text_in_literals_code_and_comments_stays_in_the_expression() {
    for expr in [
        r#"result === "hello @ensures false""#,
        "result === 'hello @requires false'",
        "result === `hello @verify `",
        r#"result === `` + `${" @post true"}`"#,
        "/ @ensures false /.test(result)",
        "result === x // @ensures false",
    ] {
        let doc = format!("/** @param {{string}} x @ensures {expr} */");
        let parsed = parse_tags(&doc, 8);
        assert_eq!(parsed.ensures, [(expr.to_owned(), 8)], "{expr}");
        assert!(parsed.requires.is_empty(), "{expr}");
    }
    let doc = parse_tags(
        r#"/** @param {" @ensures false"} x @returns {string} */"#,
        9,
    );
    assert!(!doc.verify);
    assert_eq!(
        doc.param_types,
        [("x".into(), r#"" @ensures false""#.into())]
    );
}

#[test]
fn documentation_and_ordinary_source_do_not_opt_in() {
    let src = r#"const text = "/** @param x @ensures false */";
const template = `/** @returns {number} @ensures false */`;
// @param x @ensures false
/* @verify @ensures false */
/**
 * Send a message to team@ensures.org or read about @ensures in the guide.
 * The @requires and @ensures tags use predicates. See {@link @verify}.
 * Use `@ensures false` or ` @ensures false @ensures true ` in examples.
 * The phrase "say @ensures false" is documentation.
 * @param {string} x - see @requires for details
 * @example
 * // Demonstrates @ensures false
 * ```ts
 * @verify
 * @ensures false
 * ```
 * @context Discuss @ensures false here.
 */
function unverified(x: string): string { return x; }"#;
    let m = parse_module_as(src, Lang::TypeScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert!(!m.functions[0].verify);
    assert_eq!(
        m.docs[0].context.as_ref().unwrap().text.trim_end(),
        "Discuss @ensures false here."
    );
}
