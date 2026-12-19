//! Explicit verification requests must either reach the verifier or be
//! diagnosed, even when the surrounding declaration is unsupported.

use shakeits_syntax::{
    Lang,
    ir::{ExprKind, Stmt, Ty},
    parse_module, parse_module_as,
    sites::contract_sites,
    try_build,
};

#[test]
fn single_const_arrows_have_real_return_statements_and_source_lines() {
    let source = r#"/** @ensures result === x */
export const id = ((x: number): number =>
    x);
/** @requires n >= 0
 * @ensures result === n
 */
const copy = (n: number): number => { return id(n); };"#;
    let m = parse_module_as(source, Lang::TypeScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(m.functions.len(), 2);
    assert!(m.functions.iter().all(|f| f.verify));
    let id = &m.functions[0];
    assert_eq!(id.name, "id");
    assert_eq!(id.params, [("x".into(), Ty::Number)]);
    assert_eq!(id.ret, Ty::Number);
    assert_eq!(id.ensures[0].line, 1);
    let [
        Stmt::Return {
            value: Some(x),
            line: 3,
        },
    ] = id.body.as_deref().unwrap()
    else {
        panic!("the expression should become a return at its own line")
    };
    assert!(matches!(&x.kind, ExprKind::Var(name) if name == "x"));
    let copy = &m.functions[1];
    assert_eq!(copy.name, "copy");
    assert_eq!(copy.requires.len(), 1);
    assert_eq!(copy.ensures.len(), 1);
    assert_eq!(m.docs[0].name, "id");
    let sites = contract_sites(source, Lang::TypeScript);
    assert_eq!(sites.sites[0].name, id.name);
    assert_eq!(sites.sites[1].name, copy.name);
}

#[test]
fn javascript_arrow_uses_jsdoc_types_and_a_block_can_have_loops() {
    let src = r#"/**
 * @param {number} n
 * @returns {number}
 * @verify
 */
const count = n => {
    let i = 0;
    /** @invariant i >= 0
     * @decreases n - i */
    while (i < n) { i = i + 1; }
    return i;
};"#;
    let m = parse_module_as(src, Lang::JavaScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    let f = &m.functions[0];
    assert!(f.verify);
    assert_eq!(f.params, [("n".into(), Ty::Number)]);
    assert_eq!(f.ret, Ty::Number);
    assert!(matches!(&f.body.as_ref().unwrap()[1], Stmt::While {
        invariants, decreases: Some(_), ..
    } if invariants.len() == 1));
}

#[test]
fn native_arrow_uses_the_same_binding_for_check_build_and_types() {
    let src = "@ensures result === x\nexport const id = (x: number): number => x;\n";
    let m = parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(m.functions[0].name, "id");
    assert!(m.functions[0].verify);
    let sites = contract_sites(src, Lang::ShakeTs);
    assert_eq!(sites.sites[0].name, "id");
    assert_eq!(sites.ts_source, try_build(src).unwrap());
    assert_eq!(sites.ts_source.len(), src.len());
    assert!(!sites.ts_source.contains("@ensures"));
    assert!(try_build("@verify\nlet f = (): number => 1;").is_err());
}

#[test]
fn a_named_default_class_is_checked_like_an_exported_class() {
    for (lang, tag) in [
        (Lang::TypeScript, "/** @ensures result === n */"),
        (Lang::ShakeTs, "@ensures result === n"),
    ] {
        let src = format!(
            "export default class Id {{\n  {tag}\n  static f(n: number): number {{ return n; }}\n}}"
        );
        let m = parse_module_as(&src, lang);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert_eq!(m.functions[0].name, "Id.f");
        assert!(m.functions[0].verify);
        assert_eq!(contract_sites(&src, lang).sites[0].name, "Id.f");
    }
}

#[test]
fn opted_in_but_unsupported_declarations_never_disappear() {
    for (declaration, message) in [
        (
            "const f = function(x: number): number {return x;};",
            "single `const` arrow",
        ),
        ("let f = (x: number): number => x;", "single `const` arrow"),
        ("const f = () => 1, g = () => 2;", "single `const` arrow"),
        ("const unrelated = 1;", "unsupported contract target"),
        (
            "export default function(): number {return 1;}",
            "named function",
        ),
        ("export default (): number => 1;", "named function"),
        ("export default class {}", "named function"),
        ("class C {}", "individual class methods"),
        ("const f = async (): Promise<number> => 1;", "async"),
        ("const f = (x: number = 1): number => x;", "default values"),
        ("const f = (x: number) => x;", "explicit return type"),
    ] {
        let source = format!("\n/** @verify */\n{declaration}");
        let m = parse_module_as(&source, Lang::TypeScript);
        assert!(
            m.errors
                .iter()
                .any(|e| e.message.contains(message) && e.line >= 2),
            "{source}: {:?}",
            m.errors
        );
    }
}

#[test]
fn unhandled_member_or_nested_contract_reports_the_problem_even_in_a_mixed_file() {
    for form in [
        "class C { /** @ensures false */ f = () => 0; }",
        "class C { /** @verify */ static {} }",
        "class C { /** @ensures false */ static field = 1; }",
        "export default class { /** @verify */ f() {} }",
        "const C = class { /** @ensures false */ m() { return 0; } };",
        "const object = { /** @verify */ id(x: number) {return x;} };",
        "function outer() { /** @verify */ function nested() {} }",
        "function outer() { /** @decreases n */ function nested(n: number) {} }",
        "const f = /** @verify */ () => 0;",
        "/** @verify */",
    ] {
        let source = format!("/** @verify */\nfunction ok(): void {{}}\n{form}");
        let m = parse_module_as(&source, Lang::TypeScript);
        assert!(m.functions.iter().any(|f| f.name == "ok" && f.verify));
        assert!(
            m.errors.iter().any(|e| e.line == 3),
            "{source}: {:?}",
            m.errors
        );
    }
}

#[test]
fn ordinary_declarations_do_not_opt_in() {
    let source = r#"const expr = function() {};
const arrow = (x: number): number => x;
const nested = { method() {} };
const plain = n => {
  /** @invariant n >= 0 */
  // @decreases n
  while (n > 0) n--;
};
export default class { f = () => 1; }
const text = "/** @verify */";"#;
    let m = parse_module_as(source, Lang::TypeScript);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert!(m.functions.is_empty() && m.docs.is_empty());
}
