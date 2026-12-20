//! JavaScript has two distinct nullish values, even in a strict comparison
//! with a variable whose declared type only admits one of them.

use shakeits_verify::{Obligation, Options, Verdict, check, plan_with, to_lean};
use std::path::Path;

fn obligations(src: &str, float: bool) -> Vec<Obligation> {
    let module = shakeits_syntax::parse_module(src);
    assert!(module.errors.is_empty(), "{src}: {:?}", module.errors);
    let obs: Vec<_> = plan_with(&module, Options { float })
        .into_iter()
        .flat_map(|p| p.obligations.expect("example must not be skipped"))
        .collect();
    assert!(!obs.is_empty(), "{src}");
    obs
}

fn verdict(ob: &Obligation, proves: bool) {
    match check(ob, Path::new("z3"), 10) {
        Verdict::Unknown(msg) if msg.contains("could not run") => {}
        Verdict::Proved if proves => {}
        Verdict::Refuted(_) if !proves => {}
        v => panic!("{}: unexpected {v:?}\n{}", ob.what, ob.script),
    }
}

fn proves(src: &str) {
    for float in [false, true] {
        for ob in obligations(src, float) {
            verdict(&ob, true);
        }
    }
}

fn refutes(src: &str, what: &str) {
    for float in [false, true] {
        let obs = obligations(src, float);
        let ob = obs
            .iter()
            .find(|o| o.what.contains(what))
            .unwrap_or_else(|| panic!("no {what}: {obs:?}"));
        verdict(ob, false);
    }
}

#[test]
fn false_postconditions_stay_false_in_smt_and_lean() {
    let src = r#"@requires x === null
@ensures result === true
const wasUndefined = (x: string | null): boolean => typeof x === "undefined";
@requires x === undefined
@ensures result === true
const wasNull = (x?: string): boolean => x === null;
@requires x === null
@ensures result === 0
const width = (x: string | null): number => x === undefined ? 0 : (x ?? "x").split("").length;"#;
    for float in [false, true] {
        let obs = obligations(src, float);
        assert_eq!(obs.len(), 3);
        for ob in obs {
            assert!(ob.what.contains("postcondition"));
            verdict(&ob, false);
            if !float {
                let lean = to_lean(&ob, "checkAbsence", "").unwrap();
                assert!(lean.contains("(¬ p_x_set)"), "{lean}");
                if ob.function == "width" {
                    assert!(lean.contains("if False then 0"), "{lean}");
                } else {
                    assert!(lean.contains("False ↔ True"), "{lean}");
                }
            }
        }
    }
}

#[test]
fn typeof_null_and_a_null_test_have_the_same_lean_goal() {
    let src = r#"@ensures result === (x === null)
function actual(x: string | null): boolean { return typeof x === "object"; }"#;
    let ob = &obligations(src, false)[0];
    verdict(ob, true);
    let lean = to_lean(ob, "actual", "").unwrap();
    assert!(lean.contains("(¬ p_x_set) ↔ (¬ p_x_set)"), "{lean}");
}

#[test]
fn equality_of_present_numbers_keeps_float_semantics() {
    let src = r#"@ensures result === (x !== null && Number.isNaN(x))
function unequal(x: number | null): boolean { return x !== x; }
@ensures result
function signedZero(): boolean {
  const positive: number | null = 0;
  const negative: number | undefined = -0;
  return positive === negative;
}"#;
    for ob in obligations(src, true) {
        verdict(&ob, true);
    }
}

#[test]
fn strict_equality_uses_the_kind_of_absence_but_loose_equality_matches_both() {
    proves(
        r#"@ensures result
function literals(): boolean {
  return null !== undefined && null == undefined && undefined == null
      && typeof null === "object" && typeof undefined === "undefined";
}
@requires a === null && b === undefined
@ensures result
function compare(a: string | null, b?: string): boolean {
  return a !== b && a == undefined && null == b && a !== undefined && b !== null;
}
@ensures result === (x !== null)
function present(x: string | null): boolean { return undefined != x; }
@ensures result === (x !== undefined)
function optional(x?: string): boolean { return x != null; }"#,
    );
    refutes(
        "@requires x !== undefined\n@verify\nfunction f(x: string | null): number { return x.length; }",
        "`x` is not null",
    );
    refutes(
        "@requires x !== null\n@verify\nfunction f(x?: string): number { return x.length; }",
        "`x` is not undefined",
    );
}

#[test]
fn chains_distinguish_skipped_access_from_a_field_whose_value_is_null() {
    proves(
        r#"type Child = { label: string | null };
type Parent = { child?: Child } | null;
@ensures result === (p === null || p.child === undefined)
const skipped = (p: Parent): boolean => p?.child?.label === undefined;

@ensures result === (p !== null && p.child !== undefined && p.child.label === null)
const explicit = (p: Parent): boolean => typeof p?.child?.label === "object";

@ensures result === (p?.child?.label == null ? "empty" : p.child.label)
const coalesce = (p: Parent): string => p?.child?.label ?? "empty";

@ensures result === (p === null ? "empty" : p.child.label ?? "empty")
const continuous = (p: {child: Child} | null): string => p?.child.label ?? "empty";"#,
    );

    for (expr, what) in [
        ("p?.child.n", "`p?.child` is not undefined"),
        ("p.child?.n", "`p` is not null"),
        ("(p?.child).n", "`p?.child` is not undefined"),
    ] {
        refutes(
            &format!(
                "@verify\nfunction f(p: {{child?: {{n: number}}}} | null): number {{ return {expr} ?? 0; }}"
            ),
            what,
        );
    }
}

#[test]
fn declarations_calls_and_returns_preserve_the_kind_of_absence() {
    proves(
        r#"type Label = string | null;
@ensures result === (x === undefined)
function omitted(x?: string): boolean { return x === undefined; }
@ensures result
function caller(): boolean {
  const record: {label?: string; other: Label} = {other: null};
  return omitted() && omitted(record.label) && record.other === null;
}
@ensures result === (flag ? null : "ok")
function update(flag: boolean): Label {
  let label: Label = "ok";
  if (flag) { label = null; }
  return label;
}
@ensures result === (x === null ? undefined : x)
function narrow(x: Label): string | undefined { return x != null ? x : undefined; }"#,
    );
    proves(
        r#"/**
 * @param {string | null} x
 * @returns {boolean}
 * @ensures result === (x === null)
 */
function js(x) { return typeof x === "object"; }"#,
    );
    refutes(
        "@verify\nfunction f(x: string | null): string | undefined { return x; }",
        "is not null",
    );
    refutes(
        "@verify\nfunction f(x?: string): string | null { return x; }",
        "is not undefined",
    );
}

#[test]
fn a_nullable_parameter_or_field_still_requires_a_value() {
    for src in [
        "@verify\nfunction f(): string | null { return undefined; }",
        "@verify\nfunction f(): string | undefined { return null; }",
        "@verify\nfunction f(): {label: string | null} { return {}; }",
        "@verify\nfunction f(): {label?: string} { return {label: null}; }",
        "@verify\nfunction f(): boolean { let n: number | null; return n === null; }",
        "@verify\nfunction f(x: number | null): boolean { return x === null; }\n@verify\nfunction g(): boolean { return f(); }",
    ] {
        let module = shakeits_syntax::parse_module(src);
        let plans = plan_with(&module, Options::default());
        assert!(
            plans.iter().any(|p| p.obligations.is_err()),
            "{src}: {plans:?}"
        );
    }
}

#[test]
fn mixed_declared_absence_is_rejected_even_through_aliases() {
    for decl in [
        "function f(x: N | undefined): boolean { return true; }",
        "function f(x?: N): boolean { return true; }",
        "function f(x: { label?: N }): boolean { return true; }",
        "function f(): boolean { const x: N | undefined = null; return true; }",
    ] {
        let src = format!("type N = string | null;\n@verify\n{decl}");
        let m = shakeits_syntax::parse_module(&src);
        let errors = format!("{:?} {:?}", m.errors, plan_with(&m, Options::default()));
        assert!(
            errors.contains("both `null` and `undefined`"),
            "{src}: {errors}"
        );
    }
}
