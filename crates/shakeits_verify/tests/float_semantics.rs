//! Check both sides of the Float64 / exact-index boundary with Z3.

use shakeits_verify::{Obligation, Options, Verdict, check, plan_with};
use std::path::Path;

fn obligations(src: &str) -> Vec<Obligation> {
    let module = shakeits_syntax::parse_module(src);
    assert!(module.errors.is_empty(), "{:?}", module.errors);
    let obs = plan_with(&module, Options { float: true })
        .remove(0)
        .obligations
        .expect("float example must not be skipped");
    assert!(!obs.is_empty(), "{src}");
    obs
}

fn check_verdict(ob: &Obligation, proves: bool) {
    match check(ob, Path::new("z3"), 10) {
        Verdict::Unknown(msg) if msg.contains("could not run") => {}
        Verdict::Proved if proves => {}
        Verdict::Refuted(_) if !proves => {}
        verdict => panic!("{}: unexpected {verdict:?}\n{}", ob.what, ob.script),
    }
}

fn proves(src: &str) {
    for ob in obligations(src) {
        check_verdict(&ob, true);
    }
}

fn refutes(src: &str, what: &str) {
    let obs = obligations(src);
    let ob = obs
        .iter()
        .find(|ob| ob.what.contains(what))
        .unwrap_or_else(|| panic!("missing {what}: {obs:?}"));
    check_verdict(ob, false);
}

#[test]
fn literal_arithmetic_rounds_each_step_and_preserves_zero_sign() {
    proves(
        "@ensures result === 0\nfunction f(): number { return (9007199254740992 + 1) - 9007199254740992; }",
    );
    proves("@ensures result === -Infinity\nfunction f(): number { return 1 / (0 * -1); }");
    refutes(
        "@ensures result === Infinity\nfunction f(): number { return 1 / -(1 - 1); }",
        "postcondition",
    );
    refutes(
        "@ensures result === 1\nfunction f(): number { const x = 1000000000000000 * 10; return (x + 1) - x; }",
        "postcondition",
    );
}

#[test]
fn zero_sign_is_observable_for_lengths_and_literal_types() {
    refutes(
        "@requires xs.length === 0\n@ensures result === Infinity\nfunction f(xs: number[]): number { return 1 / -xs.length; }",
        "postcondition",
    );
    refutes(
        "@requires xs.length === 0\n@ensures result === Infinity\nfunction f(xs: number[]): number { return 1 / (xs.length * -1); }",
        "postcondition",
    );
    refutes(
        "@ensures result >= 0\nfunction f(x: 0 | 1): number { return 1 / x; }",
        "postcondition",
    );
    proves(
        "type Shape = {kind: 0, n: number} | {kind: 1, m: number};\n@ensures result === (s.kind === 0 ? s.n : s.m) || Number.isNaN(result)\nfunction f(s: Shape): number { return s.kind === 0 ? s.n : s.m; }",
    );
}

#[test]
fn jsdoc_literal_types_use_the_rounded_number() {
    refutes(
        "/**
 * @param {9007199254740993} x
 * @returns {number}
 * @ensures result !== 9007199254740992
 */
function f(x) { return x; }",
        "postcondition",
    );
}

#[test]
fn counters_bounded_by_array_lengths_remain_exact() {
    proves(
        "@ensures forall(0, xs.length, k => k + 1 <= xs.length)\nfunction f(xs: number[]): number { return 0; }",
    );
    proves(
        "@ensures result === xs.length
function count(xs: number[]): number {
  let i = 0;
  @invariant Number.isInteger(i) && 0 <= i && i <= xs.length
  @decreases xs.length - i
  while (i < xs.length) { i = i + 1; }
  return i;
}",
    );
    refutes(
        "@requires xs.length === 4294967295\n@verify\nfunction f(xs: number[]): void { const a = xs.slice(); a.push(1); }",
        "after push",
    );
}

#[test]
fn rounded_increment_does_not_prove_termination() {
    // At 10^16, x + 1 === x. The loop condition never becomes false.
    refutes(
        "@ensures result === 0
function stall(): number {
  const big = 1000000000000000 * 10;
  let i = big;
  @invariant i === big
  @decreases big + 4 - i
  while (i < big + 4) { i = i + 1; }
  return 0;
}",
        "strictly decreases",
    );
    // Even an exactly represented initial value can round on the next step.
    refutes(
        "@verify
function stall(): void {
  let i = 9007199254740992;
  @invariant Number.isInteger(i) && 0 <= i && i <= 9007199254740992
  @decreases 9007199254740992 - i
  while (i <= 9007199254740992) { i = i + 1; }
}",
        "integer `+`",
    );
}

#[test]
fn a_rounded_recursive_step_must_also_decrease() {
    refutes(
        "@requires n === 10000000000000000
@ensures result === 0
@decreases n
function f(n: number): number {
  if (n <= 0) return 0;
  return f(n - 1);
}",
        "decreases the measure",
    );
}

#[test]
fn floating_measures_must_be_finite_integers() {
    refutes(
        "@verify
function f(): void {
  @invariant true
  @decreases 0.5
  while (true) { break; }
}",
        "finite integer",
    );
}

#[test]
fn float_assignment_must_preserve_the_integer_loop_representation() {
    refutes(
        "@ensures result === Infinity
function f(): number {
  let i = 0;
  let j = 1;
  @invariant Number.isInteger(i) && i === 0 && Number.isInteger(j) && 0 <= j && j <= 1
  @decreases j
  while (j > 0) { i = -0; j = j - 1; continue; }
  return 1 / i;
}",
        "counter `i`",
    );
}
