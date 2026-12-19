//! The exact-integer fast path for IEEE 754 mode (DESIGN A20).
//!
//! A Val::Int must denote a representable integer. Its zero is always +0.
//! Keep indices and bounded counters in integer arithmetic, but never infer
//! exactness of an operation just from the exactness of its operands.

use super::*;

pub(super) const MAX_EXACT: i64 = 1 << 53;
pub(super) const MAX_ARRAY_LENGTH: u32 = u32::MAX;

pub(super) fn exact_range(t: &str) -> String {
    format!("(and (<= (- {MAX_EXACT}) {t}) (<= {t} {MAX_EXACT}))")
}

pub(super) fn literal(t: &str) -> Option<i64> {
    if let Some(n) = t.strip_prefix("(- ").and_then(|s| s.strip_suffix(')')) {
        n.parse::<i64>().ok()?.checked_neg()
    } else {
        t.parse().ok()
    }
}

fn number(x: f64) -> Val {
    if x.abs() <= MAX_EXACT as f64 && !(x == 0.0 && x.is_sign_negative()) {
        Val::Int(lit_term(&Lit::Int(x as i64)))
    } else {
        Val::Num(fp_literal(x))
    }
}

pub(super) fn negate(t: String) -> Val {
    if let Some(x) = literal(&t) {
        return number(-(x as f64));
    }
    // In particular, -xs.length is -0 for an empty array.
    Val::Num(format!("(fp.neg {})", numt(true, &Val::Int(t))))
}

impl Gen<'_> {
    pub(super) fn float_int_arithmetic(
        &mut self,
        op: &BinOp,
        a: &str,
        b: &str,
        st: &State,
        line: Line,
    ) -> Option<Val> {
        // Binary64 constant folding also preserves negative zero and rounds
        // after each operation, including the first one past 2^53.
        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
            let (x, y) = (x as f64, y as f64);
            return Some(number(match op {
                BinOp::Add => x + y,
                BinOp::Sub => x - y,
                BinOp::Mul => x * y,
                _ => return None,
            }));
        }
        // Addition and subtraction of exact integers with no -0 inputs
        // can only produce +0. Multiplication can produce -0, so use fp.mul.
        // Only reuse an exact term if the side condition will be emitted or
        // was emitted by the matching quantifier probe. An assumed callee
        // contract gets a fresh State and must instead use floating point.
        if (!self.assume_mode || st.replay_quantifier) && matches!(op, BinOp::Add | BinOp::Sub) {
            let symbol = if *op == BinOp::Add { "+" } else { "-" };
            let t = format!("({symbol} {a} {b})");
            self.oblige(
                st,
                exact_range(&t),
                format!("integer `{symbol}` stays within ±2^53 for exact double arithmetic"),
                line,
            );
            return Some(Val::Int(t));
        }
        None
    }
}

/// A double assigned to an integer loop variable must still fit its exact
/// representation at the next loop head, including the sign of zero.
pub(super) fn exact_counter(t: &str) -> String {
    let max = fp_literal(MAX_EXACT as f64);
    let neg_zero = fp_literal(-0.0);
    format!(
        "(and {} (fp.leq (fp.abs {t}) {max}) (not (= {t} {neg_zero})))",
        fp_is_int(t)
    )
}

pub(super) fn nonnegative(m: &Val) -> String {
    match m {
        Val::Int(t) => format!("(>= {t} 0)"),
        Val::Num(t) => format!("(fp.geq {t} {FP_ZERO})"),
        _ => unreachable!("numeric measure"),
    }
}

pub(super) fn decreases(after: &Val, before: &Val) -> String {
    match (after, before) {
        (Val::Int(a), Val::Int(b)) => format!("(< {a} {b})"),
        _ => format!("(fp.lt {} {})", numt(true, after), numt(true, before)),
    }
}
