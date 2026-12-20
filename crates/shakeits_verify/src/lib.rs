//! ShakeITS verifier.
//!
//! Turns each opted-in function of a [`Module`] into proof obligations by
//! forward symbolic execution, and discharges each obligation with an SMT
//! solver (Z3, run as a separate process over SMT-LIB 2).
//!
//! An obligation is proved when `path conditions ∧ ¬goal` is unsatisfiable.
//! When it is satisfiable, the solver's model is a counterexample.
//!
//! Calls are checked modularly, as in Rattle and Dafny: at a call site the
//! caller must prove the callee's `@requires`, and may then assume its
//! `@ensures` about a fresh result value. The callee's body is never inlined.

mod absence;
mod float;
mod lean;
mod leancheck;
mod smt;
mod strings;

use std::collections::{HashMap, HashSet};

use absence::Absence;
use shakeits_syntax::ir::*;

pub use lean::{
    ExportNames, Sexp, ident, parse_sexps, project_files, theorem_name, to_lean, write_project,
    write_theorem,
};
pub use leancheck::{
    ProofChecker, ProofStatus, ProofSummary, check_proof_text, forbidden_tokens, lake_available,
    statement_of,
};
pub use smt::{Verdict, check};

/// One thing that must be proved, as a self-contained SMT-LIB script.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub function: String,
    /// Human description, e.g. "postcondition `result >= 0`".
    pub what: String,
    pub line: Line,
    pub script: String,
    /// Solver terms to show in a counterexample: (display name, SMT term).
    pub watch: Vec<(String, String)>,
}

#[derive(Debug)]
pub struct FunctionPlan {
    pub name: String,
    pub line: Line,
    /// `Err(reason)` when the function is skipped.
    pub obligations: Result<Vec<Obligation>, LowerError>,
    /// Number of loops in the function.
    pub loops: usize,
    /// True when the function is part of a call cycle (recursive).
    pub recursive: bool,
    /// True when, given that the obligations are proved, every execution
    /// terminates: each loop has a `@decreases`, and no callee can loop
    /// forever or recurse (docs/DESIGN.md A24). Only meaningful when
    /// `loops > 0` for display; `--require-termination` checks it always.
    pub terminates: bool,
    /// Why `terminates` is false: (line, reason).
    pub termination_gap: Option<(Line, String)>,
}

/// How to model things. The default is the original, Real-based model.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// Model `number` as an IEEE 754 double (`Float64`, round to nearest even)
    /// instead of a mathematical real (docs/DESIGN.md A20).
    pub float: bool,
}

/// Generate the obligations for every opted-in function in `module`.
pub fn plan(module: &Module) -> Vec<FunctionPlan> {
    plan_with(module, Options::default())
}

/// [`plan`] with explicit [`Options`].
pub fn plan_with(module: &Module, opts: Options) -> Vec<FunctionPlan> {
    let funcs: HashMap<&str, &Function> = module
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    module
        .functions
        .iter()
        .filter(|f| f.verify)
        .map(|f| {
            let gap = termination_gap(f, &funcs);
            FunctionPlan {
                name: f.name.clone(),
                line: f.line,
                obligations: match &f.body {
                    Err(e) => Err(e.clone()),
                    Ok(body) => Gen::new(&funcs, f, opts.float).run(f, body),
                },
                loops: f.body.as_ref().map_or(0, |b| count_loops(b)),
                recursive: !scc_of(&f.name, &funcs).is_empty(),
                terminates: gap.is_none(),
                termination_gap: gap,
            }
        })
        .collect()
}

fn count_loops(stmts: &[Stmt]) -> usize {
    stmts
        .iter()
        .map(|s| match s {
            Stmt::While { body, .. } => 1 + count_loops(body),
            Stmt::If { then, els, .. } => count_loops(then) + count_loops(els),
            _ => 0,
        })
        .sum()
}

/// The names of all functions called in `stmts`, in source order.
fn collect_calls(stmts: &[Stmt], out: &mut Vec<String>) {
    fn expr(e: &Expr, out: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Call(n, args) => {
                out.push(n.clone());
                args.iter().for_each(|a| expr(a, out));
            }
            ExprKind::Length(a)
            | ExprKind::IsInteger(a)
            | ExprKind::IsNaN(a)
            | ExprKind::IsFinite(a)
            | ExprKind::Unary(_, a)
            | ExprKind::OptField(a, _)
            | ExprKind::TypeIs(a, _)
            | ExprKind::Ascribe(a, _)
            | ExprKind::Field(a, _) => expr(a, out),
            ExprKind::Object(fs) => fs.iter().for_each(|(_, a)| expr(a, out)),
            ExprKind::Method(a, _, args) => {
                expr(a, out);
                args.iter().for_each(|a| expr(a, out));
            }
            ExprKind::Math(_, args) | ExprKind::ArrayLit(args, _) => {
                args.iter().for_each(|a| expr(a, out));
            }
            ExprKind::Index(a, b)
            | ExprKind::Coalesce(a, b)
            | ExprKind::ArrayFill(a, b)
            | ExprKind::Binary(_, a, b) => {
                expr(a, out);
                expr(b, out);
            }
            ExprKind::Cond(a, b, c) => {
                expr(a, out);
                expr(b, out);
                expr(c, out);
            }
            ExprKind::Quant { lo, hi, body, .. } => {
                expr(lo, out);
                expr(hi, out);
                expr(body, out);
            }
            // Keep this exhaustive. Missing an expression that contains a
            // call could turn a recursive function into a termination proof.
            ExprKind::Num(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Var(_)
            | ExprKind::Result
            | ExprKind::Undef
            | ExprKind::Null => {}
        }
    }
    for s in stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::InitField { value: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Return { value: Some(e), .. } => expr(e, out),
            Stmt::Store { index, value, .. } => {
                expr(index, out);
                expr(value, out);
            }
            Stmt::Push { value, .. } => expr(value, out),
            Stmt::If {
                cond, then, els, ..
            } => {
                expr(cond, out);
                collect_calls(then, out);
                collect_calls(els, out);
            }
            Stmt::While {
                cond, body, step, ..
            } => {
                expr(cond, out);
                collect_calls(body, out);
                collect_calls(step, out);
            }
            Stmt::Pop { .. }
            | Stmt::EndScope(_)
            | Stmt::ReturnThis { .. }
            | Stmt::Return { value: None, .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::InvariantCheck { .. } => {}
        }
    }
}

/// The functions `f` calls directly, among those in `funcs`.
fn callees(f: &Function, funcs: &HashMap<&str, &Function>) -> Vec<String> {
    let mut names = Vec::new();
    if let Ok(b) = &f.body {
        collect_calls(b, &mut names);
    }
    names.retain(|n| funcs.contains_key(n.as_str()));
    names.dedup();
    names
}

/// The names reachable from `f` by one or more calls.
fn reachable(f: &str, funcs: &HashMap<&str, &Function>) -> HashSet<String> {
    let mut seen: HashSet<String> = HashSet::new();
    let mut todo = callees(funcs[f], funcs);
    while let Some(n) = todo.pop() {
        if seen.insert(n.clone()) {
            todo.extend(callees(funcs[n.as_str()], funcs));
        }
    }
    seen
}

/// The functions in the same strongly connected component of the call graph
/// as `f` (including `f`), or none when `f` is not recursive.
fn scc_of(f: &str, funcs: &HashMap<&str, &Function>) -> HashSet<String> {
    let from_f = reachable(f, funcs);
    if !from_f.contains(f) {
        return HashSet::new();
    }
    from_f
        .into_iter()
        .filter(|g| g == f || reachable(g, funcs).contains(f))
        .collect()
}

/// The first reason `f` may not terminate, if any: a loop without
/// `@decreases`, recursion without a `@decreases` on every function of the
/// cycle, or a callee with one of those (docs/DESIGN.md A24, A25).
fn termination_gap(f: &Function, funcs: &HashMap<&str, &Function>) -> Option<(Line, String)> {
    fn own_gap(f: &Function, funcs: &HashMap<&str, &Function>) -> Option<(Line, String)> {
        let Ok(body) = &f.body else {
            return Some((f.line, format!("`{}` could not be lowered", f.name)));
        };
        fn walk(stmts: &[Stmt], f: &Function) -> Option<(Line, String)> {
            for s in stmts {
                match s {
                    Stmt::While {
                        decreases: None,
                        line,
                        ..
                    } => {
                        return Some((
                            *line,
                            format!("the loop in `{}` has no @decreases", f.name),
                        ));
                    }
                    Stmt::While { body, .. } => {
                        if let Some(g) = walk(body, f) {
                            return Some(g);
                        }
                    }
                    Stmt::If { then, els, .. } => {
                        if let Some(g) = walk(then, f).or_else(|| walk(els, f)) {
                            return Some(g);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        if let Some(g) = walk(body, f) {
            return Some(g);
        }
        // Recursion terminates only through `@decreases` on every function
        // of the cycle, each of them verified.
        let scc = scc_of(&f.name, funcs);
        if scc.is_empty() {
            return None;
        }
        let mut members: Vec<&String> = scc.iter().collect();
        members.sort();
        for m in members {
            let g = funcs[m.as_str()];
            if g.decreases.is_none() {
                return Some((
                    f.line,
                    if scc.len() == 1 {
                        format!("`{}` is recursive and has no @decreases", f.name)
                    } else {
                        format!(
                            "`{}` is in a recursion cycle and `{m}` has no @decreases",
                            f.name
                        )
                    },
                ));
            }
            if !g.verify {
                return Some((
                    g.line,
                    format!("`{m}` is recursive but is not verified (add @verify)"),
                ));
            }
        }
        None
    }
    // Depth-first over the call graph; functions already on the path are
    // covered by the cycle rule in `own_gap`.
    fn visit<'a>(
        f: &'a Function,
        funcs: &HashMap<&'a str, &'a Function>,
        seen: &mut HashSet<&'a str>,
        root: bool,
    ) -> Option<(Line, String)> {
        if !seen.insert(&f.name) {
            return None;
        }
        if !root {
            // Only a verified function has its `@decreases` checked.
            let has_loops = f.body.as_ref().is_ok_and(|b| count_loops(b) > 0);
            if has_loops && !f.verify {
                return Some((
                    f.line,
                    format!("`{}` has loops but is not verified (add @verify)", f.name),
                ));
            }
        }
        if let Some(g) = own_gap(f, funcs) {
            return Some(g);
        }
        for n in callees(f, funcs) {
            let g = funcs[n.as_str()];
            if let Some(gap) = visit(g, funcs, seen, false) {
                return Some((
                    f.line,
                    format!("it calls `{n}`, which may not terminate ({})", gap.1),
                ));
            }
        }
        None
    }
    visit(f, funcs, &mut HashSet::new(), true)
}

type R<T> = Result<T, LowerError>;

fn err<T>(line: Line, message: impl Into<String>) -> R<T> {
    Err(LowerError {
        message: message.into(),
        line,
    })
}

#[derive(Clone, Debug)]
enum Val {
    /// An SMT term of sort Real (`Float64` in float mode).
    Num(String),
    /// An SMT term of sort Int: a `number` known to be an integer (a literal,
    /// a length, a counter whose invariant says `Number.isInteger`). Keeping
    /// these as `Int` instead of `Real` + `is_int` matters: Z3 is much better
    /// at pure integer arithmetic than at mixed integer/real problems.
    Int(String),
    /// An SMT term of sort Bool.
    Bool(String),
    /// An array: one SMT array per scalar leaf of the element type, sharing
    /// one length (sort Int).
    Arr { elem: Col, len: String },
    /// An SMT term of sort String: a sequence of UTF-16 code units (DESIGN A16).
    Str(String),
    /// An immutable object, flattened: one value per field. There is no SMT
    /// term for the object as a whole.
    Obj(Vec<(String, Val)>),
    /// A presence flag, the kind of absence and the payload. A chain like
    /// `x?.nullableField` may wrap a nullable value in an optional (DESIGN A26).
    Opt {
        some: String,
        absent: Absence,
        val: Box<Val>,
    },
    /// A bare `undefined` or `null`, before it meets a declared type.
    Absent(Absence),
    /// A discriminated union, flattened: the tag, and the fields of every
    /// variant (only the ones the tag selects mean anything).
    Union {
        tag_name: String,
        tag: Box<Val>,
        variants: Vec<(Lit, Vec<(String, Val)>)>,
    },
}

/// The elements of an array, column-wise: a scalar element is one
/// `(Array Int sort)` term; an object element is one column per field (the
/// flattened-object design, DESIGN A18, applied to arrays: A22).
#[derive(Clone, Debug)]
enum Col {
    Num(String),
    Bool(String),
    Str(String),
    Obj(Vec<(String, Col)>),
}

impl Col {
    fn ty(&self) -> Ty {
        match self {
            Col::Num(_) => Ty::Number,
            Col::Bool(_) => Ty::Boolean,
            Col::Str(_) => Ty::String,
            Col::Obj(fs) => Ty::Object(fs.iter().map(|(n, c)| (n.clone(), c.ty())).collect()),
        }
    }

    /// The element at the Int term `i`.
    fn select(&self, i: &str) -> Val {
        match self {
            Col::Num(a) => Val::Num(format!("(select {a} {i})")),
            Col::Bool(a) => Val::Bool(format!("(select {a} {i})")),
            Col::Str(a) => Val::Str(format!("(select {a} {i})")),
            Col::Obj(fs) => Val::Obj(fs.iter().map(|(n, c)| (n.clone(), c.select(i))).collect()),
        }
    }

    fn conforms(&self, ty: &Ty) -> bool {
        match (self, ty) {
            (Col::Num(_), Ty::Number) | (Col::Bool(_), Ty::Boolean) | (Col::Str(_), Ty::String) => {
                true
            }
            (Col::Obj(cs), Ty::Object(ts)) => {
                cs.len() == ts.len()
                    && ts.iter().all(|(n, t)| {
                        cs.iter()
                            .find(|(m, _)| m == n)
                            .is_some_and(|(_, c)| c.conforms(t))
                    })
            }
            _ => false,
        }
    }
}

/// Does the value contain an array anywhere (so that it can alias one)?
fn val_has_array(v: &Val) -> bool {
    match v {
        Val::Arr { .. } => true,
        Val::Obj(fs) => fs.iter().any(|(_, v)| val_has_array(v)),
        Val::Opt { val, .. } => val_has_array(val),
        Val::Union { variants, .. } => variants
            .iter()
            .any(|(_, fs)| fs.iter().any(|(_, v)| val_has_array(v))),
        _ => false,
    }
}

/// A literal as an SMT term.
fn lit_term(l: &Lit) -> String {
    match l {
        Lit::Str(units) => smt_string(units),
        Lit::Int(n) if *n < 0 => format!("(- {})", n.unsigned_abs()),
        Lit::Int(n) => n.to_string(),
    }
}

/// The SMT term of a scalar value (a tag).
fn scalar_term(v: &Val) -> Option<&str> {
    match v {
        Val::Num(t) | Val::Int(t) | Val::Str(t) | Val::Bool(t) => Some(t),
        _ => None,
    }
}

/// Large JSDoc integer literals are rounded to binary64 even in a type.
fn large_literal(lit: &Lit) -> bool {
    matches!(lit, Lit::Int(n) if n.unsigned_abs() > float::MAX_EXACT as u64)
}

fn literal_eq(v: &Val, lit: &Lit, float: bool) -> String {
    let t = scalar_term(v).expect("scalar");
    match (lit, v) {
        (Lit::Int(n), Val::Num(_)) if float => format!("(fp.eq {t} {})", fp_literal(*n as f64)),
        (Lit::Int(n), Val::Int(_)) if float && large_literal(lit) => {
            format!("(fp.eq {} {})", numt(true, v), fp_literal(*n as f64))
        }
        (Lit::Int(_), Val::Num(_)) => format!("(= {t} (to_real {}))", lit_term(lit)),
        _ => format!("(= {t} {})", lit_term(lit)),
    }
}

/// `v` is one of `lits`.
fn member_of(v: &Val, lits: &[Lit], float: bool) -> String {
    let alts: Vec<String> = lits.iter().map(|l| literal_eq(v, l, float)).collect();
    match alts.as_slice() {
        [one] => one.clone(),
        _ => format!("(or {})", alts.join(" ")),
    }
}

fn and2(a: &str, b: &str) -> String {
    match (a, b) {
        ("true", _) => b.to_string(),
        (_, "true") => a.to_string(),
        _ => format!("(and {a} {b})"),
    }
}

fn show_lits(lits: &[Lit]) -> String {
    lits.iter()
        .map(|l| match l {
            Lit::Str(units) => {
                let mut s = String::from("\"");
                for c in char::decode_utf16(units.iter().copied()) {
                    match c {
                        Ok(c) => s.extend(c.escape_debug()),
                        Err(e) => s.push_str(&format!("\\u{:04X}", e.unpaired_surrogate())),
                    }
                }
                s.push('"');
                s
            }
            Lit::Int(n) => n.to_string(),
        })
        .collect::<Vec<_>>()
        .join(" | ")
}

/// `x`, `p.x`, `p.x.y`: how an expression is named in messages.
fn path_of(e: &Expr, links: &[(String, bool)]) -> Option<String> {
    let mut path = match &e.kind {
        ExprKind::Var(n) => n.clone(),
        ExprKind::Field(o, f) => format!("{}.{f}", path_of(o, &[])?),
        ExprKind::OptField(o, links) => path_of(o, links)?,
        _ => return None,
    };
    for (name, optional) in links {
        path.push_str(if *optional { "?." } else { "." });
        path.push_str(name);
    }
    Some(path)
}

/// Every character of a `String` term is a UTF-16 code unit (<= 0xFFFF).
/// SMT-LIB strings hold Unicode code points, so without this fact a model
/// could use characters JavaScript cannot represent in one unit.
fn bmp_only(term: &str) -> String {
    format!("(str.in_re {term} (re.* (re.range \"\\u{{0}}\" \"\\u{{ffff}}\")))")
}

/// A string literal (UTF-16 code units) as an SMT-LIB 2.6 string literal.
fn smt_string(units: &[u16]) -> String {
    let mut out = String::from("\"");
    for &u in units {
        match u {
            0x22 => out.push_str("\"\""),
            0x20..=0x7e if u != 0x5c => out.push(u as u8 as char),
            _ => out.push_str(&format!("\\u{{{u:x}}}")),
        }
    }
    out.push('"');
    out
}

/// The surface type of a value, to declare a fresh one of the same shape.
fn ty_of(v: &Val) -> Ty {
    match v {
        Val::Num(_) | Val::Int(_) => Ty::Number,
        Val::Bool(_) => Ty::Boolean,
        Val::Arr { elem, .. } => Ty::Array(Box::new(elem.ty())),
        Val::Str(_) => Ty::String,
        Val::Obj(fs) => Ty::Object(fs.iter().map(|(n, v)| (n.clone(), ty_of(v))).collect()),
        Val::Opt { val, absent, .. } => absent.wrap(ty_of(val)),
        // Only reachable when a bare nullish literal is stored somewhere untyped.
        Val::Absent(_) => Ty::Void,
        Val::Union {
            tag_name, variants, ..
        } => Ty::Union {
            tag: tag_name.clone(),
            variants: variants
                .iter()
                .map(|(lit, fs)| Variant {
                    lit: lit.clone(),
                    fields: fs.iter().map(|(n, v)| (n.clone(), ty_of(v))).collect(),
                })
                .collect(),
        },
    }
}

/// Does `v` have exactly the shape of `ty`?
fn conforms(v: &Val, ty: &Ty) -> bool {
    match (v, ty) {
        (Val::Num(_) | Val::Int(_), Ty::Number)
        | (Val::Bool(_), Ty::Boolean)
        | (Val::Str(_), Ty::String) => true,
        (Val::Arr { elem, .. }, Ty::Array(t)) => elem.conforms(t),
        (Val::Obj(vs), Ty::Object(ts)) => {
            vs.len() == ts.len()
                && ts.iter().all(|(n, t)| {
                    vs.iter()
                        .find(|(m, _)| m == n)
                        .is_some_and(|(_, v)| conforms(v, t))
                })
        }
        _ => false,
    }
}

/// A record's declaration order has no bearing on property access. Match
/// each name exactly once, including inside a discriminated union.
fn ite_fields(
    float: bool,
    c: &str,
    left: Vec<(String, Val)>,
    mut right: Vec<(String, Val)>,
    line: Line,
) -> R<Vec<(String, Val)>> {
    let mismatch = "both branches of `?:` must build the same object type";
    if left.len() != right.len() {
        return err(line, mismatch);
    }
    let mut out = Vec::with_capacity(left.len());
    for (name, a) in left {
        let Some(i) = right.iter().position(|(n, _)| *n == name) else {
            return err(line, mismatch);
        };
        let (_, b) = right.swap_remove(i);
        out.push((name, ite(float, c, a, b, line)?));
    }
    Ok(out)
}

/// `c ? a : b` as a term; objects are merged field by field.
fn ite(float: bool, c: &str, a: Val, b: Val, line: Line) -> R<Val> {
    Ok(match (a, b) {
        (Val::Absent(x), Val::Absent(y)) if x == y => Val::Absent(x),
        // Merge one absence kind at a time. If a branch is already nullable
        // and the other is undefined (e.g. x != null ? x : undefined), keep
        // the two flags separate until the destination type is checked.
        (a @ (Val::Opt { .. } | Val::Absent(_)), b)
        | (a, b @ (Val::Opt { .. } | Val::Absent(_))) => {
            let optional = |v: &Val| {
                matches!(
                    v,
                    Val::Opt {
                        absent: Absence::Undefined,
                        ..
                    } | Val::Absent(Absence::Undefined)
                )
            };
            let absent = if optional(&a) || optional(&b) {
                Absence::Undefined
            } else {
                Absence::Null
            };
            let split = |v: Val| match v {
                Val::Opt {
                    some,
                    val,
                    absent: k,
                } if k == absent => (some, Some(*val)),
                Val::Absent(k) if k == absent => ("false".to_string(), None),
                v => ("true".to_string(), Some(v)),
            };
            let ((sa, va), (sb, vb)) = (split(a), split(b));
            let val = match (va, vb) {
                (Some(x), Some(y)) => ite(float, c, x, y, line)?,
                (Some(x), None) => x,
                (None, Some(y)) => y,
                (None, None) => unreachable!("handled above"),
            };
            let some = if sa == sb {
                sa
            } else {
                format!("(ite {c} {sa} {sb})")
            };
            Val::optional(some, absent, val)
        }
        (
            Val::Union {
                tag_name,
                tag: ta,
                variants: va,
            },
            Val::Union {
                tag_name: tag_name_b,
                tag: tb,
                variants: mut vb,
            },
        ) if tag_name == tag_name_b && va.len() == vb.len() => {
            let mut variants = Vec::with_capacity(va.len());
            for (lit, fa) in va {
                let Some(i) = vb.iter().position(|(other, _)| *other == lit) else {
                    return err(line, "both branches of `?:` must have the same union tags");
                };
                let (_, fb) = vb.swap_remove(i);
                variants.push((lit, ite_fields(float, c, fa, fb, line)?));
            }
            Val::Union {
                tag_name,
                tag: Box::new(ite(float, c, *ta, *tb, line)?),
                variants,
            }
        }
        (Val::Int(a), Val::Int(b)) => Val::Int(format!("(ite {c} {a} {b})")),
        (a @ (Val::Int(_) | Val::Num(_)), b @ (Val::Int(_) | Val::Num(_))) => {
            Val::Num(format!("(ite {c} {} {})", numt(float, &a), numt(float, &b)))
        }
        (Val::Bool(a), Val::Bool(b)) => Val::Bool(format!("(ite {c} {a} {b})")),
        (Val::Str(a), Val::Str(b)) => Val::Str(format!("(ite {c} {a} {b})")),
        (Val::Obj(fa), Val::Obj(fb)) => Val::Obj(ite_fields(float, c, fa, fb, line)?),
        _ => {
            return err(
                line,
                "both branches of `?:` must have the same type (number, boolean, string or object of those)",
            );
        }
    })
}

#[derive(Clone, Default)]
struct State {
    env: HashMap<String, Val>,
    /// The quantified body is being rendered a second time after all its
    /// side conditions were emitted for the arbitrary index in the probe.
    replay_quantifier: bool,
    /// Facts assumed on this path (SMT Bool terms).
    path: Vec<String>,
    /// Value of `result` while checking `@ensures`. A constructor first
    /// builds its object here, out of reach of user variables.
    result: Option<Val>,
    /// Parameter values on entry: what `@ensures` sees, since a reassigned
    /// parameter is invisible to the caller.
    entry: HashMap<String, Val>,
    /// Variables bound to a freshly built array (or object holding one):
    /// nothing else names that array, so it can be mutated in place.
    owned: HashSet<String>,
}

impl State {
    // Abrupt exits bypass EndScope. Preserve mutations of outer variables,
    // but do not let a body's locals reach the for-update or the next block.
    fn leave_iteration(&mut self, visible: &HashSet<String>) {
        self.env.retain(|name, _| visible.contains(name));
        self.owned.retain(|name| visible.contains(name));
    }
}

struct Gen<'m> {
    funcs: &'m HashMap<&'m str, &'m Function>,
    function: String,
    decls: Vec<String>,
    watch: Vec<(String, String)>,
    obligations: Vec<Obligation>,
    fresh: usize,
    /// While true, side conditions (bounds, division) are not emitted. Used
    /// when instantiating a callee's contract, whose well-formedness is the
    /// callee's own business.
    assume_mode: bool,
    /// IEEE 754 mode: `number` is `Float64` instead of `Real`.
    float: bool,
    /// The loops being executed, innermost last, for `break` / `continue`.
    loops: Vec<LoopFrame>,
    /// The functions in this function's call cycle (empty if not recursive).
    scc: HashSet<String>,
    /// The function's own `@decreases` and its value at entry.
    entry_measure: Option<(Expr, Val)>,
    /// Contracts currently being instantiated. A call in a contract can
    /// depend on other contracts, but a cycle has no finite expansion.
    expanding: HashSet<String>,
}

/// What `break` and `continue` need to know about the enclosing loop.
struct LoopFrame {
    invariants: Vec<Expr>,
    /// Bindings visible to the update, invariants and code after a break.
    visible: HashSet<String>,
    /// The `@decreases` measure and its value at the start of the iteration.
    decreases: Option<(Expr, Val)>,
    /// Names whose float representation must stay exact across iterations.
    exact_counters: Vec<String>,
    /// The `for` update, run on every `continue`.
    step: Vec<Stmt>,
    line: Line,
    /// States at each `break`, to continue after the loop from.
    breaks: Vec<State>,
}

impl<'m> Gen<'m> {
    fn new(funcs: &'m HashMap<&'m str, &'m Function>, f: &Function, float: bool) -> Self {
        Gen {
            float,
            funcs,
            function: f.name.clone(),
            decls: Vec::new(),
            watch: Vec::new(),
            obligations: Vec::new(),
            fresh: 0,
            assume_mode: false,
            loops: Vec::new(),
            scc: scc_of(&f.name, funcs),
            entry_measure: None,
            expanding: HashSet::new(),
        }
    }

    fn run(mut self, f: &Function, body: &[Stmt]) -> R<Vec<Obligation>> {
        let mut st = State::default();
        for (name, ty) in &f.params {
            let smt = format!("p_{name}");
            let int = *ty == Ty::Number && !self.float && states_integer(&f.requires, name);
            let v = self.declare_val(ty, &smt, name, &mut st.path, int, true, f.line)?;
            st.env.insert(name.clone(), v);
        }
        st.entry = st.env.clone();
        // Preconditions are checked for well-formedness left to right, then assumed.
        for req in &f.requires {
            let c = self.eval_bool(req, &mut st)?;
            st.path.push(c);
        }
        if let Some(d) = &f.decreases
            && !self.scc.is_empty()
        {
            let m = self.measure(d, &mut st)?;
            self.entry_measure = Some((d.clone(), m));
        }
        self.exec(body, st, f)?;
        Ok(self.obligations)
    }

    /// Declare solver constants for a value of type `ty`, named after `smt`.
    /// `int` makes a top-level number an Int; `watch` shows it in
    /// counterexamples as `display`.
    #[allow(clippy::too_many_arguments)]
    fn declare_val(
        &mut self,
        ty: &Ty,
        smt: &str,
        display: &str,
        path: &mut Vec<String>,
        int: bool,
        watch: bool,
        line: Line,
    ) -> R<Val> {
        let decl = |this: &mut Self, sort: &str| {
            this.decls.push(format!("(declare-const {smt} {sort})"));
            if watch {
                this.watch.push((display.to_string(), smt.to_string()));
            }
        };
        Ok(match ty {
            Ty::Number if int => {
                decl(self, "Int");
                if self.float {
                    path.push(float::exact_range(smt));
                }
                Val::Int(smt.to_string())
            }
            Ty::Number => {
                decl(self, if self.float { FLOAT64 } else { "Real" });
                Val::Num(smt.to_string())
            }
            Ty::Boolean => {
                decl(self, "Bool");
                Val::Bool(smt.to_string())
            }
            Ty::String => {
                decl(self, "String");
                path.push(bmp_only(smt));
                if self.float {
                    path.push(format!("(< (str.len {smt}) {})", float::MAX_EXACT));
                }
                Val::Str(smt.to_string())
            }
            Ty::Array(elem) => {
                let len = format!("{smt}__len");
                let elem = self.declare_col(elem, smt, path, line)?;
                self.decls.push(format!("(declare-const {len} Int)"));
                path.push(format!("(>= {len} 0)"));
                if self.float {
                    path.push(format!("(<= {len} {})", float::MAX_ARRAY_LENGTH));
                }
                if watch {
                    self.watch.push((format!("{display}.length"), len.clone()));
                }
                Val::Arr { elem, len }
            }
            Ty::Object(fields) => {
                let mut out = Vec::new();
                for (f, fty) in fields {
                    let v = self.declare_val(
                        fty,
                        &format!("{smt}__{f}"),
                        &format!("{display}.{f}"),
                        path,
                        false,
                        watch,
                        line,
                    )?;
                    out.push((f.clone(), v));
                }
                Val::Obj(out)
            }
            Ty::Void => return err(line, "a value of type void"),
            Ty::Optional(inner) | Ty::Nullable(inner) => {
                let absent = Absence::of(ty).expect("optional or nullable");
                let some = format!("{smt}~set");
                self.decls.push(format!("(declare-const {some} Bool)"));
                if watch {
                    self.watch
                        .push((format!("{display} is not {}", absent.name()), some.clone()));
                }
                let val = self.declare_val(inner, smt, display, path, false, watch, line)?;
                Val::optional(some, absent, val)
            }
            Ty::Lits(lits) => {
                // TypeScript's numeric literal type 0 admits both signs of zero.
                let v = if self.float
                    && (lits.contains(&Lit::Int(0)) || lits.iter().any(large_literal))
                {
                    decl(self, FLOAT64);
                    Val::Num(smt.to_string())
                } else if matches!(lits.first(), Some(Lit::Int(_))) {
                    decl(self, "Int");
                    Val::Int(smt.to_string())
                } else {
                    decl(self, "String");
                    Val::Str(smt.to_string())
                };
                path.push(member_of(&v, lits, self.float));
                v
            }
            Ty::Union { tag, variants } => {
                let lits: Vec<Lit> = variants.iter().map(|v| v.lit.clone()).collect();
                // Rounding can collapse two distinct tags into the same double.
                if self.float && lits.iter().any(large_literal) {
                    return err(
                        line,
                        "numeric union tags must be within ±2^53 in --float mode",
                    );
                }
                let tag_val = self.declare_val(
                    &Ty::Lits(lits),
                    &format!("{smt}__{tag}"),
                    &format!("{display}.{tag}"),
                    path,
                    false,
                    watch,
                    line,
                )?;
                let mut vs = Vec::new();
                for (i, v) in variants.iter().enumerate() {
                    let mut fields = Vec::new();
                    for (f, fty) in &v.fields {
                        let val = self.declare_val(
                            fty,
                            &format!("{smt}~{i}__{f}"),
                            &format!("{display}.{f}"),
                            path,
                            false,
                            watch,
                            line,
                        )?;
                        fields.push((f.clone(), val));
                    }
                    vs.push((v.lit.clone(), fields));
                }
                Val::Union {
                    tag_name: tag.clone(),
                    tag: Box::new(tag_val),
                    variants: vs,
                }
            }
        })
    }

    /// A fresh, unconstrained value of type `ty` (apart from what the type
    /// itself guarantees).
    fn fresh_val(&mut self, ty: &Ty, path: &mut Vec<String>, line: Line) -> R<Val> {
        self.fresh += 1;
        let name = format!("u{}", self.fresh);
        self.declare_val(ty, &name, "", path, false, false, line)
    }

    /// Declare the columns of an array of `ty` elements.
    fn declare_col(&mut self, ty: &Ty, smt: &str, path: &mut Vec<String>, line: Line) -> R<Col> {
        let num = if self.float { FLOAT64 } else { "Real" };
        let decl = |this: &mut Self, sort: &str| {
            this.decls
                .push(format!("(declare-const {smt} (Array Int {sort}))"));
        };
        Ok(match ty {
            Ty::Number => {
                decl(self, num);
                Col::Num(smt.to_string())
            }
            Ty::Boolean => {
                decl(self, "Bool");
                Col::Bool(smt.to_string())
            }
            Ty::String => {
                decl(self, "String");
                let value = format!("(select {smt} ix)");
                let mut valid = bmp_only(&value);
                if self.float {
                    valid = format!("(and {valid} (< (str.len {value}) {}))", float::MAX_EXACT);
                }
                path.push(format!("(forall ((ix Int)) {valid})"));
                Col::Str(smt.to_string())
            }
            Ty::Object(fields) => {
                let mut out = Vec::new();
                for (f, fty) in fields {
                    out.push((
                        f.clone(),
                        self.declare_col(fty, &format!("{smt}__{f}"), path, line)?,
                    ));
                }
                Col::Obj(out)
            }
            Ty::Array(_)
            | Ty::Void
            | Ty::Optional(_)
            | Ty::Nullable(_)
            | Ty::Lits(_)
            | Ty::Union { .. } => {
                return err(
                    line,
                    "array elements must be number, boolean, string or plain objects of those",
                );
            }
        })
    }

    /// The array whose every element is `v` (an SMT constant array).
    fn col_filled(&self, v: &Val, line: Line) -> R<Col> {
        let num = if self.float { FLOAT64 } else { "Real" };
        let k = |sort: &str, t: &str| format!("((as const (Array Int {sort})) {t})");
        Ok(match v {
            Val::Num(_) | Val::Int(_) => Col::Num(k(num, &numt(self.float, v))),
            Val::Bool(t) => Col::Bool(k("Bool", t)),
            Val::Str(t) => Col::Str(k("String", t)),
            Val::Obj(fs) => Col::Obj(
                fs.iter()
                    .map(|(n, v)| Ok((n.clone(), self.col_filled(v, line)?)))
                    .collect::<R<Vec<_>>>()?,
            ),
            Val::Arr { .. } => {
                return err(line, "arrays of arrays are not supported");
            }
            Val::Opt { .. } | Val::Absent(_) | Val::Union { .. } => {
                return err(
                    line,
                    "array elements cannot be optional, nullable or union values",
                );
            }
        })
    }

    /// An all-default array of `ty` elements (an empty array's backing store).
    fn col_default(&self, ty: &Ty, line: Line) -> R<Col> {
        fn default_val(float: bool, ty: &Ty, line: Line) -> R<Val> {
            Ok(match ty {
                Ty::Number if float => Val::Num(FP_ZERO.into()),
                Ty::Number => Val::Num("0.0".into()),
                Ty::Boolean => Val::Bool("false".into()),
                Ty::String => Val::Str("\"\"".into()),
                Ty::Object(fs) => Val::Obj(
                    fs.iter()
                        .map(|(n, t)| Ok((n.clone(), default_val(float, t, line)?)))
                        .collect::<R<Vec<_>>>()?,
                ),
                _ => {
                    return err(line, "array elements cannot be arrays or void");
                }
            })
        }
        self.col_filled(&default_val(self.float, ty, line)?, line)
    }

    /// `col` with element `i` replaced by `v`.
    fn col_store(&self, col: &Col, i: &str, v: &Val, line: Line) -> R<Col> {
        let bad = || {
            err(
                line,
                "the element does not have the array's element type (number, boolean, string or an object with the same fields)",
            )
        };
        Ok(match (col, v) {
            (Col::Num(a), Val::Num(_) | Val::Int(_)) => {
                Col::Num(format!("(store {a} {i} {})", numt(self.float, v)))
            }
            (Col::Bool(a), Val::Bool(t)) => Col::Bool(format!("(store {a} {i} {t})")),
            (Col::Str(a), Val::Str(t)) => Col::Str(format!("(store {a} {i} {t})")),
            (Col::Obj(cs), Val::Obj(vs)) if cs.len() == vs.len() => {
                let mut out = Vec::new();
                for (n, c) in cs {
                    let Some((_, fv)) = vs.iter().find(|(m, _)| m == n) else {
                        return bad();
                    };
                    out.push((n.clone(), self.col_store(c, i, fv, line)?));
                }
                Col::Obj(out)
            }
            _ => return bad(),
        })
    }

    /// An owned (freshly built, unaliased) array variable, for mutation.
    fn owned_array(&self, st: &State, name: &str, line: Line) -> R<(Col, String)> {
        let Some(Val::Arr { elem, len }) = st.env.get(name) else {
            return err(line, format!("`{name}` is not an array"));
        };
        if !st.owned.contains(name) {
            return err(
                line,
                format!(
                    "`{name}` is a parameter or an alias, and mutating it would be visible to the caller or to the other name: copy it first (`const ys = {name}.slice();`) and mutate the copy"
                ),
            );
        }
        Ok((elem.clone(), len.clone()))
    }

    /// Does `e` evaluate to something holding an array?
    fn holds_array(&mut self, e: &Expr, st: &State) -> bool {
        let saved = std::mem::replace(&mut self.assume_mode, true);
        let r = self.eval(e, &mut st.clone());
        self.assume_mode = saved;
        r.is_ok_and(|v| val_has_array(&v))
    }

    /// Is `e` a freshly built array (or object of them)? `allow_var` accepts
    /// an owned local, which is fine for `return` since nothing runs after.
    fn is_fresh(&mut self, e: &Expr, st: &State, allow_var: bool) -> bool {
        match &e.kind {
            ExprKind::Ascribe(a, _) => self.is_fresh(a, st, allow_var),
            ExprKind::ArrayLit(..) | ExprKind::ArrayFill(..) | ExprKind::Call(..) => true,
            ExprKind::Method(_, name, _) => name == "slice" || name == "split",
            ExprKind::Var(n) => allow_var && st.owned.contains(n),
            ExprKind::Object(fields) => fields
                .iter()
                .all(|(_, f)| !self.holds_array(f, st) || self.is_fresh(f, st, false)),
            _ => false,
        }
    }

    /// Does `e` possibly name an owned array (so binding it would alias it)?
    fn aliases_owned(e: &Expr, st: &State) -> bool {
        match &e.kind {
            ExprKind::Var(n) => st.owned.contains(n),
            // An annotation does not copy an array. Both ?? and ?: may pass
            // through the original reference, even under a narrowed type.
            ExprKind::Ascribe(a, _)
            | ExprKind::Field(a, _)
            | ExprKind::OptField(a, _)
            | ExprKind::Length(a) => Self::aliases_owned(a, st),
            ExprKind::Cond(_, a, b) | ExprKind::Coalesce(a, b) => {
                Self::aliases_owned(a, st) || Self::aliases_owned(b, st)
            }
            _ => false,
        }
    }

    /// Record what binding `name` to `init` (value `v`) means for ownership.
    fn claim(&mut self, name: &str, init: &Expr, v: &Val, st: &mut State, line: Line) -> R<()> {
        if !val_has_array(v) {
            st.owned.remove(name);
        } else if self.is_fresh(init, st, false) {
            st.owned.insert(name.to_string());
        } else if Self::aliases_owned(init, st) {
            return err(
                line,
                "this would make two names for one mutable array; copy it instead (`xs.slice()`)",
            );
        } else if st.owned.contains(name) {
            return err(
                line,
                format!(
                    "`{name}` is a mutable local array and must stay one: assign a freshly built array (`[]`, `xs.slice()`, a call), not an alias"
                ),
            );
        }
        Ok(())
    }

    /// A bounds-checked index into something of length `len`, as an Int term.
    fn checked_index(&mut self, i: &Val, len: &str, what: &str, st: &State, line: Line) -> String {
        match i {
            Val::Int(i) => {
                self.oblige(
                    st,
                    format!("(and (<= 0 {i}) (< {i} {len}))"),
                    format!("{what} index is within bounds"),
                    line,
                );
                i.clone()
            }
            other if self.float => {
                let i = numt(true, other);
                self.oblige(
                    st,
                    format!(
                        "(and {} (fp.leq {FP_ZERO} {i}) (fp.lt {i} {}))",
                        fp_is_int(&i),
                        numt(true, &Val::Int(len.to_string()))
                    ),
                    format!("{what} index is an integer within bounds"),
                    line,
                );
                format!("(to_int (fp.to_real {i}))")
            }
            other => {
                let i = numt(false, other);
                self.oblige(
                    st,
                    format!("(and (is_int {i}) (<= 0.0 {i}) (< {i} (to_real {len})))"),
                    format!("{what} index is an integer within bounds"),
                    line,
                );
                format!("(to_int {i})")
            }
        }
    }

    /// A non-negative integer argument (JS would count negative ones from the end).
    fn nat_arg(&mut self, v: &Val, what: &str, st: &State, line: Line) -> String {
        match v {
            Val::Int(i) => {
                self.oblige(st, format!("(<= 0 {i})"), what.to_string(), line);
                i.clone()
            }
            other if self.float => {
                let i = numt(true, other);
                self.oblige(
                    st,
                    format!("(and {} (fp.leq {FP_ZERO} {i}))", fp_is_int(&i)),
                    what.to_string(),
                    line,
                );
                format!("(to_int (fp.to_real {i}))")
            }
            other => {
                let i = numt(false, other);
                self.oblige(
                    st,
                    format!("(and (is_int {i}) (<= 0.0 {i}))"),
                    what.to_string(),
                    line,
                );
                format!("(to_int {i})")
            }
        }
    }

    fn oblige(&mut self, st: &State, goal: String, what: String, line: Line) {
        if self.assume_mode {
            return;
        }
        let mut s = String::from("(set-logic ALL)\n(set-option :produce-models true)\n");
        for d in &self.decls {
            s.push_str(d);
            s.push('\n');
        }
        for p in &st.path {
            s.push_str(&format!("(assert {p})\n"));
        }
        s.push_str(&format!("(assert (not {goal}))\n(check-sat)\n"));
        if !self.watch.is_empty() {
            let terms: Vec<&str> = self.watch.iter().map(|(_, t)| t.as_str()).collect();
            s.push_str(&format!("(get-value ({}))\n", terms.join(" ")));
        }
        self.obligations.push(Obligation {
            function: self.function.clone(),
            what,
            line,
            script: s,
            watch: self.watch.clone(),
        });
    }

    fn exec(&mut self, stmts: &[Stmt], mut st: State, f: &Function) -> R<()> {
        let Some((first, rest)) = stmts.split_first() else {
            // Fell off the end of the body.
            if f.ret != Ty::Void {
                self.oblige(
                    &st,
                    "false".into(),
                    "every path returns a value".into(),
                    f.line,
                );
            } else {
                self.check_ensures(f, &st, None, f.line)?;
            }
            return Ok(());
        };
        match first {
            Stmt::InitField { name, value, line } => {
                let v = self.eval_raw(value, &mut st)?;
                // A field cannot alias an array the caller or a later
                // constructor statement could still mutate.
                if val_has_array(&v) && !self.is_fresh(value, &st, false) {
                    return err(
                        *line,
                        format!(
                            "`this.{name}` would alias an array. Assign a fresh value such as `xs.slice()`"
                        ),
                    );
                }
                let Val::Obj(fields) = st.result.get_or_insert_with(|| Val::Obj(Vec::new())) else {
                    unreachable!("constructor builds an object")
                };
                fields.push((name.clone(), v));
                self.exec(rest, st, f)
            }
            Stmt::ReturnThis { line } => {
                let obj = st.result.take().unwrap_or_else(|| Val::Obj(Vec::new()));
                let obj = self.coerce(
                    obj,
                    &f.ret,
                    "true",
                    &mut st,
                    "the constructed object",
                    *line,
                )?;
                self.check_ensures(f, &st, Some(obj), *line)
            }
            Stmt::EndScope(names) => {
                for name in names {
                    st.env.remove(name);
                    st.owned.remove(name);
                }
                self.exec(rest, st, f)
            }
            Stmt::Let { name, init, line } => {
                if st.env.contains_key(name) {
                    return err(
                        *line,
                        format!("`{name}` shadows another variable; rename it (not supported yet)"),
                    );
                }
                let v = self.eval_raw(init, &mut st)?;
                if let Val::Absent(kind) = v {
                    let name = kind.name();
                    return err(
                        *line,
                        format!("give `{name}` a type: `let x: number | {name} = {name}`"),
                    );
                }
                self.claim(name, init, &v, &mut st, *line)?;
                st.env.insert(name.clone(), v);
                self.exec(rest, st, f)
            }
            Stmt::Store {
                name,
                index,
                value,
                line,
            } => {
                let (elem, len) = self.owned_array(&st, name, *line)?;
                let i = self.eval_numeric(index, &mut st)?;
                let v = self.eval(value, &mut st)?;
                let i = self.checked_index(
                    &i,
                    &len,
                    "array store (JS would extend the array)",
                    &st,
                    *line,
                );
                let elem = self.col_store(&elem, &i, &v, *line)?;
                st.env.insert(name.clone(), Val::Arr { elem, len });
                self.exec(rest, st, f)
            }
            Stmt::Push { name, value, line } => {
                let (elem, len) = self.owned_array(&st, name, *line)?;
                let v = self.eval(value, &mut st)?;
                if self.float {
                    self.oblige(
                        &st,
                        format!("(< {len} {})", float::MAX_ARRAY_LENGTH),
                        "array length after push is below 2^32".into(),
                        *line,
                    );
                }
                let elem = self.col_store(&elem, &len, &v, *line)?;
                let len = format!("(+ {len} 1)");
                st.env.insert(name.clone(), Val::Arr { elem, len });
                self.exec(rest, st, f)
            }
            Stmt::Pop { name, bind, line } => {
                let (elem, len) = self.owned_array(&st, name, *line)?;
                self.oblige(
                    &st,
                    format!("(> {len} 0)"),
                    "array is non-empty for pop".into(),
                    *line,
                );
                let last = format!("(- {len} 1)");
                if let Some(b) = bind {
                    if st.env.contains_key(b) {
                        return err(
                            *line,
                            format!(
                                "`{b}` shadows another variable; rename it (not supported yet)"
                            ),
                        );
                    }
                    st.env.insert(b.clone(), elem.select(&last));
                }
                st.env.insert(name.clone(), Val::Arr { elem, len: last });
                self.exec(rest, st, f)
            }
            Stmt::Assign { name, value, line } => {
                if !st.env.contains_key(name) {
                    return err(*line, format!("assignment to unknown variable `{name}`"));
                }
                let mut v = self.eval_raw(value, &mut st)?;
                // A variable that can be absent stays that way.
                if let Some(old @ Val::Opt { .. }) = st.env.get(name) {
                    let ty = ty_of(old);
                    v = self.coerce(v, &ty, "true", &mut st, "the assigned value", *line)?;
                }
                self.claim(name, value, &v, &mut st, *line)?;
                st.env.insert(name.clone(), v);
                self.exec(rest, st, f)
            }
            Stmt::If {
                cond, then, els, ..
            } => {
                let c = self.eval_bool(cond, &mut st)?;
                let mut st_then = st.clone();
                st_then.path.push(c.clone());
                self.exec(&[then.as_slice(), rest].concat(), st_then, f)?;
                st.path.push(format!("(not {c})"));
                self.exec(&[els.as_slice(), rest].concat(), st, f)
            }
            Stmt::Return { value, line } => {
                let mut v = value
                    .as_ref()
                    .map(|e| self.eval_raw(e, &mut st))
                    .transpose()?;
                if let Some(raw) = v.take() {
                    v = Some(if f.ret == Ty::Void {
                        raw
                    } else {
                        self.coerce(raw, &f.ret, "true", &mut st, "the returned value", *line)?
                    });
                }
                if let (Some(v), Some(e)) = (&v, value)
                    && val_has_array(v)
                    && !self.is_fresh(e, &st, true)
                {
                    return err(
                        *line,
                        "a returned array must be freshly built (an array you created, a call, `xs.slice(..)` or `s.split(..)`): returning a parameter would alias the caller's array",
                    );
                }
                self.check_ensures(f, &st, v, *line)
            }
            Stmt::Assert { cond, line } => {
                let c = self.eval_bool(cond, &mut st)?;
                self.oblige(&st, c.clone(), "console.assert".into(), *line);
                st.path.push(c);
                self.exec(rest, st, f)
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                step,
                line,
            } => {
                // 1. The invariants hold when the loop is reached.
                for inv in invariants {
                    let mut probe = st.clone();
                    let v = self.eval_bool(inv, &mut probe)?;
                    self.oblige(
                        &st,
                        v,
                        format!("loop invariant on line {} holds on entry", inv.line),
                        *line,
                    );
                }
                // 2. An arbitrary iteration: forget what the body changes,
                //    keep only the invariants.
                let mut head = st.clone();
                let mut exact_counters = Vec::new();
                for name in assigned(body).into_iter().chain(assigned(step)) {
                    let Some(old) = head.env.get(&name).cloned() else {
                        continue;
                    };
                    let old = &old;
                    self.fresh += 1;
                    let v = format!("v{}_{name}", self.fresh);
                    // An integer stays one only if the invariants say so,
                    // since they are all that is known about later iterations.
                    let int = matches!(old, Val::Int(_)) && states_integer(invariants, &name);
                    if self.float && int {
                        exact_counters.push(name.clone());
                    }
                    let ty = ty_of(old);
                    let val =
                        self.declare_val(&ty, &v, &name, &mut head.path, int, false, *line)?;
                    head.env.insert(name, val);
                }
                let saved = std::mem::replace(&mut self.assume_mode, true);
                for inv in invariants {
                    let v = self.eval_bool(inv, &mut head);
                    match v {
                        Ok(v) => head.path.push(v),
                        Err(e) => {
                            self.assume_mode = saved;
                            return Err(e);
                        }
                    }
                }
                self.assume_mode = saved;
                let c = self.eval_bool(cond, &mut head)?;
                // 3. The body preserves the invariants; every way of reaching
                //    the next iteration (falling off the body, `continue`)
                //    runs the `for` update first.
                let mut iter = head.clone();
                iter.path.push(c.clone());
                let measure = match decreases {
                    None => None,
                    Some(d) => {
                        let m = self.measure(d, &mut iter)?;
                        self.oblige(
                            &iter,
                            float::nonnegative(&m),
                            format!(
                                "loop measure on line {} is non-negative while the loop runs",
                                d.line
                            ),
                            *line,
                        );
                        Some((d.clone(), m))
                    }
                };
                self.loops.push(LoopFrame {
                    invariants: invariants.clone(),
                    visible: head.env.keys().cloned().collect(),
                    decreases: measure,
                    exact_counters,
                    step: step.clone(),
                    line: *line,
                    breaks: Vec::new(),
                });
                let mut body_then_continue = body.clone();
                body_then_continue.push(Stmt::Continue { line: *line });
                self.exec(&body_then_continue, iter, f)?;
                let frame = self.loops.pop().expect("loop frame pushed above");
                // 4. After the loop: invariants and the negated condition, or
                //    whatever state a `break` left behind.
                head.path.push(format!("(not {c})"));
                self.exec(rest, head, f)?;
                for b in frame.breaks {
                    self.exec(rest, b, f)?;
                }
                Ok(())
            }
            Stmt::Break { line } => {
                let Some(frame) = self.loops.last_mut() else {
                    return err(*line, "`break` outside a loop");
                };
                st.leave_iteration(&frame.visible);
                frame.breaks.push(st);
                Ok(())
            }
            Stmt::Continue { line } => {
                let Some(frame) = self.loops.last() else {
                    return err(*line, "`continue` outside a loop");
                };
                st.leave_iteration(&frame.visible);
                let mut seq = frame.step.clone();
                seq.push(Stmt::InvariantCheck {
                    invariants: frame.invariants.clone(),
                    line: frame.line,
                });
                self.exec(&seq, st, f)
            }
            Stmt::InvariantCheck { invariants, line } => {
                let counters = self
                    .loops
                    .last()
                    .expect("loop frame")
                    .exact_counters
                    .clone();
                for name in counters {
                    if let Some(Val::Num(t)) = st.env.get(&name) {
                        self.oblige(
                            &st, float::exact_counter(t),
                            format!("loop counter `{name}` remains an exact integer within ±2^53 and is not -0"),
                            *line,
                        );
                    }
                }
                for inv in invariants {
                    let mut probe = st.clone();
                    let v = self.eval_bool(inv, &mut probe)?;
                    self.oblige(
                        &st,
                        v,
                        format!("loop invariant on line {} is preserved", inv.line),
                        *line,
                    );
                }
                if let Some((d, before)) = self.loops.last().and_then(|fr| fr.decreases.clone()) {
                    let mut probe = st.clone();
                    let after = self.measure(&d, &mut probe)?;
                    self.oblige(
                        &st,
                        float::decreases(&after, &before),
                        format!("loop measure on line {} strictly decreases", d.line),
                        *line,
                    );
                }
                Ok(())
            }
        }
    }

    /// The value of a `@decreases` measure: it must be an integer.
    fn measure(&mut self, d: &Expr, st: &mut State) -> R<Val> {
        match self.eval_numeric(d, st)? {
            v @ Val::Int(_) => Ok(v),
            Val::Num(t) if self.float => {
                self.oblige(
                    st,
                    fp_is_int(&t),
                    "the @decreases measure is a finite integer".into(),
                    d.line,
                );
                Ok(Val::Num(t))
            }
            _ => err(
                d.line,
                "the @decreases measure must be an integer: state `Number.isInteger(x)` (in @requires or an @invariant) for the variables it uses",
            ),
        }
    }

    fn check_ensures(
        &mut self,
        f: &Function,
        st: &State,
        result: Option<Val>,
        line: Line,
    ) -> R<()> {
        for ens in &f.ensures {
            let mut st2 = st.clone();
            st2.env = st.entry.clone();
            st2.result = result.clone();
            let goal = self.eval_bool(ens, &mut st2)?;
            self.oblige(
                &st2,
                goal,
                format!(
                    "postcondition on line {} (returning at line {line})",
                    ens.line
                ),
                line,
            );
        }
        Ok(())
    }

    /// A number, keeping Int when it is one.
    fn eval_numeric(&mut self, e: &Expr, st: &mut State) -> R<Val> {
        match self.eval(e, st)? {
            v @ (Val::Num(_) | Val::Int(_)) => Ok(v),
            _ => err(e.line, "expected a number"),
        }
    }

    fn eval_bool(&mut self, e: &Expr, st: &mut State) -> R<String> {
        match self.eval(e, st)? {
            Val::Bool(t) => Ok(t),
            _ => err(e.line, "expected a boolean"),
        }
    }

    /// Evaluate `e` in a copy of `st` extended with `cond`; facts that the
    /// branch learned (from calls) flow back guarded by `cond`.
    fn eval_under(&mut self, e: &Expr, st: &mut State, cond: String, raw: bool) -> R<Val> {
        let mut inner = st.clone();
        inner.path.push(cond.clone());
        let before = inner.path.len();
        let v = if raw {
            self.eval_raw(e, &mut inner)?
        } else {
            self.eval(e, &mut inner)?
        };
        let learned = &inner.path[before..];
        if !learned.is_empty() {
            st.path
                .push(format!("(=> {cond} (and true {}))", learned.join(" ")));
        }
        Ok(v)
    }

    /// A definite value requires proving that every presence flag holds.
    fn eval(&mut self, e: &Expr, st: &mut State) -> R<Val> {
        let v = self.eval_raw(e, st)?;
        self.unwrap_at(v, e, &[], st)
    }

    fn unwrap_at(&mut self, v: Val, e: &Expr, links: &[(String, bool)], st: &State) -> R<Val> {
        match v {
            Val::Opt { some, val, absent } => {
                let path =
                    path_of(e, links).map_or_else(|| "the value".into(), |p| format!("`{p}`"));
                self.oblige(st, some, format!("{path} is not {}", absent.name()), e.line);
                self.unwrap_at(*val, e, links, st)
            }
            Val::Absent(k) => err(
                e.line,
                format!("`{}` cannot be used as a value here", k.name()),
            ),
            v => Ok(v),
        }
    }

    /// Field `name` of an object or discriminated union. Reading a field that
    /// only some variants have is an obligation: the tag must select one.
    fn member(&mut self, v: Val, name: &str, st: &State, line: Line) -> R<Val> {
        match v {
            Val::Obj(fs) => match fs.into_iter().find(|(n, _)| n == name) {
                Some((_, v)) => Ok(v),
                None => err(line, format!("the object has no field `{name}`")),
            },
            Val::Union {
                tag_name,
                tag,
                variants,
            } => {
                if name == tag_name {
                    return Ok(*tag);
                }
                let owners: Vec<(Lit, Val)> = variants
                    .iter()
                    .filter_map(|(l, fs)| {
                        fs.iter()
                            .find(|(n, _)| n == name)
                            .map(|(_, v)| (l.clone(), v.clone()))
                    })
                    .collect();
                if owners.is_empty() {
                    return err(
                        line,
                        format!("no variant of the union has a field `{name}`"),
                    );
                }
                if owners.len() < variants.len() {
                    let lits: Vec<Lit> = owners.iter().map(|(l, _)| l.clone()).collect();
                    self.oblige(
                        st,
                        member_of(&tag, &lits, self.float),
                        format!(
                            "`.{name}` is only read when `.{tag_name}` is {}",
                            show_lits(&lits)
                        ),
                        line,
                    );
                }
                let mut it = owners.into_iter().rev();
                let (_, mut acc) = it.next().expect("non-empty");
                for (l, v) in it {
                    acc = ite(self.float, &literal_eq(&tag, &l, self.float), v, acc, line)?;
                }
                Ok(acc)
            }
            Val::Str(t) if name == "length" => Ok(Val::Int(format!("(str.len {t})"))),
            Val::Arr { len, .. } if name == "length" => Ok(Val::Int(len)),
            _ => err(line, format!("`.{name}` is only supported on objects")),
        }
    }

    /// Strict equality tests the kind of absence as well as the payload.
    fn opt_eq(&self, a: &Val, b: &Val, line: Line) -> R<String> {
        Ok(match (a, b) {
            (Val::Absent(k), v) | (v, Val::Absent(k)) => v.is_absent(Some(*k)),
            (Val::Opt { some, absent, val }, v) | (v, Val::Opt { some, absent, val }) => {
                format!(
                    "(ite {some} {} {})",
                    self.opt_eq(val, v, line)?,
                    v.is_absent(Some(*absent))
                )
            }
            _ => self.scalar_eq(a, b, line)?,
        })
    }

    fn scalar_eq(&self, a: &Val, b: &Val, line: Line) -> R<String> {
        Ok(match (a, b) {
            (Val::Int(x), Val::Int(y))
            | (Val::Str(x), Val::Str(y))
            | (Val::Bool(x), Val::Bool(y)) => {
                format!("(= {x} {y})")
            }
            (x @ (Val::Num(_) | Val::Int(_)), y @ (Val::Num(_) | Val::Int(_))) => {
                let (x, y) = (numt(self.float, x), numt(self.float, y));
                if self.float {
                    format!("(fp.eq {x} {y})")
                } else {
                    format!("(= {x} {y})")
                }
            }
            _ => {
                return err(
                    line,
                    "`===` against a possibly-absent value is only supported on numbers, booleans and strings",
                );
            }
        })
    }

    /// Fix the shape of `v` to the declared type `ty`: wrap a value as
    /// present, fill in absent optional fields, and prove that literal-union
    /// members and possibly-absent values fit (`guard` is what is known to
    /// hold where `v` is actually looked at).
    fn coerce(
        &mut self,
        v: Val,
        ty: &Ty,
        guard: &str,
        st: &mut State,
        what: &str,
        line: Line,
    ) -> R<Val> {
        let bad = || {
            err(
                line,
                format!(
                    "{what} does not have the declared type (an object literal must have exactly the declared fields, and a union needs a literal tag)"
                ),
            )
        };
        let allowed = Absence::of(ty);
        match v {
            Val::Opt { some, val, absent } if Some(absent) != allowed => {
                self.oblige_if(
                    st,
                    guard,
                    some,
                    format!(
                        "{what} is not {} (the declared type does not allow it)",
                        absent.name()
                    ),
                    line,
                );
                return self.coerce(*val, ty, guard, st, what, line);
            }
            Val::Absent(k) if Some(k) != allowed => {
                return err(
                    line,
                    format!(
                        "{what} is `{}`, but the declared type does not allow it",
                        k.name()
                    ),
                );
            }
            _ => {}
        }
        if let Ty::Optional(inner) | Ty::Nullable(inner) = ty {
            let (some, payload) = match v {
                Val::Absent(_) => ("false".into(), self.fresh_val(inner, &mut st.path, line)?),
                Val::Opt { some, val, .. } => {
                    let g = and2(guard, &some);
                    let val = self.coerce(*val, inner, &g, st, what, line)?;
                    (some, val)
                }
                v => ("true".into(), self.coerce(v, inner, guard, st, what, line)?),
            };
            return Ok(Val::optional(
                some,
                allowed.expect("optional or nullable"),
                payload,
            ));
        }
        match (ty, v) {
            (Ty::Number, v @ (Val::Num(_) | Val::Int(_)))
            | (Ty::Boolean, v @ Val::Bool(_))
            | (Ty::String, v @ Val::Str(_)) => Ok(v),
            (Ty::Lits(lits), v @ (Val::Str(_) | Val::Int(_) | Val::Num(_))) => {
                let int = matches!(lits.first(), Some(Lit::Int(_)));
                if int == matches!(v, Val::Str(_)) {
                    return bad();
                }
                self.oblige_if(
                    st,
                    guard,
                    member_of(&v, lits, self.float),
                    format!("{what} is one of {}", show_lits(lits)),
                    line,
                );
                Ok(v)
            }
            (Ty::Array(t), v @ Val::Arr { .. }) if conforms(&v, &Ty::Array(t.clone())) => Ok(v),
            (Ty::Object(fts), Val::Obj(vs)) => Ok(Val::Obj(
                self.coerce_fields(vs, fts, guard, st, what, line)?,
            )),
            (
                Ty::Union { tag, variants },
                Val::Union {
                    tag_name,
                    tag: tv,
                    variants: vvs,
                },
            ) => {
                if tag_name != *tag
                    || vvs.len() != variants.len()
                    || !variants
                        .iter()
                        .all(|v| vvs.iter().any(|(l, _)| *l == v.lit))
                {
                    return bad();
                }
                let mut out = Vec::new();
                for var in variants {
                    let (_, fs) = vvs.iter().find(|(l, _)| *l == var.lit).expect("checked");
                    let fs = self.coerce_fields(fs.clone(), &var.fields, guard, st, what, line)?;
                    out.push((var.lit.clone(), fs));
                }
                Ok(Val::Union {
                    tag_name,
                    tag: tv,
                    variants: out,
                })
            }
            (Ty::Union { tag, variants }, Val::Obj(mut vs)) => {
                let Some(pos) = vs.iter().position(|(n, _)| n == tag) else {
                    return bad();
                };
                let (_, tv) = vs.remove(pos);
                let Some(t) = scalar_term(&tv).map(str::to_string) else {
                    return bad();
                };
                let Some(chosen) = variants.iter().position(|v| lit_term(&v.lit) == t) else {
                    return err(
                        line,
                        format!(
                            "{what}: the `{tag}` of an object built for a union must be one of its literal tags ({})",
                            show_lits(&variants.iter().map(|v| v.lit.clone()).collect::<Vec<_>>())
                        ),
                    );
                };
                let mut out = Vec::new();
                for (i, var) in variants.iter().enumerate() {
                    let fs = if i == chosen {
                        self.coerce_fields(
                            std::mem::take(&mut vs),
                            &var.fields,
                            guard,
                            st,
                            what,
                            line,
                        )?
                    } else {
                        let mut fs = Vec::new();
                        for (f, fty) in &var.fields {
                            fs.push((f.clone(), self.fresh_val(fty, &mut st.path, line)?));
                        }
                        fs
                    };
                    out.push((var.lit.clone(), fs));
                }
                Ok(Val::Union {
                    tag_name: tag.clone(),
                    tag: Box::new(tv),
                    variants: out,
                })
            }
            _ => bad(),
        }
    }

    /// The fields of an object against its declared fields: exactly those,
    /// except that absent ones may be left out when optional.
    fn coerce_fields(
        &mut self,
        mut vs: Vec<(String, Val)>,
        fts: &[(String, Ty)],
        guard: &str,
        st: &mut State,
        what: &str,
        line: Line,
    ) -> R<Vec<(String, Val)>> {
        let mut out = Vec::new();
        for (n, fty) in fts {
            let fv = match vs.iter().position(|(m, _)| m == n) {
                Some(i) => vs.remove(i).1,
                None if matches!(fty, Ty::Optional(_)) => Val::Absent(Absence::Undefined),
                None => {
                    return err(line, format!("{what} is missing the field `{n}`"));
                }
            };
            out.push((
                n.clone(),
                self.coerce(fv, fty, guard, st, &format!("{what}.{n}"), line)?,
            ));
        }
        if let Some((n, _)) = vs.first() {
            return err(
                line,
                format!("{what} has a field `{n}` that the declared type does not have"),
            );
        }
        Ok(out)
    }

    /// [`Self::oblige`] for a fact that only matters where `guard` holds.
    fn oblige_if(&mut self, st: &State, guard: &str, goal: String, what: String, line: Line) {
        let goal = if guard == "true" {
            goal
        } else {
            format!("(=> {guard} {goal})")
        };
        self.oblige(st, goal, what, line);
    }

    fn eval_raw(&mut self, e: &Expr, st: &mut State) -> R<Val> {
        let line = e.line;
        Ok(match &e.kind {
            ExprKind::Undef => Val::Absent(Absence::Undefined),
            ExprKind::Null => Val::Absent(Absence::Null),
            ExprKind::Ascribe(a, ty) => {
                let v = self.eval_raw(a, st)?;
                self.coerce(v, ty, "true", st, "the value", line)?
            }
            ExprKind::OptField(o, links) => {
                let mut value = self.eval_raw(o, st)?;
                let mut inner = st.clone();
                let mut active = "true".to_string();
                for (i, (name, optional)) in links.iter().enumerate() {
                    let receiver = if *optional {
                        let Some((some, payload)) = value.into_present() else {
                            return Ok(Val::Absent(Absence::Undefined));
                        };
                        active = and2(&active, &some);
                        inner.path.push(some);
                        payload
                    } else {
                        self.unwrap_at(value, o, &links[..i], &inner)?
                    };
                    value = self.member(receiver, name, &inner, line)?;
                }
                if active == "true" {
                    value
                } else {
                    Val::optional(active, Absence::Undefined, value)
                }
            }
            ExprKind::Coalesce(a, b) => match self.eval_raw(a, st)?.into_present() {
                None => self.eval_raw(b, st)?,
                Some((some, payload)) if some == "true" => payload,
                Some((some, payload)) => {
                    let r = self.eval_under(b, st, format!("(not {some})"), true)?;
                    ite(self.float, &some, payload, r, line)?
                }
            },
            ExprKind::TypeIs(a, name) => {
                let v = self.eval_raw(a, st)?;
                Val::Bool(v.type_is(name))
            }
            ExprKind::Num(v)
                if v.fract() == 0.0
                    && (v.abs() < 9.0e15 || (self.float && v.abs() <= float::MAX_EXACT as f64))
                    && !v.is_sign_negative() =>
            {
                Val::Int(format!("{}", *v as i64))
            }
            ExprKind::Num(v) if self.float => Val::Num(fp_literal(*v)),
            ExprKind::Num(v) if !v.is_finite() => {
                return err(
                    line,
                    "NaN and Infinity only exist in float mode (`shakeits check --float`)",
                );
            }
            ExprKind::Num(v) => Val::Num(real_literal(*v)),
            ExprKind::Bool(b) => Val::Bool(b.to_string()),
            ExprKind::Str(units) => Val::Str(smt_string(units)),
            ExprKind::Var(n) => match st.env.get(n) {
                Some(v) => v.clone(),
                None => return err(line, format!("unknown variable `{n}`")),
            },
            ExprKind::Result => match &st.result {
                Some(v) => v.clone(),
                None => return err(line, "`result` used where there is no return value"),
            },
            ExprKind::Length(a) => match self.eval(a, st)? {
                Val::Arr { len, .. } => Val::Int(len),
                Val::Str(t) => Val::Int(format!("(str.len {t})")),
                Val::Obj(fs) => match fs.into_iter().find(|(n, _)| n == "length") {
                    Some((_, v)) => v,
                    None => return err(line, "this object has no field `length`"),
                },
                _ => return err(line, "`.length` is only supported on arrays and string"),
            },
            ExprKind::Field(o, name) => {
                let v = self.eval(o, st)?;
                self.member(v, name, st, line)?
            }
            ExprKind::Object(fields) => {
                let mut out = Vec::new();
                for (n, e) in fields {
                    let v = self.eval_raw(e, st)?;
                    if val_has_array(&v) && Self::aliases_owned(e, st) {
                        return err(
                            line,
                            "storing a mutable local array in an object would alias it; use `xs.slice()`",
                        );
                    }
                    out.push((n.clone(), v));
                }
                Val::Obj(out)
            }
            ExprKind::Method(o, name, args) => self.method(o, name, args, st, line)?,
            ExprKind::ArrayLit(es, ty) => {
                let mut vals = Vec::new();
                for e in es {
                    vals.push(self.eval(e, st)?);
                }
                let len = vals.len().to_string();
                let mut elem = match (vals.first(), ty) {
                    (Some(v), _) => self.col_filled(v, line)?,
                    (None, Some(Ty::Array(t))) => self.col_default(t, line)?,
                    _ => {
                        return err(
                            line,
                            "the type of an empty array is unknown here: write `const xs: number[] = []`",
                        );
                    }
                };
                for (k, v) in vals.iter().enumerate() {
                    elem = self.col_store(&elem, &k.to_string(), v, line)?;
                }
                Val::Arr { elem, len }
            }
            ExprKind::ArrayFill(n, v) => {
                let n = self.eval_numeric(n, st)?;
                let n = self.nat_arg(&n, "array length is a non-negative integer", st, line);
                self.oblige(
                    st,
                    format!("(<= {n} 4294967295)"),
                    "array length is below 2^32".into(),
                    line,
                );
                let v = self.eval(v, st)?;
                Val::Arr {
                    elem: self.col_filled(&v, line)?,
                    len: n,
                }
            }
            ExprKind::Index(a, i) => match self.eval(a, st)? {
                Val::Arr { elem, len } => {
                    let i = self.eval_numeric(i, st)?;
                    let i = self.checked_index(&i, &len, "array", st, line);
                    elem.select(&i)
                }
                Val::Str(s) => {
                    let i = self.eval_numeric(i, st)?;
                    let i = self.checked_index(&i, &format!("(str.len {s})"), "string", st, line);
                    Val::Str(format!("(str.at {s} {i})"))
                }
                _ => return err(line, "indexing is only supported on arrays and string"),
            },
            ExprKind::IsInteger(a) => match self.eval_numeric(a, st)? {
                Val::Int(_) => Val::Bool("true".into()),
                v if self.float => Val::Bool(fp_is_int(&numt(true, &v))),
                v => Val::Bool(format!("(is_int {})", numt(false, &v))),
            },
            // A real is never NaN and always finite.
            ExprKind::IsNaN(a) => match self.eval_numeric(a, st)? {
                v @ Val::Num(_) if self.float => {
                    Val::Bool(format!("(fp.isNaN {})", numt(true, &v)))
                }
                _ => Val::Bool("false".into()),
            },
            ExprKind::IsFinite(a) => match self.eval_numeric(a, st)? {
                v @ Val::Num(_) if self.float => {
                    let x = numt(true, &v);
                    Val::Bool(format!("(not (or (fp.isNaN {x}) (fp.isInfinite {x})))"))
                }
                _ => Val::Bool("true".into()),
            },
            // `-0` is not the same double as `0`.
            ExprKind::Unary(UnOp::Neg, a) => match self.eval_numeric(a, st)? {
                Val::Int(t) if self.float => float::negate(t),
                Val::Int(t) => Val::Int(format!("(- {t})")),
                v if self.float => Val::Num(format!("(fp.neg {})", numt(true, &v))),
                v => Val::Num(format!("(- {})", numt(false, &v))),
            },
            ExprKind::Unary(UnOp::IsNullish, a) => Val::Bool(self.eval_raw(a, st)?.is_absent(None)),
            ExprKind::Unary(UnOp::Not, a) => Val::Bool(format!("(not {})", self.eval_bool(a, st)?)),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), l, r) => {
                let l = self.eval_bool(l, st)?;
                let guard = if *op == BinOp::Or {
                    format!("(not {l})")
                } else {
                    l.clone()
                };
                let Val::Bool(r) = self.eval_under(r, st, guard, false)? else {
                    return err(line, "expected a boolean");
                };
                let smt_op = match op {
                    BinOp::And => "and",
                    BinOp::Or => "or",
                    _ => "=>",
                };
                Val::Bool(format!("({smt_op} {l} {r})"))
            }
            ExprKind::Binary(BinOp::Rem, l, r) => {
                let lv = self.eval_numeric(l, st)?;
                let rv = self.eval_numeric(r, st)?;
                self.rem(lv, rv, st, line)?
            }
            ExprKind::Math(f, args) => {
                let mut vals = Vec::new();
                for a in args {
                    vals.push(self.eval_numeric(a, st)?);
                }
                self.math(*f, vals, st)?
            }
            ExprKind::Binary(op, l, r) => {
                let (lv, rv) = if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let (lv, rv) = (self.eval_raw(l, st)?, self.eval_raw(r, st)?);
                    if matches!(lv, Val::Opt { .. } | Val::Absent(_))
                        || matches!(rv, Val::Opt { .. } | Val::Absent(_))
                    {
                        let eq = self.opt_eq(&lv, &rv, line)?;
                        return Ok(Val::Bool(if *op == BinOp::Eq {
                            eq
                        } else {
                            format!("(not {eq})")
                        }));
                    }
                    (lv, rv)
                } else {
                    (self.eval(l, st)?, self.eval(r, st)?)
                };
                if self.float
                    && let (Val::Int(a), Val::Int(b)) = (&lv, &rv)
                    && let Some(result) = self.float_int_arithmetic(op, a, b, st, line)
                {
                    return Ok(result);
                }
                let both_int = matches!((&lv, &rv), (Val::Int(_), Val::Int(_)))
                    && !(self.float
                        && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div));
                let (lv, rv) = match (lv, rv) {
                    (Val::Int(a), Val::Int(b)) if both_int => (Val::Int(a), Val::Int(b)),
                    (a @ (Val::Int(_) | Val::Num(_)), b @ (Val::Int(_) | Val::Num(_))) => (
                        Val::Num(numt(self.float, &a)),
                        Val::Num(numt(self.float, &b)),
                    ),
                    other => other,
                };
                match (op, lv, rv) {
                    (BinOp::Div, Val::Int(a), Val::Int(b)) => {
                        self.oblige(
                            st,
                            format!("(not (= {b} 0))"),
                            "no division by zero".into(),
                            line,
                        );
                        Val::Num(format!("(/ (to_real {a}) (to_real {b}))"))
                    }
                    // `===` on doubles: NaN !== NaN and 0 === -0, which is fp.eq.
                    (BinOp::Eq | BinOp::Ne, Val::Num(a), Val::Num(b)) if self.float => {
                        let eq = format!("(fp.eq {a} {b})");
                        Val::Bool(if *op == BinOp::Eq {
                            eq
                        } else {
                            format!("(not {eq})")
                        })
                    }
                    (BinOp::Eq | BinOp::Ne, Val::Num(a), Val::Num(b))
                    | (BinOp::Eq | BinOp::Ne, Val::Int(a), Val::Int(b))
                    | (BinOp::Eq | BinOp::Ne, Val::Str(a), Val::Str(b))
                    | (BinOp::Eq | BinOp::Ne, Val::Bool(a), Val::Bool(b)) => {
                        let eq = format!("(= {a} {b})");
                        Val::Bool(if *op == BinOp::Eq {
                            eq
                        } else {
                            format!("(not {eq})")
                        })
                    }
                    (BinOp::Eq | BinOp::Ne, Val::Obj(_) | Val::Union { .. }, _)
                    | (BinOp::Eq | BinOp::Ne, _, Val::Obj(_) | Val::Union { .. }) => {
                        return err(
                            line,
                            "`===` on objects is reference equality in JavaScript, so it cannot be verified; compare the fields (`a.x === b.x`)",
                        );
                    }
                    (BinOp::Add, Val::Str(a), Val::Str(b)) => Val::Str(format!("(str.++ {a} {b})")),
                    (BinOp::Lt, Val::Str(a), Val::Str(b)) => Val::Bool(format!("(str.< {a} {b})")),
                    (BinOp::Le, Val::Str(a), Val::Str(b)) => Val::Bool(format!("(str.<= {a} {b})")),
                    (BinOp::Gt, Val::Str(a), Val::Str(b)) => Val::Bool(format!("(str.< {b} {a})")),
                    (BinOp::Ge, Val::Str(a), Val::Str(b)) => Val::Bool(format!("(str.<= {b} {a})")),
                    (_, Val::Str(_), _) | (_, _, Val::Str(_)) => {
                        return err(
                            line,
                            "strings only combine with strings (`+`, comparisons): there is no implicit number-to-string conversion here",
                        );
                    }
                    (_, Val::Num(a), Val::Num(b)) if self.float => {
                        let t = match op {
                            BinOp::Add => format!("(fp.add RNE {a} {b})"),
                            BinOp::Sub => format!("(fp.sub RNE {a} {b})"),
                            BinOp::Mul => format!("(fp.mul RNE {a} {b})"),
                            BinOp::Div => format!("(fp.div RNE {a} {b})"),
                            BinOp::Lt => format!("(fp.lt {a} {b})"),
                            BinOp::Le => format!("(fp.leq {a} {b})"),
                            BinOp::Gt => format!("(fp.gt {a} {b})"),
                            BinOp::Ge => format!("(fp.geq {a} {b})"),
                            _ => unreachable!(),
                        };
                        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) {
                            Val::Num(t)
                        } else {
                            Val::Bool(t)
                        }
                    }
                    (_, Val::Num(a), Val::Num(b)) | (_, Val::Int(a), Val::Int(b)) => {
                        let smt_op = match op {
                            BinOp::Add => "+",
                            BinOp::Sub => "-",
                            BinOp::Mul => "*",
                            BinOp::Div => {
                                self.oblige(
                                    st,
                                    format!("(not (= {b} 0.0))"),
                                    "no division by zero".into(),
                                    line,
                                );
                                "/"
                            }
                            BinOp::Lt => "<",
                            BinOp::Le => "<=",
                            BinOp::Gt => ">",
                            BinOp::Ge => ">=",
                            _ => unreachable!(),
                        };
                        let t = format!("({smt_op} {a} {b})");
                        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && both_int {
                            Val::Int(t)
                        } else if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) {
                            Val::Num(t)
                        } else {
                            Val::Bool(t)
                        }
                    }
                    _ => return err(line, "operands have unsupported types for this operator"),
                }
            }
            ExprKind::Cond(c, a, b) => {
                let c = self.eval_bool(c, st)?;
                let a = self.eval_under(a, st, c.clone(), true)?;
                let b = self.eval_under(b, st, format!("(not {c})"), true)?;
                ite(self.float, &c, a, b, line)?
            }
            ExprKind::Call(name, args) => self.call(name, args, st, line)?,
            ExprKind::Quant {
                forall,
                var,
                lo,
                hi,
                body,
            } => self.quantifier(*forall, var, lo, hi, body, st, line)?,
        })
    }

    /// A fresh constant equal to `term`, so that nested min/max folds do not
    /// repeat their operands exponentially.
    fn bind(&mut self, sort: &str, term: String, st: &mut State) -> String {
        self.fresh += 1;
        let name = format!("m{}", self.fresh);
        self.decls.push(format!("(declare-const {name} {sort})"));
        st.path.push(format!("(= {name} {term})"));
        name
    }

    /// JavaScript `a % b` (docs/DESIGN.md A23). The result has the sign of
    /// the dividend: `mod` on the absolute values, negated for a negative `a`.
    fn rem(&mut self, a: Val, b: Val, st: &mut State, line: Line) -> R<Val> {
        if self.float {
            let (Val::Int(a), Val::Int(b)) = (&a, &b) else {
                return err(
                    line,
                    "`%` in --float mode is only supported on integer-valued operands (literals, lengths, loop counters); a double remainder is not modelled",
                );
            };
            let r = format!("(ite (>= {a} 0) (mod {a} {b}) (- (mod (- {a}) {b})))");
            // `x % 0` is NaN, and a zero remainder of a negative dividend is -0.
            let rf = numt(true, &Val::Int(r));
            return Ok(Val::Num(format!(
                "(ite (= {b} 0) (_ NaN 11 53) (ite (and (< {a} 0) (= {rf} {zero})) {neg0} {rf}))",
                zero = fp_literal(0.0),
                neg0 = fp_literal(-0.0),
            )));
        }
        let mut ints = Vec::new();
        for (v, which) in [(a, "left"), (b, "right")] {
            ints.push(match v {
                Val::Int(t) => t,
                Val::Num(t) => {
                    self.oblige(
                        st,
                        format!("(is_int {t})"),
                        format!(
                            "{which} operand of `%` is an integer (`%` is only modelled on integers: state Number.isInteger)"
                        ),
                        line,
                    );
                    format!("(to_int {t})")
                }
                _ => unreachable!("eval_numeric returns numbers"),
            });
        }
        let (a, b) = (&ints[0], &ints[1]);
        self.oblige(
            st,
            format!("(not (= {b} 0))"),
            "no division by zero (`%`)".into(),
            line,
        );
        Ok(Val::Int(format!(
            "(ite (>= {a} 0) (mod {a} {b}) (- (mod (- {a}) {b})))"
        )))
    }

    /// `Math.abs`, `min`, `max`, `floor`, `ceil`, `trunc` (docs/DESIGN.md A23).
    fn math(&mut self, f: MathFn, args: Vec<Val>, st: &mut State) -> R<Val> {
        let all_int = args.iter().all(|v| matches!(v, Val::Int(_)));
        let float = self.float;
        Ok(match f {
            MathFn::Abs => match &args[0] {
                Val::Int(t) => Val::Int(format!("(ite (>= {t} 0) {t} (- {t}))")),
                Val::Num(t) if float => Val::Num(format!("(fp.abs {t})")),
                Val::Num(t) => Val::Num(format!("(ite (>= {t} 0.0) {t} (- {t}))")),
                _ => unreachable!(),
            },
            MathFn::Min | MathFn::Max => {
                let min = f == MathFn::Min;
                let mut it = args.into_iter();
                let mut acc = it.next().expect("min/max have two or more arguments");
                for (i, next) in it.enumerate() {
                    // Name the accumulator between steps so terms stay small.
                    if i > 0 {
                        acc = match acc {
                            Val::Int(t) => Val::Int(self.bind("Int", t, st)),
                            Val::Num(t) => {
                                let sort = if float { FLOAT64 } else { "Real" };
                                Val::Num(self.bind(sort, t, st))
                            }
                            other => other,
                        };
                    }
                    acc = if all_int {
                        let (Val::Int(a), Val::Int(b)) = (&acc, &next) else {
                            unreachable!()
                        };
                        let cmp = if min { "<=" } else { ">=" };
                        Val::Int(format!("(ite ({cmp} {a} {b}) {a} {b})"))
                    } else if float {
                        let (a, b) = (numt(true, &acc), numt(true, &next));
                        // JS: NaN wins; -0 is smaller than +0.
                        let (cmp, tie) = if min {
                            ("fp.lt", format!("(ite (fp.isNegative {a}) {a} {b})"))
                        } else {
                            ("fp.gt", format!("(ite (fp.isNegative {a}) {b} {a})"))
                        };
                        Val::Num(format!(
                            "(ite (fp.isNaN {a}) {a} (ite (fp.isNaN {b}) {b} (ite ({cmp} {a} {b}) {a} (ite ({cmp} {b} {a}) {b} {tie}))))"
                        ))
                    } else {
                        let (a, b) = (numt(false, &acc), numt(false, &next));
                        let cmp = if min { "<=" } else { ">=" };
                        Val::Num(format!("(ite ({cmp} {a} {b}) {a} {b})"))
                    };
                }
                acc
            }
            MathFn::Floor | MathFn::Ceil | MathFn::Trunc => match &args[0] {
                Val::Int(_) => args[0].clone(),
                Val::Num(t) if float => {
                    let mode = match f {
                        MathFn::Floor => "RTN",
                        MathFn::Ceil => "RTP",
                        _ => "RTZ",
                    };
                    Val::Num(format!("(fp.roundToIntegral {mode} {t})"))
                }
                Val::Num(t) => {
                    let floor = format!("(to_int {t})");
                    let ceil = format!("(- (to_int (- {t})))");
                    Val::Int(match f {
                        MathFn::Floor => floor,
                        MathFn::Ceil => ceil,
                        _ => format!("(ite (>= {t} 0.0) {floor} {ceil})"),
                    })
                }
                _ => unreachable!(),
            },
        })
    }

    /// `s.charAt(i)`, `s.startsWith(t)`, ... on a string (see `strings.rs`).
    fn method(
        &mut self,
        obj: &Expr,
        name: &str,
        args: &[Expr],
        st: &mut State,
        line: Line,
    ) -> R<Val> {
        let v = self.eval(obj, st)?;
        if name == "$toString" {
            return self.stringify_val(v, st, line);
        }
        let s = match v {
            Val::Str(s) => s,
            v @ Val::Arr { .. } if name == "slice" && args.is_empty() => return Ok(v),
            Val::Arr { elem, len } if name == "slice" => {
                return self.array_slice(elem, len, args, st, line);
            }
            _ => {
                return err(
                    line,
                    format!("`.{name}(...)` is only supported on strings (and `slice` on arrays)"),
                );
            }
        };
        self.string_method(s, name, args, st, line)
    }

    #[allow(clippy::too_many_arguments)]
    fn quantifier(
        &mut self,
        forall: bool,
        var: &str,
        lo: &Expr,
        hi: &Expr,
        body: &Expr,
        st: &mut State,
        line: Line,
    ) -> R<Val> {
        if st.env.contains_key(var) {
            return err(
                line,
                format!("`{var}` already names a variable; pick another name"),
            );
        }
        let lo = self.eval_numeric(lo, st)?;
        let hi = self.eval_numeric(hi, st)?;
        self.fresh += 1;
        let n = self.fresh;
        let float = self.float;
        // `lo <= k` and `k < hi`, in Int, Real or Float64 depending on the bounds.
        let cmp = |v: &Val, k: &str, le: bool| match v {
            Val::Int(t) if le => format!("(<= {t} {k})"),
            Val::Int(t) => format!("(< {k} {t})"),
            other if float => {
                let kf = numt(true, &Val::Int(k.to_string()));
                let b = numt(true, other);
                if le {
                    format!("(fp.leq {b} {kf})")
                } else {
                    format!("(fp.lt {kf} {b})")
                }
            }
            other if le => format!("(<= {} (to_real {k}))", numt(false, other)),
            other => format!("(< (to_real {k}) {})", numt(false, other)),
        };
        let range = |k: &str| format!("(and {} {})", cmp(&lo, k, true), cmp(&hi, k, false));

        // Well-formedness of the body (array bounds etc.) for an arbitrary k
        // in range: proving it for a fresh constant proves it for all k.
        let sk = format!("q{n}_{var}");
        self.decls.push(format!("(declare-const {sk} Int)"));
        let mut probe = st.clone();
        probe.env.insert(var.to_string(), Val::Int(sk.clone()));
        probe.path.push(range(&sk));
        if float && !matches!((&lo, &hi), (Val::Int(_), Val::Int(_))) {
            self.oblige(
                &probe,
                float::exact_range(&sk),
                "quantified indices are exactly representable within ±2^53".into(),
                line,
            );
        }
        let before = probe.path.len();
        self.eval_bool(body, &mut probe)?;
        if probe.path.len() != before {
            return err(
                line,
                "function calls are not allowed inside forall/exists yet",
            );
        }

        // The formula itself, over a bound variable.
        let bound = format!("b{n}_{var}");
        let mut inner = st.clone();
        inner.replay_quantifier = !self.assume_mode || st.replay_quantifier;
        inner.env.insert(var.to_string(), Val::Int(bound.clone()));
        let saved = std::mem::replace(&mut self.assume_mode, true);
        let b = self.eval_bool(body, &mut inner);
        self.assume_mode = saved;
        let b = b?;
        Ok(Val::Bool(if forall {
            format!("(forall (({bound} Int)) (=> {} {b}))", range(&bound))
        } else {
            format!("(exists (({bound} Int)) (and {} {b}))", range(&bound))
        }))
    }

    fn call(&mut self, name: &str, args: &[Expr], st: &mut State, line: Line) -> R<Val> {
        let Some(callee) = self.funcs.get(name).copied() else {
            return err(line, format!("call to unknown function `{name}`"));
        };
        // Only a checked body enforces our no-mutation and fresh-return
        // rules. TypeScript alone allows a helper to change a parameter
        // or return it unchanged, including through optional values.
        fn reference(ty: &Ty) -> bool {
            match ty {
                Ty::Optional(t) | Ty::Nullable(t) => reference(t),
                Ty::Object(_) | Ty::Array(_) | Ty::Union { .. } => true,
                Ty::Number | Ty::Boolean | Ty::String | Ty::Void | Ty::Lits(_) => false,
            }
        }
        if !callee.verify
            && (reference(&callee.ret) || callee.params.iter().any(|(_, ty)| reference(ty)))
        {
            return err(
                line,
                format!(
                    "add `@verify` to `{name}` so its object or array arguments and results are checked for mutation and aliasing"
                ),
            );
        }
        if callee.ret == Ty::Void {
            return err(
                line,
                format!("void function `{name}` cannot be used as a value"),
            );
        }
        let required = callee
            .params
            .iter()
            .rposition(|(_, t)| !matches!(t, Ty::Optional(_)))
            .map_or(0, |i| i + 1);
        if args.len() > callee.params.len() || args.len() < required {
            return err(
                line,
                format!("`{name}` expects {} arguments", callee.params.len()),
            );
        }
        let mut callee_st = State {
            path: st.path.clone(),
            ..State::default()
        };
        for (k, (pname, pty)) in callee.params.iter().enumerate() {
            let v = match args.get(k) {
                Some(a) => self.eval_raw(a, st)?,
                None => Val::Absent(Absence::Undefined),
            };
            let v = self.coerce(
                v,
                pty,
                "true",
                st,
                &format!("argument `{pname}` of `{name}`"),
                line,
            )?;
            callee_st.env.insert(pname.clone(), v);
        }
        callee_st.path = st.path.clone();

        // Do this after argument evaluation: f(f(x)) is fine, f's contract
        // referring back to itself (directly or indirectly) is not.
        if !self.expanding.insert(name.to_owned()) {
            return err(line, format!("circular contract reference to `{name}`"));
        }
        let saved = std::mem::replace(&mut self.assume_mode, true);
        let mut pres = Vec::new();
        for req in &callee.requires {
            pres.push((self.eval_bool(req, &mut callee_st)?, req.line));
        }
        self.assume_mode = saved;
        // A call inside the function's own call cycle must shrink the measure.
        if !self.assume_mode
            && self.scc.contains(name)
            && let (Some((d, entry)), Some(cd)) = (self.entry_measure.clone(), &callee.decreases)
        {
            let mut probe = st.clone();
            probe.path.extend(pres.iter().map(|(p, _)| p.clone()));
            let mut cst = callee_st.clone();
            let saved = std::mem::replace(&mut self.assume_mode, true);
            let m = self.measure(cd, &mut cst);
            self.assume_mode = saved;
            let m = m?;
            self.oblige(
                &probe,
                float::nonnegative(&m),
                format!(
                    "measure of `{name}` (line {}) is non-negative at the recursive call",
                    cd.line
                ),
                line,
            );
            self.oblige(
                &probe,
                float::decreases(&m, &entry),
                format!(
                    "recursive call to `{name}` decreases the measure on line {}",
                    d.line
                ),
                line,
            );
        }
        for (p, req_line) in pres {
            self.oblige(
                st,
                p,
                format!("precondition of `{name}` (line {req_line})"),
                line,
            );
        }

        self.fresh += 1;
        let r = format!("r{}_{name}", self.fresh);
        let int = callee.ret == Ty::Number && !self.float && result_is_integer(&callee.ensures);
        let result = self.declare_val(&callee.ret, &r, "", &mut st.path, int, false, line)?;
        callee_st.result = Some(result.clone());
        let saved = std::mem::replace(&mut self.assume_mode, true);
        for ens in &callee.ensures {
            let post = self.eval_bool(ens, &mut callee_st);
            match post {
                Ok(p) => st.path.push(p),
                Err(e) => {
                    self.assume_mode = saved;
                    return Err(e);
                }
            }
        }
        self.assume_mode = saved;
        self.expanding.remove(name);
        Ok(result)
    }
}

const FLOAT64: &str = "(_ FloatingPoint 11 53)";
const FP_ZERO: &str = "(_ +zero 11 53)";

/// An f64 as an exact SMT-LIB `Float64` constant.
fn fp_literal(v: f64) -> String {
    if v.is_nan() {
        return "(_ NaN 11 53)".into();
    }
    if v.is_infinite() {
        let sign = if v < 0.0 { '-' } else { '+' };
        return format!("(_ {sign}oo 11 53)");
    }
    let bits = v.to_bits();
    format!(
        "(fp #b{} #b{:011b} #b{:052b})",
        bits >> 63,
        (bits >> 52) & 0x7ff,
        bits & ((1u64 << 52) - 1)
    )
}

/// `x` is a finite integral double (NaN is never equal to its rounding and
/// infinity rounds to itself, hence the second test).
fn fp_is_int(x: &str) -> String {
    format!("(and (fp.eq (fp.roundToIntegral RTZ {x}) {x}) (not (fp.isInfinite {x})))")
}

/// A number as a Real term, or as a `Float64` term in float mode. Ints
/// convert exactly under the range checks in `float`.
fn numt(float: bool, v: &Val) -> String {
    match v {
        Val::Int(t) if float => match float::literal(t) {
            Some(n) if n.unsigned_abs() <= 1 << 53 => fp_literal(n as f64),
            _ => format!("((_ to_fp 11 53) RNE (to_real {t}))"),
        },
        Val::Int(t) => format!("(to_real {t})"),
        Val::Num(t) | Val::Bool(t) | Val::Str(t) => t.clone(),
        Val::Arr { .. } | Val::Obj(_) | Val::Opt { .. } | Val::Absent(_) | Val::Union { .. } => {
            String::new()
        }
    }
}

/// The top-level `&&`-conjuncts of `clauses`.
fn conjuncts(clauses: &[Expr]) -> Vec<&Expr> {
    fn go<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
        match &e.kind {
            ExprKind::Binary(BinOp::And, a, b) => {
                go(a, out);
                go(b, out);
            }
            _ => out.push(e),
        }
    }
    let mut out = Vec::new();
    for c in clauses {
        go(c, &mut out);
    }
    out
}

/// Do `clauses` state `Number.isInteger(name)` as a top-level conjunct?
fn states_integer(clauses: &[Expr], name: &str) -> bool {
    conjuncts(clauses).iter().any(|e| {
        matches!(&e.kind, ExprKind::IsInteger(a) if matches!(&a.kind, ExprKind::Var(v) if v == name))
    })
}

/// Does a callee's `@ensures` state `Number.isInteger(result)`?
fn result_is_integer(ensures: &[Expr]) -> bool {
    conjuncts(ensures)
        .iter()
        .any(|e| matches!(&e.kind, ExprKind::IsInteger(a) if matches!(a.kind, ExprKind::Result)))
}

/// Local variables a loop body may assign.
fn assigned(stmts: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    for s in stmts {
        match s {
            Stmt::Assign { name, .. }
            | Stmt::Store { name, .. }
            | Stmt::Push { name, .. }
            | Stmt::Pop { name, .. } => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
            Stmt::If { then, els, .. } => {
                for n in assigned(then).into_iter().chain(assigned(els)) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
            }
            Stmt::While { body, step, .. } => {
                for n in assigned(body).into_iter().chain(assigned(step)) {
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// An f64 literal as an SMT-LIB Real constant.
fn real_literal(v: f64) -> String {
    let s = format!("{v}");
    if s.contains('.') { s } else { format!("{s}.0") }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obligations(src: &str) -> Vec<Obligation> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let mut plans = plan(&m);
        plans.remove(0).obligations.expect("not skipped")
    }

    #[test]
    fn index_emits_bounds_obligation() {
        let o = obligations(
            "/** @verify */\nfunction f(xs: number[], i: number): number { return xs[i]; }\n",
        );
        assert_eq!(o.len(), 1);
        assert!(o[0].what.contains("bounds"));
        assert!(o[0].script.contains(
            "(assert (not (and (is_int p_i) (<= 0.0 p_i) (< p_i (to_real p_xs__len)))))"
        ));
    }

    #[test]
    fn if_forks_paths() {
        let o = obligations(
            "/** @ensures result >= 0 */\nfunction abs(x: number): number { if (x < 0) { return -x; } return x; }\n",
        );
        assert_eq!(o.len(), 2);
        assert!(o[0].script.contains("(assert (< p_x (to_real 0)))"));
        assert!(o[1].script.contains("(assert (not (< p_x (to_real 0))))"));
    }

    #[test]
    fn short_circuit_guards_right_operand() {
        let o = obligations(
            "/** @verify */\nfunction f(xs: number[], i: number): boolean { return Number.isInteger(i) && 0 <= i && i < xs.length && xs[i] > 0; }\n",
        );
        let bounds = o.iter().find(|o| o.what.contains("bounds")).unwrap();
        let assumed: Vec<&str> = bounds
            .script
            .lines()
            .filter(|l| l.starts_with("(assert") && !l.starts_with("(assert (not"))
            .collect();
        assert!(
            assumed.iter().any(|l| l.contains("(is_int p_i)")),
            "{assumed:?}"
        );
    }

    #[test]
    fn calls_use_callee_contract() {
        let o = obligations(
            "/** @requires x > 0\n @ensures result > x */\nfunction g(x: number): number { return x + 1; }\n\
             /** @ensures result > 1 */\nfunction f(): number { return g(1); }\n",
        );
        // Only g is planned first; f is the second plan.
        assert!(!o.is_empty());
        let m = shakeits_syntax::parse_module(
            "/** @requires x > 0\n @ensures result > x */\nfunction g(x: number): number { return x + 1; }\n\
             /** @ensures result > 1 */\nfunction f(): number { return g(1); }\n",
        );
        let plans = plan(&m);
        let f = plans[1].obligations.as_ref().unwrap();
        assert!(f.iter().any(|o| o.what.starts_with("precondition of `g`")));
        let post = f
            .iter()
            .find(|o| o.what.starts_with("postcondition"))
            .unwrap();
        assert!(post.script.contains("(assert (> r1_g (to_real 1)))"));
    }
}

#[cfg(test)]
mod loop_tests {
    use super::*;

    fn plan_of(src: &str) -> Vec<Obligation> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        plan(&m).remove(0).obligations.expect("not skipped")
    }

    #[test]
    fn loop_obligations_entry_preserve_and_exit() {
        let o = plan_of(
            "@requires Number.isInteger(n) && n >= 0\n@ensures result === n\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n\n  while (i < n) { i = i + 1; }\n  return i;\n}\n",
        );
        let whats: Vec<&str> = o.iter().map(|o| o.what.as_str()).collect();
        assert!(
            whats.iter().any(|w| w.contains("holds on entry")),
            "{whats:?}"
        );
        assert!(
            whats.iter().any(|w| w.contains("is preserved")),
            "{whats:?}"
        );
        assert!(
            whats.iter().any(|w| w.starts_with("postcondition")),
            "{whats:?}"
        );
        // `n` is stated integer, so it is an Int; the counter is havocked as Int.
        assert!(o[0].script.contains("(declare-const p_n Int)"));
        let post = o
            .iter()
            .find(|o| o.what.starts_with("postcondition"))
            .unwrap();
        assert!(post.script.contains("(declare-const v1_i Int)"));
    }

    #[test]
    fn counter_without_integer_invariant_is_real() {
        let o = plan_of(
            "@verify\nfunction f(n: number): number {\n  let i = 0;\n  @invariant 0 <= i\n  while (i < n) { i = i + 1; }\n  return i;\n}\n",
        );
        assert!(
            o.iter()
                .any(|o| o.script.contains("(declare-const v1_i Real)"))
        );
    }

    #[test]
    fn quantifier_uses_bound_int_variable() {
        let o = plan_of(
            "@ensures forall(0, xs.length, k => xs[k] >= 0)\nfunction f(xs: number[]): boolean { return true; }\n",
        );
        let post = o
            .iter()
            .find(|o| o.what.starts_with("postcondition"))
            .unwrap();
        assert!(
            post.script.contains("(forall ((b1_k Int))"),
            "{}",
            post.script
        );
        let wf = o.iter().find(|o| o.what.contains("bounds")).unwrap();
        assert!(wf.script.contains("(declare-const q1_k Int)"));
    }

    #[test]
    fn ensures_sees_entry_value_of_parameters() {
        let o = plan_of(
            "@ensures result === x + 1\nfunction f(x: number): number {\n  x = x + 1;\n  return x;\n}\n",
        );
        // result is the new x (p_x + 1); the clause's x is the entry p_x.
        assert!(
            o[0].script
                .contains("(= (+ p_x (to_real 1)) (+ p_x (to_real 1)))"),
            "{}",
            o[0].script
        );
    }
}

#[cfg(test)]
mod string_object_tests {
    use super::*;

    fn plan_of(src: &str) -> Result<Vec<Obligation>, LowerError> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        plan(&m).remove(0).obligations
    }

    /// Run z3 if it is installed: `Some(true)` when every obligation proves.
    fn proves(src: &str) -> Option<bool> {
        let obs = plan_of(src).expect("not skipped");
        let mut all = true;
        for o in &obs {
            match check(o, std::path::Path::new("z3"), 20) {
                Verdict::Proved => {}
                Verdict::Refuted(_) => all = false,
                Verdict::Unknown(m) if m.contains("could not run") => return None,
                Verdict::Unknown(m) => panic!("{m}"),
            }
        }
        Some(all)
    }

    #[test]
    fn string_literals_are_escaped_as_utf16_units() {
        assert_eq!(
            smt_string(&[0x61, 0x22, 0x5c, 0x0a]),
            "\"a\"\"\\u{5c}\\u{a}\""
        );
        // An astral character is two surrogate code units, as in JS.
        let units: Vec<u16> = "😀".encode_utf16().collect();
        assert_eq!(smt_string(&units), "\"\\u{d83d}\\u{de00}\"");
    }

    #[test]
    fn string_parameters_are_bmp_only_and_length_is_int() {
        let o = plan_of(
            "@ensures result === s.length\nfunction f(s: string): number { return s.length; }\n",
        )
        .unwrap();
        let script = &o[0].script;
        assert!(script.contains("(declare-const p_s String)"));
        assert!(script.contains("(str.in_re p_s (re.* (re.range"));
        assert!(
            script.contains("(= (str.len p_s) (str.len p_s))"),
            "{script}"
        );
    }

    #[test]
    fn char_access_has_a_bounds_obligation() {
        for body in ["s[i]", "s.charAt(i)"] {
            let o = plan_of(&format!(
                "@verify\nfunction f(s: string, i: number): string {{ return {body}; }}\n"
            ))
            .unwrap();
            let b = o.iter().find(|o| o.what.contains("bounds")).unwrap();
            assert!(b.what.starts_with("string index"), "{}", b.what);
            assert!(
                b.script.contains("(< p_i (to_real (str.len p_s)))"),
                "{}",
                b.script
            );
        }
    }

    #[test]
    fn slice_requires_integer_arguments() {
        let o =
            plan_of("@verify\nfunction f(s: string, a: number): string { return s.slice(a); }\n")
                .unwrap();
        assert!(o[0].what.contains("integers"));
        assert!(o[0].script.contains("(is_int p_a)"));
    }

    #[test]
    fn object_parameters_are_flattened_per_field() {
        let o = plan_of(
            "type P = { x: number; n: string; ok: boolean };\n@ensures result === p.x\nfunction f(p: P): number { return p.x; }\n",
        )
        .unwrap();
        let s = &o[0].script;
        assert!(s.contains("(declare-const p_p__x Real)"));
        assert!(s.contains("(declare-const p_p__n String)"));
        assert!(s.contains("(declare-const p_p__ok Bool)"));
        assert!(o[0].watch.iter().any(|(d, _)| d == "p.x"));
    }

    #[test]
    fn object_equality_is_rejected() {
        let e = plan_of("type P = { x: number };\n@verify\nfunction f(p: P, q: P): boolean { return p === q; }\n").unwrap_err();
        assert!(e.message.contains("reference equality"), "{}", e.message);
    }

    #[test]
    fn returned_object_must_have_the_declared_fields() {
        let e = plan_of(
            "type P = { x: number; y: number };\n@verify\nfunction f(): P { return { x: 1 }; }\n",
        )
        .unwrap_err();
        assert!(e.message.contains("missing the field"), "{}", e.message);
    }

    #[test]
    fn mixing_string_and_number_is_rejected() {
        let e = plan_of("@verify\nfunction f(s: string): string { return s + 1; }\n").unwrap_err();
        assert!(e.message.contains("strings only combine"), "{}", e.message);
    }

    #[test]
    fn solver_agrees_on_string_semantics() {
        // Each is (source, expected to prove).
        let cases = [
            (
                "@ensures result === 2\nfunction f(): number { return \"\u{1F600}\".length; }",
                true,
            ),
            (
                "@ensures result === \"\"\nfunction f(s: string): string { return s.slice(3, 1); }",
                true,
            ),
            (
                "@ensures result === \"bc\"\nfunction f(): string { return \"abcd\".slice(1, 3); }",
                true,
            ),
            (
                "@ensures result === \"abcd\"\nfunction f(): string { return \"abcd\".slice(0, 99); }",
                true,
            ),
            (
                "@ensures result === -1\nfunction f(): number { return \"abc\".indexOf(\"d\"); }",
                true,
            ),
            (
                "@ensures result === 1\nfunction f(): number { return \"abc\".indexOf(\"bc\"); }",
                true,
            ),
            (
                "@ensures result.length === s.length\nfunction f(s: string): string { return s.slice(1); }",
                false,
            ),
            (
                "@ensures result.length === a.length + b.length\nfunction f(a: string, b: string): string { return a + b; }",
                true,
            ),
        ];
        for (src, expected) in cases {
            if let Some(got) = proves(src) {
                assert_eq!(got, expected, "{src}");
            }
        }
    }

    #[test]
    fn solver_agrees_on_object_semantics() {
        let cases = [
            (
                "type P = { x: number; y: number };\n@ensures result.x === p.y && result.y === p.x\nfunction f(p: P): P { return { x: p.y, y: p.x }; }",
                true,
            ),
            (
                "type P = { x: number; y: number };\n@ensures result.x === p.x\nfunction f(p: P): P { return { x: p.y, y: p.x }; }",
                false,
            ),
            (
                "type P = { x: number };\n@ensures result.x >= 0\nfunction f(p: P): P { return p.x < 0 ? { x: -p.x } : p; }",
                true,
            ),
        ];
        for (src, expected) in cases {
            if let Some(got) = proves(src) {
                assert_eq!(got, expected, "{src}");
            }
        }
    }
}

#[cfg(test)]
mod float_tests {
    use super::*;

    fn plan_float(src: &str, float: bool) -> Vec<Obligation> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        plan_with(&m, Options { float })
            .remove(0)
            .obligations
            .expect("not skipped")
    }

    #[test]
    fn float_mode_uses_fp_theory() {
        let src =
            "/** @ensures result >= x */\nfunction f(x: number): number { return x + 0.5; }\n";
        let o = plan_float(src, true);
        let s = &o[0].script;
        assert!(
            s.contains("(declare-const p_x (_ FloatingPoint 11 53))"),
            "{s}"
        );
        assert!(
            s.contains("(fp.add RNE p_x (fp #b0 #b01111111110 #b"),
            "{s}"
        );
        assert!(s.contains("fp.geq"), "{s}");
        let o = plan_float(src, false);
        assert!(o[0].script.contains("(declare-const p_x Real)"));
    }

    #[test]
    fn division_by_zero_is_an_obligation_only_for_reals() {
        let src = "/** @verify */\nfunction f(x: number, y: number): number { return x / y; }\n";
        assert_eq!(plan_float(src, false).len(), 1);
        assert!(plan_float(src, true).is_empty());
    }

    #[test]
    fn float_index_must_be_an_integer_in_range() {
        let o = plan_float(
            "/** @verify */\nfunction f(xs: number[], i: number): number { return xs[i]; }\n",
            true,
        );
        assert!(
            o[0].script.contains("fp.roundToIntegral RTZ p_i"),
            "{}",
            o[0].script
        );
        assert!(
            o[0].script
                .contains("(declare-const p_xs (Array Int (_ FloatingPoint 11 53)))")
        );
    }

    #[test]
    fn nan_and_infinity_need_float_mode() {
        let m = shakeits_syntax::parse_module(
            "/** @ensures result === Infinity */\nfunction f(): number { return Infinity; }\n",
        );
        assert!(plan(&m)[0].obligations.is_err());
        assert!(
            plan_with(&m, Options { float: true })[0]
                .obligations
                .is_ok()
        );
    }

    #[test]
    fn literals_are_exact() {
        assert_eq!(
            fp_literal(0.1),
            "(fp #b0 #b01111111011 #b1001100110011001100110011001100110011001100110011010)"
        );
        assert_eq!(fp_literal(f64::NEG_INFINITY), "(_ -oo 11 53)");
    }
}

#[cfg(test)]
mod array_tests {
    use super::*;

    fn skipped(src: &str) -> String {
        let m = shakeits_syntax::parse_module(src);
        if let Some(e) = m.errors.first() {
            return e.message.clone();
        }
        match plan(&m).remove(0).obligations {
            Err(e) => e.message,
            Ok(_) => panic!("expected the function to be skipped"),
        }
    }

    fn ok(src: &str) {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        for p in plan(&m) {
            p.obligations.expect("not skipped");
        }
    }

    #[test]
    fn mutating_a_parameter_is_rejected() {
        let e =
            skipped("/** @verify */\nfunction f(xs: number[]): number { xs[0] = 1; return 0; }\n");
        assert!(e.contains("parameter or an alias"), "{e}");
        let e =
            skipped("/** @verify */\nfunction f(xs: number[]): number { xs.push(1); return 0; }\n");
        assert!(e.contains("parameter or an alias"), "{e}");
    }

    #[test]
    fn aliasing_a_mutable_local_is_rejected() {
        let e = skipped(
            "/** @verify */\nfunction f(): number { const a = [1]; const b = a; b[0] = 2; return a[0]; }\n",
        );
        assert!(e.contains("two names"), "{e}");
    }

    #[test]
    fn optional_types_and_coalescing_do_not_copy_arrays() {
        for binding in [
            "const b: number[] | undefined = a;",
            "const b = a ?? [3];",
            "const b = undefined ?? a;",
            "const b = undefined ?? (a ?? [4]);",
        ] {
            let src = format!(
                "@ensures result === 1\nfunction f(): number {{\n\
                   const a = [1]; {binding} a[0] = 2; return b[0];\n}}"
            );
            let message = skipped(&src);
            assert!(message.contains("two names"), "{binding}: {message}");
        }
        ok("@ensures result === 1\nfunction f(): number {
            const a = [1];
            const b: number[] | undefined = a.slice();
            a[0] = 2;
            return b[0];
        }");
    }

    #[test]
    fn a_reference_crossing_a_call_needs_a_checked_callee() {
        for src in [
            "function touch(xs: number[]): number { xs[0] = 2; return 0; }
             @ensures result === 1
             function f(): number { const xs = [1]; const tmp = touch(xs); return xs[0]; }",
            "function wrap(xs: number[]): number[] { return xs; }
             @ensures result === 1
             function f(): number { const xs = [1]; const ys = wrap(xs); ys[0] = 2; return xs[0]; }",
            "function edit(p: {x: number}): number { p.x = 2; return 0; }
             @ensures result === 1
             function f(): number { const p = {x: 1}; const tmp = edit(p); return p.x; }",
        ] {
            assert!(skipped(src).contains("add `@verify`"), "{src}");
        }
        ok("@verify\nfunction copy(xs: number[]): number[] { return xs.slice(); }
            @verify\nfunction f(): number { const a = [1]; const b = copy(a); b[0] = 2; return a[0]; }");
    }

    #[test]
    fn returning_a_parameter_is_rejected() {
        let e = skipped("/** @verify */\nfunction f(xs: number[]): number[] { return xs; }\n");
        assert!(e.contains("freshly built"), "{e}");
    }

    #[test]
    fn field_assignment_is_rejected() {
        let e =
            skipped("/** @verify */\nfunction f(p: {x: number}): number { p.x = 1; return 0; }\n");
        assert!(e.contains("immutable"), "{e}");
    }

    #[test]
    fn element_types_and_mutation_plan() {
        ok(
            "/** @verify */\nfunction f(a: boolean[], b: string[], c: Array<{x: number}>): number { return a.length + b.length + c.length; }\n",
        );
        ok(
            "/** @verify */\nfunction f(): number { const a: string[] = []; a.push(\"x\"); a[0] = \"y\"; const t = a.pop(); return a.length; }\n",
        );
    }

    #[test]
    fn pop_and_store_emit_obligations() {
        let m = shakeits_syntax::parse_module(
            "/** @verify */\nfunction f(): number { const a: number[] = []; a.pop(); return 0; }\n",
        );
        let o = plan(&m).remove(0).obligations.unwrap();
        assert!(o.iter().any(|o| o.what.contains("non-empty")));
    }

    #[test]
    fn new_sorts_do_not_crash_lean_export() {
        let m = shakeits_syntax::parse_module(
            "/** @verify */\nfunction f(a: boolean[], s: string[]): number { return a.length; }\n/** @verify */\nfunction g(a: boolean[], i: number): boolean { return a[i]; }\n",
        );
        for p in plan(&m) {
            for (n, ob) in p.obligations.unwrap().iter().enumerate() {
                let _ = to_lean(ob, &theorem_name(&p.name, n), "");
            }
        }
    }
}

#[cfg(test)]
mod control_math_tests {
    use super::*;

    fn plan_of(src: &str, float: bool) -> Result<Vec<Obligation>, LowerError> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        plan_with(&m, Options { float }).remove(0).obligations
    }

    /// Run z3 if it is installed: `Some(true)` when every obligation proves.
    fn proves(src: &str, float: bool) -> Option<bool> {
        let obs = plan_of(src, float).expect("not skipped");
        let mut all = true;
        for o in &obs {
            match check(o, std::path::Path::new("z3"), 30) {
                Verdict::Proved => {}
                Verdict::Refuted(_) => all = false,
                Verdict::Unknown(m) if m.contains("could not run") => return None,
                Verdict::Unknown(m) => panic!("{m}"),
            }
        }
        Some(all)
    }

    fn check_cases(cases: &[(&str, bool)], float: bool) {
        for (ens, expected) in cases {
            let src = format!("@ensures {ens}\nfunction f(): number {{ return 0; }}");
            if let Some(got) = proves(&src, float) {
                assert_eq!(got, *expected, "{ens} (float: {float})");
            }
        }
    }

    #[test]
    fn remainder_follows_the_dividend() {
        check_cases(
            &[
                ("-7 % 3 === -1", true),
                ("7 % -3 === 1", true),
                ("-7 % -3 === -1", true),
                ("6 % 3 === 0", true),
                ("-7 % 3 === 2", false),
                ("7 % -3 === -1", false),
            ],
            false,
        );
        // The same literals in --float mode (integer-valued operands).
        check_cases(
            &[
                ("-7 % 3 === -1", true),
                ("7 % -3 === 1", true),
                ("-7 % 3 === 2", false),
                ("Number.isNaN(5 % 0)", true),
                ("1 / (-4 % 2) === -Infinity", true),
                ("1 / (4 % 2) === Infinity", true),
            ],
            true,
        );
    }

    #[test]
    fn remainder_needs_integers_and_a_non_zero_divisor() {
        let obs = plan_of(
            "@verify\nfunction f(x: number, y: number): number { return x % y; }",
            false,
        )
        .unwrap();
        let whats: Vec<&str> = obs.iter().map(|o| o.what.as_str()).collect();
        assert!(
            whats
                .iter()
                .any(|w| w.contains("left operand of `%` is an integer"))
        );
        assert!(whats.iter().any(|w| w.contains("right operand")));
        assert!(whats.iter().any(|w| w.contains("division by zero")));
        // With integers and a non-zero divisor it is fully proved.
        assert!(
            proves(
                "@requires Number.isInteger(x) && Number.isInteger(y) && y !== 0\n@ensures Number.isInteger(result) && Math.abs(result) < Math.abs(y)\nfunction f(x: number, y: number): number { return x % y; }",
                false
            )
            .unwrap_or(true)
        );
        // Non-integer operands are rejected in float mode.
        let e = plan_of(
            "@verify\nfunction f(x: number, y: number): number { return x % y; }",
            true,
        )
        .unwrap_err();
        assert!(e.message.contains("--float"), "{}", e.message);
    }

    #[test]
    fn math_functions_over_reals() {
        check_cases(
            &[
                ("Math.abs(-3) === 3", true),
                ("Math.abs(-2.5) === 2.5", true),
                ("Math.min(3, 1, 2) === 1", true),
                ("Math.max(1, 5, 2) === 5", true),
                ("Math.max(1, 5, 2, 9, 4) === 9", true),
                ("Math.min(1.5, 2) === 1.5", true),
                ("Math.floor(-2.5) === -3", true),
                ("Math.ceil(-2.5) === -2", true),
                ("Math.trunc(-2.5) === -2", true),
                ("Math.trunc(2.5) === 2", true),
                ("Math.floor(2.5) === 2 && Math.ceil(2.5) === 3", true),
                ("Number.isInteger(Math.floor(2.5))", true),
                ("Math.floor(-2.5) === -2", false),
                ("Math.min(3, 1, 2) === 2", false),
            ],
            false,
        );
    }

    #[test]
    fn math_functions_in_float_mode_follow_javascript() {
        check_cases(
            &[
                ("Math.abs(-3.5) === 3.5", true),
                ("1 / Math.abs(-0) === Infinity", true),
                ("Number.isNaN(Math.min(NaN, 1))", true),
                ("Number.isNaN(Math.max(1, NaN))", true),
                ("Number.isNaN(Math.min(1, 2, NaN))", true),
                ("1 / Math.min(-0, 0) === -Infinity", true),
                ("1 / Math.min(0, -0) === -Infinity", true),
                ("1 / Math.max(-0, 0) === Infinity", true),
                ("1 / Math.max(0, -0) === Infinity", true),
                ("Math.min(1.5, 2) === 1.5", true),
                ("Math.max(1.5, 2) === 2", true),
                ("Math.floor(-0.5) === -1", true),
                ("1 / Math.ceil(-0.5) === -Infinity", true),
                ("Math.trunc(-2.5) === -2", true),
                ("Math.ceil(2.5) === 3", true),
                ("Math.floor(Infinity) === Infinity", true),
                ("Math.min(1.5, 2) === 2", false),
                ("Math.floor(2.5) === 3", false),
            ],
            true,
        );
    }

    #[test]
    fn min_max_clamp_proves() {
        assert!(
            proves(
                "@requires lo <= hi\n@ensures lo <= result && result <= hi\nfunction clamp(x: number, lo: number, hi: number): number { return Math.min(Math.max(x, lo), hi); }",
                false
            )
            .unwrap_or(true)
        );
    }

    const COUNT: &str = "@requires Number.isInteger(n) && n >= 0\n@ensures RESULT\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n\n  while (i < n) {\n    BODY\n    i = i + 1;\n  }\n  return i;\n}\n";

    fn count(result: &str, body: &str) -> String {
        COUNT.replace("RESULT", result).replace("BODY", body)
    }

    #[test]
    fn break_exits_with_the_current_state() {
        // Normal exit: i === n. With a break, only i <= n is known.
        let early = count("result === n", "if (i === 5) { break; }");
        if let Some(got) = proves(&early, false) {
            assert!(!got, "break must not assume the negated condition");
        }
        let ok = count("result >= Math.min(n, 5)", "if (i === 5) { break; }");
        if let Some(got) = proves(&ok, false) {
            assert!(got);
        }
        let ok2 = count("result <= n", "if (i === 5) { break; }");
        if let Some(got) = proves(&ok2, false) {
            assert!(got);
        }
    }

    #[test]
    fn break_in_a_nested_loop_leaves_only_the_inner_loop() {
        let src = "@requires Number.isInteger(n) && n >= 0\n@ensures result === n\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n\n  while (i < n) {\n    let j = 0;\n    @invariant Number.isInteger(j) && 0 <= j && j <= 3\n    while (j < 3) {\n      if (j === 1) { break; }\n      j = j + 1;\n    }\n    i = i + 1;\n  }\n  return i;\n}\n";
        if let Some(got) = proves(src, false) {
            assert!(got);
        }
    }

    #[test]
    fn continue_must_reestablish_the_invariants() {
        let bad = "@requires Number.isInteger(n) && n >= 0\n@ensures result === n\nfunction f(n: number): number {\n  let i = 0;\n  let s = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n && s === i\n  while (i < n) {\n    i = i + 1;\n    if (i === 3) { continue; }\n    s = s + 1;\n  }\n  return s;\n}\n";
        let obs = plan_of(bad, false).unwrap();
        let mut refuted = 0;
        for o in &obs {
            match check(o, std::path::Path::new("z3"), 30) {
                Verdict::Refuted(_) => refuted += 1,
                Verdict::Unknown(m) if m.contains("could not run") => return,
                _ => {}
            }
        }
        assert!(refuted >= 1, "the continue path breaks the invariant");
        let good = "@requires Number.isInteger(n) && n >= 0\n@ensures result === n\nfunction f(n: number): number {\n  let i = 0;\n  let s = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n && s === i\n  while (i < n) {\n    if (i === 3) { s = s + 1; i = i + 1; continue; }\n    s = s + 1;\n    i = i + 1;\n  }\n  return s;\n}\n";
        if let Some(got) = proves(good, false) {
            assert!(got);
        }
    }

    #[test]
    fn continue_in_a_for_loop_runs_the_update() {
        // Without the update on `continue`, the measure would not decrease.
        let src = "@requires Number.isInteger(n) && n >= 0\n@ensures result === 0\nfunction f(n: number): number {\n  let s = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n + 1 && s === 0\n  @decreases n + 1 - i\n  for (let i = 0; i < n; i++) {\n    if (i % 2 === 0) { continue; }\n    s = s + 0;\n  }\n  return s;\n}\n";
        if let Some(got) = proves(src, false) {
            assert!(got);
        }
    }

    #[test]
    fn break_and_continue_need_a_loop() {
        let e = plan_of(
            "@verify\nfunction f(n: number): number {\n  break;\n  return n;\n}",
            false,
        )
        .unwrap_err();
        assert!(e.message.contains("outside a loop"));
    }

    const TERM: &str = "@requires Number.isInteger(n) && n >= 0\n@ensures result === n\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n\n  DEC\n  while (i < n) {\n    BODY\n    i = i + 1;\n  }\n  return i;\n}\n";

    fn term(dec: &str, body: &str) -> String {
        TERM.replace("DEC", dec).replace("BODY", body)
    }

    #[test]
    fn decreases_adds_measure_obligations() {
        let o = plan_of(&term("@decreases n - i", ""), false).unwrap();
        let whats: Vec<&str> = o.iter().map(|o| o.what.as_str()).collect();
        assert!(
            whats.iter().any(|w| w.contains("is non-negative")),
            "{whats:?}"
        );
        assert!(
            whats.iter().any(|w| w.contains("strictly decreases")),
            "{whats:?}"
        );
        let none = plan_of(&term("", ""), false).unwrap();
        assert!(!none.iter().any(|o| o.what.contains("measure")));
    }

    #[test]
    fn decreases_is_checked() {
        let cases = [
            (term("@decreases n - i", ""), true),
            // `i` goes up, `i` does not go down.
            (term("@decreases i", ""), false),
            // Not bounded below by 0 while the loop runs? n - i - 1 can be -1
            // only if i = n, but then the loop is not running: fine.
            (term("@decreases n - i - 1", ""), true),
            // Does not decrease on the `continue` path (the step is skipped).
            (
                "@requires Number.isInteger(n) && n >= 0\n@ensures result === n\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i) && 0 <= i && i <= n\n  @decreases n - i\n  while (i < n) {\n    if (i === 2) { continue; }\n    i = i + 1;\n  }\n  return i;\n}\n"
                    .to_string(),
                false,
            ),
            // Negative measure: n - i + 0 stays fine, but `n - i - 2` is -1 at i = n - 1.
            (term("@decreases n - i - 2", ""), false),
        ];
        for (src, expected) in cases {
            if let Some(got) = proves(&src, false) {
                assert_eq!(got, expected, "{src}");
            }
        }
    }

    #[test]
    fn decreases_measure_must_be_an_integer() {
        let src = "@requires n >= 0\n@ensures result >= 0\nfunction f(n: number): number {\n  let i = 0;\n  @invariant Number.isInteger(i) && 0 <= i\n  @decreases n - i\n  while (i < n) { i = i + 1; }\n  return i;\n}\n";
        let e = plan_of(src, false).unwrap_err();
        assert!(e.message.contains("must be an integer"), "{}", e.message);
    }

    #[test]
    fn termination_flag() {
        let term_of = |src: &str| {
            let m = shakeits_syntax::parse_module(src);
            assert!(m.errors.is_empty(), "{:?}", m.errors);
            let p = plan(&m).remove(0);
            (p.loops, p.terminates, p.termination_gap)
        };
        let (loops, ok, _) = term_of(&term("@decreases n - i", ""));
        assert_eq!((loops, ok), (1, true));
        let (loops, ok, gap) = term_of(&term("", ""));
        assert_eq!((loops, ok), (1, false));
        assert!(gap.unwrap().1.contains("no @decreases"));
        let (_, ok, gap) = term_of("@verify\nfunction f(n: number): number { return f(n); }");
        assert!(!ok);
        assert!(gap.unwrap().1.contains("recursive"));
        // A loop-free caller of a looping helper without @decreases is not total either.
        let (_, ok, gap) = term_of(&format!(
            "{}@verify\nfunction g(n: number): number {{ return f(n); }}",
            term("", "")
        ));
        // The first function in the file is `f`, which has the gap itself.
        assert!(!ok && gap.is_some());
        let (loops, ok, _) = term_of("@verify\nfunction f(n: number): number { return n; }");
        assert_eq!((loops, ok), (0, true));
    }

    #[test]
    fn new_smt_ops_export_or_fail_cleanly_in_lean() {
        let obs = plan_of(
            "@requires Number.isInteger(x) && Number.isInteger(y) && y !== 0\n@ensures Math.abs(result) < Math.abs(y) && Math.floor(x / 2) <= Math.max(x, 0)\nfunction f(x: number, y: number): number { return x % y; }",
            false,
        )
        .unwrap();
        for (i, o) in obs.iter().enumerate() {
            let r = to_lean(o, &theorem_name("f", i + 1), "");
            if let Ok(t) = r {
                assert!(t.contains("theorem"));
            }
        }
        assert!(
            obs.iter()
                .any(|o| to_lean(o, "t", "").is_ok_and(|t| t.contains(" % "))),
            "mod is translated"
        );
        let fobs = plan_of(
            "@requires x >= 0\n@ensures result === Math.abs(x)\nfunction f(x: number): number { return Math.abs(x); }",
            true,
        )
        .unwrap();
        for o in &fobs {
            let _ = to_lean(o, "t", "");
        }
    }
}

#[cfg(test)]
mod recursion_tests {
    use super::*;

    fn plans(src: &str) -> Vec<FunctionPlan> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        plan(&m)
    }

    /// z3 verdicts per function: `Some(true)` when everything proves.
    fn proves(src: &str) -> Option<Vec<bool>> {
        let mut out = Vec::new();
        for p in plans(src) {
            let mut all = true;
            for o in p.obligations.expect("not skipped") {
                match check(&o, std::path::Path::new("z3"), 30) {
                    Verdict::Proved => {}
                    Verdict::Refuted(_) => all = false,
                    Verdict::Unknown(m) if m.contains("could not run") => return None,
                    Verdict::Unknown(m) => panic!("{m}"),
                }
            }
            out.push(all);
        }
        Some(out)
    }

    const SUM: &str = "@requires Number.isInteger(n) && n >= 0\n@ensures result === n * (n + 1) / 2\nDEC\nfunction sum(n: number): number {\n  if (n === 0) { return 0; }\n  return n + sum(ARG);\n}\n";

    fn sum(dec: &str, arg: &str) -> String {
        SUM.replace("DEC", dec).replace("ARG", arg)
    }

    #[test]
    fn recursion_without_decreases_is_modular_but_not_total() {
        let src = sum("", "n - 1");
        if let Some(v) = proves(&src) {
            assert_eq!(v, [true]);
        }
        let p = &plans(&src)[0];
        assert!(p.recursive && !p.terminates);
        assert!(
            p.termination_gap
                .as_ref()
                .unwrap()
                .1
                .contains("no @decreases")
        );
    }

    #[test]
    fn calls_in_array_construction_participate_in_termination() {
        for expr in [
            "[f()][0]",
            "new Array(1).fill(f())[0]",
            "new Array(f()).fill(0).length",
        ] {
            let src = format!("@ensures result === 0\nfunction f(): number {{ return {expr}; }}");
            let p = &plans(&src)[0];
            assert!(p.obligations.is_ok(), "{expr}: {:?}", p.obligations);
            assert!(p.recursive && !p.terminates, "{expr}");
        }
        let src = "@requires Number.isInteger(n) && n >= 0
                   @decreases n
                   @ensures result >= 0
                   function f(n: number): number {
                       if (n === 0) { return 0; }
                       return [f(n - 1)][0];
                   }";
        let p = &plans(src)[0];
        assert!(p.recursive && p.terminates);
        assert!(
            p.obligations
                .as_ref()
                .unwrap()
                .iter()
                .any(|o| o.what.contains("decreases the measure"))
        );
        if let Some(v) = proves(src) {
            assert_eq!(v, [true]);
            assert_eq!(proves(&src.replace("f(n - 1)", "f(n)")), Some(vec![false]));
        }
    }

    #[test]
    fn circular_specs_are_rejected_but_nested_calls_work() {
        for src in [
            "@ensures result === f(x)\nfunction f(x: number): number { return x; }",
            "@ensures result === g(x)\nfunction f(x: number): number { return x; }
             @ensures result === f(x)\nfunction g(x: number): number { return x; }",
        ] {
            for p in plans(src) {
                let err = p.obligations.unwrap_err();
                assert!(err.message.contains("circular contract"), "{err:?}");
            }
        }
        let nested = "@ensures result === x\nfunction id(x: number): number { return x; }
                      @ensures result === y\nfunction twice(y: number): number { return id(id(y)); }";
        assert!(plans(nested).iter().all(|p| p.obligations.is_ok()));
    }

    #[test]
    fn void_result_cannot_be_assumed_true() {
        let src =
            "function noop(): void {}\n@ensures result\nfunction f(): boolean { return noop(); }";
        assert!(
            plans(src)[0]
                .obligations
                .as_ref()
                .unwrap_err()
                .message
                .contains("void function")
        );
    }

    #[test]
    fn decreases_on_recursion_proves_termination() {
        let src = sum("@decreases n", "n - 1");
        let p = &plans(&src)[0];
        assert!(p.recursive && p.terminates, "{:?}", p.termination_gap);
        let whats: Vec<String> = p
            .obligations
            .as_ref()
            .unwrap()
            .iter()
            .map(|o| o.what.clone())
            .collect();
        assert!(whats.iter().any(|w| w.contains("decreases the measure")));
        if let Some(v) = proves(&src) {
            assert_eq!(v, [true]);
        }
        // A bad argument or a bad measure is refuted.
        if let Some(v) = proves(&sum("@decreases n", "n")) {
            assert_eq!(v, [false]);
        }
        if let Some(v) = proves(&sum("@decreases 0 - n", "n - 1")) {
            assert_eq!(v, [false]);
        }
    }

    #[test]
    fn jsdoc_decreases_on_recursion() {
        let src = "/**\n * @requires Number.isInteger(n) && n >= 0\n * @ensures result >= 0\n * @decreases n\n */\nfunction f(n: number): number {\n  if (n === 0) { return 0; }\n  return f(n - 1);\n}\n";
        let p = &plans(src)[0];
        assert!(p.terminates, "{:?}", p.termination_gap);
    }

    #[test]
    fn mutual_recursion_needs_every_measure() {
        let both = "@requires Number.isInteger(n) && n >= 0\n@ensures result === (n % 2 === 0)\n@decreases n\nfunction isEven(n: number): boolean {\n  if (n === 0) { return true; }\n  return isOdd(n - 1);\n}\n@requires Number.isInteger(n) && n >= 0\n@ensures result === (n % 2 === 1)\n@decreases n\nfunction isOdd(n: number): boolean {\n  if (n === 0) { return false; }\n  return isEven(n - 1);\n}\n";
        assert!(plans(both).iter().all(|p| p.terminates));
        if let Some(v) = proves(both) {
            assert_eq!(v, [true, true]);
        }
        let one = both.replacen("@decreases n\n", "", 2).replacen(
            "function isEven",
            "@decreases n\nfunction isEven",
            1,
        );
        let ps = plans(&one);
        assert!(ps.iter().all(|p| !p.terminates && p.recursive));
        assert!(
            ps[0]
                .termination_gap
                .as_ref()
                .unwrap()
                .1
                .contains("`isOdd` has no @decreases")
        );
    }

    #[test]
    fn caller_of_terminating_recursion_terminates() {
        let src = format!(
            "{}@requires Number.isInteger(n) && n >= 0\n@ensures result >= 0\nfunction g(n: number): number {{ return sum(n) + 0; }}\n",
            sum("@decreases n", "n - 1")
        );
        let ps = plans(&src);
        assert!(ps[1].terminates && !ps[1].recursive);
    }

    #[test]
    fn fib_and_gcd_prove() {
        let src = "@requires Number.isInteger(n) && n >= 0\n@ensures result >= 0 && (n < 2 ? result === n : result >= 1)\n@decreases n\nfunction fib(n: number): number {\n  if (n < 2) { return n; }\n  return fib(n - 1) + fib(n - 2);\n}\n@requires Number.isInteger(a) && Number.isInteger(b) && a >= 0 && b >= 0\n@ensures result >= 0\n@decreases b\nfunction gcd(a: number, b: number): number {\n  if (b === 0) { return a; }\n  return gcd(b, a % b);\n}\n";
        if let Some(v) = proves(src) {
            assert_eq!(v, [true, true]);
        }
    }
}

#[cfg(test)]
mod union_tests {
    use super::*;

    /// `Some(true)` when every obligation of the first function proves; `None`
    /// without z3.
    fn proves(src: &str) -> Option<bool> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let obs = plan(&m).remove(0).obligations.expect("not skipped");
        let mut all = true;
        for o in &obs {
            match check(o, std::path::Path::new("z3"), 20) {
                Verdict::Proved => {}
                Verdict::Refuted(_) => all = false,
                Verdict::Unknown(m) if m.contains("could not run") => return None,
                Verdict::Unknown(m) => panic!("{m}"),
            }
        }
        Some(all)
    }

    fn check_cases(cases: &[(&str, bool)]) {
        for (src, want) in cases {
            if let Some(got) = proves(src) {
                assert_eq!(got, *want, "{src}");
            }
        }
    }

    const SHAPE: &str = "type S = { kind: \"c\"; r: number } | { kind: \"q\"; s: number };\n";

    #[test]
    fn literal_types_preserve_lone_surrogates() {
        check_cases(&[
            (
                r#"@ensures result === "\uFFFD"
const typed = (x: "\uD800"): string => x;"#,
                false,
            ),
            (
                r#"@ensures result === "\uD800"
function item(x: "\uD800"): string { return x.split("")[0]; }"#,
                true,
            ),
            (
                r#"@ensures result !== "\uDFFF"
function tail(x: "\uDFFF"): string { return x.slice(0, 1); }"#,
                false,
            ),
            (
                r#"type Choice = {tag: "\uD800"; x: number} | {tag: "\uFFFD"; y: number};
@ensures result === (c.tag === "\uD800" ? c.x : c.y)
function choose(c: Choice): number { return c.tag === "\uD800" ? c.x : c.y; }"#,
                true,
            ),
        ]);
        assert_eq!(
            show_lits(&[Lit::Str(vec![0xd800]), Lit::Str(vec![0xfffd])]),
            "\"\\uD800\" | \"\u{FFFD}\""
        );
    }

    #[test]
    fn using_an_optional_needs_narrowing() {
        check_cases(&[
            (
                "/** @verify */\nfunction f(x: number | undefined): number { return x + 1; }",
                false,
            ),
            (
                "/** @requires x !== undefined */\nfunction f(x: number | undefined): number { return x + 1; }",
                true,
            ),
            (
                "/** @ensures result >= 0 */\nfunction f(x?: number): number { if (x === undefined) { return 0; } return x < 0 ? 0 : x; }",
                true,
            ),
            (
                "/** @ensures result >= 0 */\nfunction f(x: number | null): number { if (x != null && x > 0) { return x; } return 0; }",
                true,
            ),
            (
                "/** @ensures result === 0 */\nfunction f(x: number | undefined): number { return x ?? 1; }",
                false,
            ),
            (
                "/** @ensures result === 1 */\nfunction f(x: number | undefined): number { if (x !== undefined) { return 1; } return 1; }",
                true,
            ),
        ]);
    }

    #[test]
    fn returning_undefined_needs_an_optional_type() {
        check_cases(&[
            (
                "/** @ensures result === undefined || result === 1 */\nfunction f(x: boolean): number | undefined { if (x) { return 1; } return undefined; }",
                true,
            ),
            (
                "/** @ensures result !== undefined */\nfunction f(x: boolean): number | undefined { if (x) { return 1; } return undefined; }",
                false,
            ),
        ]);
        let m = shakeits_syntax::parse_module(
            "/** @verify */\nfunction f(): number { return undefined; }",
        );
        assert!(plan(&m).remove(0).obligations.is_err());
    }

    #[test]
    fn conditional_unions_match_discriminants_and_fields_by_name() {
        let source = r#"type A = {kind:"file";path:string;name:string} | {kind:"none"};
type B = {kind:"file";name:string;path:string} | {kind:"none"};
@requires !first && b.kind === "file"
@ensures result === b.name
function selectedPath(first:boolean,a:A,b:B):string {
  const chosen=first?a:b;
  return chosen.kind === "file" ? chosen.path : "";
}"#;
        for (idx, src) in [
            source.to_string(),
            source.replace(
                r#"{kind:"file";name:string;path:string} | {kind:"none"}"#,
                r#"{kind:"none"} | {kind:"file";name:string;path:string}"#,
            ),
        ]
        .into_iter()
        .enumerate()
        {
            for correct in [false, true] {
                let src = if correct {
                    src.replace("result === b.name", "result === b.path")
                } else {
                    src.clone()
                };
                let m = shakeits_syntax::parse_module(&src);
                assert!(m.errors.is_empty(), "{:?}", m.errors);
                for float in [false, true] {
                    let obs = plan_with(&m, Options { float })
                        .remove(0)
                        .obligations
                        .unwrap();
                    let post = obs.last().expect("must check the postcondition");
                    if !float {
                        let lean = to_lean(post, "selectedPath", "").unwrap();
                        assert!(
                            lean.contains(&format!("then p_a_0__path else p_b_{idx}__path")),
                            "{lean}"
                        );
                    }
                    match check(post, std::path::Path::new("z3"), 10) {
                        Verdict::Proved if correct => {}
                        Verdict::Refuted(_) if !correct => {}
                        Verdict::Unknown(msg) if msg.contains("could not run") => {}
                        v => panic!("{v:?}\n{src}\n{}", post.script),
                    }
                }
            }
        }
    }

    #[test]
    fn conditional_unions_reject_incompatible_payloads() {
        for b in [
            r#"{kind:"ok"; other:number} | {kind:"err"}"#,
            r#"{kind:"ok"} | {kind:"err"}"#,
            r#"{kind:"ok"; value:number; extra:number} | {kind:"err"}"#,
            r#"{kind:"ok"; value:number} | {kind:"missing"}"#,
        ] {
            let src = format!(
                r#"type A = {{kind:"ok";value:number}} | {{kind:"err"}};
type B = {b};
@verify
function f(first:boolean, a:A, b:B):boolean {{
  const chosen = first ? a : b;
  return chosen.kind === "ok";
}}"#
            );
            let m = shakeits_syntax::parse_module(&src);
            assert!(m.errors.is_empty(), "{:?}", m.errors);
            let e = plan(&m).remove(0).obligations.unwrap_err();
            assert!(e.message.contains("both branches"), "{src}: {e:?}");
        }
    }

    #[test]
    fn discriminated_union_fields_need_the_tag() {
        let case = |contract: &str, body: &str| {
            format!("{SHAPE}/**\n * {contract}\n */\nfunction f(s: S): number {{ {body} }}")
        };
        let unnarrowed = case("@verify", "return s.r;");
        let narrowed = case(
            "@ensures result === s.r",
            "if (s.kind === \"c\") { return s.r; } return 0 - 1;",
        );
        let wrong = case(
            "@ensures result === s.r",
            "if (s.kind === \"q\") { return s.r; } return 0;",
        );
        let by_switch = case(
            "@ensures result === (s.kind === \"c\" ? s.r : s.s)",
            "switch (s.kind) { case \"c\": return s.r; case \"q\": return s.s; }",
        );
        let required = case(
            "@requires s.kind === \"c\"\n * @ensures result === s.r",
            "return s.r;",
        );
        check_cases(&[
            (&unnarrowed, false),
            (&narrowed, false),
            (&wrong, false),
            (&by_switch, true),
            (&required, true),
        ]);
    }

    #[test]
    fn literal_unions_are_assumed_for_params_and_proved_for_results() {
        check_cases(&[
            (
                "/** @ensures result === 1 || result === 2 */\nfunction f(a: 1 | 2): number { return a; }",
                true,
            ),
            (
                "/** @verify */\nfunction f(a: number): 1 | 2 { return a; }",
                false,
            ),
            (
                "/** @ensures result === \"x\" || result === \"y\" */\nfunction f(a: \"x\" | \"y\"): string { return a; }",
                true,
            ),
            (
                "/** @verify */\nfunction f(a: string): \"x\" | \"y\" { return a; }",
                false,
            ),
            (
                "/** @verify */\nfunction f(a: string): \"x\" | \"y\" { return a === \"x\" ? \"x\" : \"y\"; }",
                true,
            ),
        ]);
    }

    #[test]
    fn unsupported_unions_are_clear_errors() {
        for src in [
            "/** @verify */\nfunction f(a: number | string): number { return 1; }",
            "/** @verify */\nfunction f(a: { x: number } | { y: number }): number { return 1; }",
            "/** @verify */\nfunction f(a: number | null | undefined): number { return 1; }",
            "/** @verify */\nfunction f(a: (number | undefined)[]): number { return 1; }",
        ] {
            let m = shakeits_syntax::parse_module(src);
            let bad = !m.errors.is_empty()
                || m.functions
                    .iter()
                    .any(|f| f.body.is_err() || f.params.is_empty());
            assert!(
                bad || plan(&m).iter().any(|p| p.obligations.is_err()),
                "{src}"
            );
        }
    }

    #[test]
    fn new_values_do_not_crash_lean_export() {
        let m = shakeits_syntax::parse_module(&format!(
            "{SHAPE}/** @verify */\nfunction f(s: S, x?: number): number {{ return s.kind === \"c\" ? s.r : x ?? 0; }}\n"
        ));
        for p in plan(&m) {
            for (n, ob) in p.obligations.unwrap().iter().enumerate() {
                let _ = to_lean(ob, &theorem_name(&p.name, n), "");
            }
        }
    }
}

#[cfg(test)]
mod class_tests {
    use super::*;

    /// Verdict per function; `None` when z3 is not installed.
    fn verdicts(src: &str) -> Option<Vec<(String, bool)>> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let mut out = Vec::new();
        for p in plan(&m) {
            let mut ok = true;
            for o in p.obligations.expect("not skipped") {
                match check(&o, std::path::Path::new("z3"), 20) {
                    Verdict::Proved => {}
                    Verdict::Refuted(_) => ok = false,
                    Verdict::Unknown(m) if m.contains("could not run") => return None,
                    Verdict::Unknown(m) => panic!("{m}"),
                }
            }
            out.push((p.name, ok));
        }
        Some(out)
    }

    #[test]
    fn methods_use_this_fields_params_and_result() {
        let src = "class Acc {\n balance: number;\n limit: number;\n @requires amount > 0 && this.balance - amount >= -this.limit\n @ensures result >= -this.limit\n after(amount: number): number { return this.balance - amount; }\n @ensures result >= -this.limit\n bad(amount: number): number { return this.balance - amount; }\n @requires lo <= hi\n @ensures result >= lo && result <= hi\n static clamp(x: number, lo: number, hi: number): number { return Math.min(Math.max(x, lo), hi); }\n}\n";
        let Some(v) = verdicts(src) else { return };
        assert_eq!(
            v,
            [
                ("Acc.after".to_string(), true),
                ("Acc.bad".to_string(), false),
                ("Acc.clamp".to_string(), true)
            ]
        );
    }

    #[test]
    fn constructor_fields_are_captured_before_later_mutations() {
        let src = "@invariant this.n === 1
class Wrong {
    n: number;
    @ensures this.n === 1
    constructor() {
        const a = [1, 2];
        this.n = a.length;
        const last = a.pop();
    }
}
@invariant this.before === 2
class Snapshot {
    after: number;
    before: number;
    copy: number[];
    @ensures this.before === 2 && this.after === 1
    @ensures this.copy.length === 2 && this.copy[1] === 2
    constructor() {
        const a = [1, 2];
        this.before = a.length;
        this.copy = a.slice();
        const last = a.pop();
        this.after = a.length;
    }
}";
        let Some(v) = verdicts(src) else { return };
        assert_eq!(
            v,
            [
                ("Wrong.constructor".into(), false),
                ("Snapshot.constructor".into(), true)
            ]
        );
    }

    #[test]
    fn constructor_cannot_retain_an_alias_of_a_mutable_array() {
        let m = shakeits_syntax::parse_module(
            "class Box {
                xs: number[];
                @ensures this.xs.length === 2
                constructor() {
                    const a = [1, 2];
                    this.xs = a;
                    const last = a.pop();
                }
            }",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let e = plan(&m).remove(0).obligations.unwrap_err();
        assert!(e.message.contains("would alias"), "{e}");
    }

    #[test]
    fn constructor_field_calls_still_affect_termination() {
        let m = shakeits_syntax::parse_module(
            "@verify
             function loop(): number { return loop(); }
             class Box {
                n: number;
                @verify
                constructor() { this.n = loop(); }
             }",
        );
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let p = plan(&m).remove(1);
        assert!(p.obligations.is_ok() && !p.terminates);
    }

    #[test]
    fn invariant_is_assumed_in_methods_and_checked_in_the_constructor() {
        let src = "@invariant this.lo <= this.hi\nclass R {\n lo: number;\n hi: number;\n @requires lo <= hi\n constructor(lo: number, hi: number) { this.lo = lo; this.hi = hi; }\n @ensures result >= 0\n width(): number { return this.hi - this.lo; }\n}\n@invariant this.lo <= this.hi\nclass S {\n lo: number;\n hi: number;\n constructor(lo: number, hi: number) { this.lo = lo; this.hi = hi; }\n}\n";
        let Some(v) = verdicts(src) else { return };
        assert_eq!(
            v,
            [
                ("R.constructor".to_string(), true),
                ("R.width".to_string(), true),
                ("S.constructor".to_string(), false)
            ]
        );
    }
}
