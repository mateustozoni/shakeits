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

mod lean;
mod leancheck;
mod smt;

use std::collections::HashMap;

use shakeits_syntax::ir::*;

pub use lean::{
    Sexp, ident, parse_sexps, project_files, theorem_name, to_lean, write_project, write_theorem,
};
pub use leancheck::{
    ProofChecker, ProofStatus, check_proof_text, forbidden_tokens, lake_available, statement_of,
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
        .map(|f| FunctionPlan {
            name: f.name.clone(),
            line: f.line,
            obligations: match &f.body {
                Err(e) => Err(e.clone()),
                Ok(body) => Gen::new(&funcs, f, opts.float).run(f, body),
            },
        })
        .collect()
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
    /// An array parameter: `(Array Int Real)` plus its length (sort Int).
    Arr { arr: String, len: String },
    /// An SMT term of sort String: a sequence of UTF-16 code units (DESIGN A16).
    Str(String),
    /// An immutable object, flattened: one value per field. There is no SMT
    /// term for the object as a whole.
    Obj(Vec<(String, Val)>),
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
        Val::Arr { .. } => Ty::NumberArray,
        Val::Str(_) => Ty::String,
        Val::Obj(fs) => Ty::Object(fs.iter().map(|(n, v)| (n.clone(), ty_of(v))).collect()),
    }
}

/// Does `v` have exactly the shape of `ty`?
fn conforms(v: &Val, ty: &Ty) -> bool {
    match (v, ty) {
        (Val::Num(_) | Val::Int(_), Ty::Number)
        | (Val::Bool(_), Ty::Boolean)
        | (Val::Arr { .. }, Ty::NumberArray)
        | (Val::Str(_), Ty::String) => true,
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

/// `c ? a : b` as a term; objects are merged field by field.
fn ite(float: bool, c: &str, a: Val, b: Val, line: Line) -> R<Val> {
    Ok(match (a, b) {
        (Val::Int(a), Val::Int(b)) => Val::Int(format!("(ite {c} {a} {b})")),
        (a @ (Val::Int(_) | Val::Num(_)), b @ (Val::Int(_) | Val::Num(_))) => {
            Val::Num(format!("(ite {c} {} {})", numt(float, &a), numt(float, &b)))
        }
        (Val::Bool(a), Val::Bool(b)) => Val::Bool(format!("(ite {c} {a} {b})")),
        (Val::Str(a), Val::Str(b)) => Val::Str(format!("(ite {c} {a} {b})")),
        (Val::Obj(fa), Val::Obj(fb)) if fa.len() == fb.len() => {
            let mut out = Vec::new();
            for (n, a) in fa {
                let Some((_, b)) = fb.iter().find(|(m, _)| *m == n) else {
                    return err(
                        line,
                        "both branches of `?:` must build the same object type",
                    );
                };
                out.push((n, ite(float, c, a, b.clone(), line)?));
            }
            Val::Obj(out)
        }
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
    /// Facts assumed on this path (SMT Bool terms).
    path: Vec<String>,
    /// Value of `result` while checking `@ensures`.
    result: Option<Val>,
    /// Parameter values on entry: what `@ensures` sees, since a reassigned
    /// parameter is invisible to the caller.
    entry: HashMap<String, Val>,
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
        }
    }

    fn run(mut self, f: &Function, body: &[Stmt]) -> R<Vec<Obligation>> {
        let mut st = State::default();
        for (name, ty) in &f.params {
            let smt = format!("p_{name}");
            let int = *ty == Ty::Number && !self.float && states_integer(&f.requires, name);
            let v = self.declare_val(ty, &smt, name, &mut st.path, int, true, None, f.line)?;
            st.env.insert(name.clone(), v);
        }
        st.entry = st.env.clone();
        // Preconditions are checked for well-formedness left to right, then assumed.
        for req in &f.requires {
            let c = self.eval_bool(req, &mut st)?;
            st.path.push(c);
        }
        self.exec(body, st, f)?;
        Ok(self.obligations)
    }

    /// Declare solver constants for a value of type `ty`, named after `smt`.
    /// `int` makes a top-level number an Int; `watch` shows it in
    /// counterexamples as `display`; `no_arrays` is an error message for
    /// contexts where an array cannot be made up.
    #[allow(clippy::too_many_arguments)]
    fn declare_val(
        &mut self,
        ty: &Ty,
        smt: &str,
        display: &str,
        path: &mut Vec<String>,
        int: bool,
        watch: bool,
        no_arrays: Option<&str>,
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
                Val::Str(smt.to_string())
            }
            Ty::NumberArray => {
                if let Some(msg) = no_arrays {
                    return err(line, msg);
                }
                let len = format!("{smt}__len");
                let elem = if self.float { FLOAT64 } else { "Real" };
                self.decls
                    .push(format!("(declare-const {smt} (Array Int {elem}))"));
                self.decls.push(format!("(declare-const {len} Int)"));
                path.push(format!("(>= {len} 0)"));
                if watch {
                    self.watch.push((format!("{display}.length"), len.clone()));
                }
                Val::Arr {
                    arr: smt.to_string(),
                    len,
                }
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
                        no_arrays,
                        line,
                    )?;
                    out.push((f.clone(), v));
                }
                Val::Obj(out)
            }
            Ty::Void => return err(line, "a value of type void"),
        })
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
            Stmt::Let { name, init, line } => {
                if st.env.contains_key(name) {
                    return err(
                        *line,
                        format!("`{name}` shadows another variable; rename it (not supported yet)"),
                    );
                }
                let v = self.eval(init, &mut st)?;
                st.env.insert(name.clone(), v);
                self.exec(rest, st, f)
            }
            Stmt::Assign { name, value, line } => {
                if !st.env.contains_key(name) {
                    return err(*line, format!("assignment to unknown variable `{name}`"));
                }
                let v = self.eval(value, &mut st)?;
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
                let v = value.as_ref().map(|e| self.eval(e, &mut st)).transpose()?;
                if let Some(v) = &v
                    && f.ret != Ty::Void
                    && !conforms(v, &f.ret)
                {
                    return err(
                        *line,
                        "the returned value does not have the declared return type (an object literal must have exactly the declared fields)",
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
                body,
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
                for name in assigned(body) {
                    let Some(old) = head.env.get(&name).cloned() else {
                        continue;
                    };
                    let old = &old;
                    self.fresh += 1;
                    let v = format!("v{}_{name}", self.fresh);
                    // An integer stays one only if the invariants say so,
                    // since they are all that is known about later iterations.
                    let int = matches!(old, Val::Int(_)) && states_integer(invariants, &name);
                    let ty = ty_of(old);
                    let val = self.declare_val(
                        &ty,
                        &v,
                        &name,
                        &mut head.path,
                        int,
                        false,
                        Some("arrays cannot be reassigned"),
                        *line,
                    )?;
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
                // 3. The body preserves the invariants.
                let mut iter = head.clone();
                iter.path.push(c.clone());
                let mut body_then_check = body.clone();
                body_then_check.push(Stmt::InvariantCheck {
                    invariants: invariants.clone(),
                    line: *line,
                });
                self.exec(&body_then_check, iter, f)?;
                // 4. After the loop: invariants and the negated condition.
                head.path.push(format!("(not {c})"));
                self.exec(rest, head, f)
            }
            Stmt::InvariantCheck { invariants, line } => {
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
                Ok(())
            }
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
    fn eval_under(&mut self, e: &Expr, st: &mut State, cond: String) -> R<Val> {
        let mut inner = st.clone();
        inner.path.push(cond.clone());
        let before = inner.path.len();
        let v = self.eval(e, &mut inner)?;
        let learned = &inner.path[before..];
        if !learned.is_empty() {
            st.path
                .push(format!("(=> {cond} (and true {}))", learned.join(" ")));
        }
        Ok(v)
    }

    fn eval(&mut self, e: &Expr, st: &mut State) -> R<Val> {
        let line = e.line;
        Ok(match &e.kind {
            ExprKind::Num(v) if v.fract() == 0.0 && v.abs() < 9.0e15 && !v.is_sign_negative() => {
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
                _ => return err(line, "`.length` is only supported on number[] and string"),
            },
            ExprKind::Field(o, name) => match self.eval(o, st)? {
                Val::Obj(fs) => match fs.into_iter().find(|(n, _)| n == name) {
                    Some((_, v)) => v,
                    None => return err(line, format!("the object has no field `{name}`")),
                },
                _ => return err(line, format!("`.{name}` is only supported on objects")),
            },
            ExprKind::Object(fields) => {
                let mut out = Vec::new();
                for (n, e) in fields {
                    out.push((n.clone(), self.eval(e, st)?));
                }
                Val::Obj(out)
            }
            ExprKind::Method(o, name, args) => self.method(o, name, args, st, line)?,
            ExprKind::Index(a, i) => match self.eval(a, st)? {
                Val::Arr { arr, len } => {
                    let i = self.eval_numeric(i, st)?;
                    let i = self.checked_index(&i, &len, "array", st, line);
                    Val::Num(format!("(select {arr} {i})"))
                }
                Val::Str(s) => {
                    let i = self.eval_numeric(i, st)?;
                    let i = self.checked_index(&i, &format!("(str.len {s})"), "string", st, line);
                    Val::Str(format!("(str.at {s} {i})"))
                }
                _ => return err(line, "indexing is only supported on number[] and string"),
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
                Val::Int(t) if self.float && t == "0" => Val::Num(fp_literal(-0.0)),
                Val::Int(t) => Val::Int(format!("(- {t})")),
                v if self.float => Val::Num(format!("(fp.neg {})", numt(true, &v))),
                v => Val::Num(format!("(- {})", numt(false, &v))),
            },
            ExprKind::Unary(UnOp::Not, a) => Val::Bool(format!("(not {})", self.eval_bool(a, st)?)),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), l, r) => {
                let l = self.eval_bool(l, st)?;
                let guard = if *op == BinOp::Or {
                    format!("(not {l})")
                } else {
                    l.clone()
                };
                let Val::Bool(r) = self.eval_under(r, st, guard)? else {
                    return err(line, "expected a boolean");
                };
                let smt_op = match op {
                    BinOp::And => "and",
                    BinOp::Or => "or",
                    _ => "=>",
                };
                Val::Bool(format!("({smt_op} {l} {r})"))
            }
            ExprKind::Binary(op, l, r) => {
                let lv = self.eval(l, st)?;
                let rv = self.eval(r, st)?;
                // Integer arithmetic (lengths, small literals) stays exact in
                // both modes; in float mode a division is a double division.
                let both_int = matches!((&lv, &rv), (Val::Int(_), Val::Int(_)))
                    && !(self.float && *op == BinOp::Div);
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
                    (BinOp::Eq | BinOp::Ne, Val::Obj(_), _)
                    | (BinOp::Eq | BinOp::Ne, _, Val::Obj(_)) => {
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
                let a = self.eval_under(a, st, c.clone())?;
                let b = self.eval_under(b, st, format!("(not {c})"))?;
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

    /// `s.charAt(i)`, `s.startsWith(t)`, ... on a string.
    fn method(
        &mut self,
        obj: &Expr,
        name: &str,
        args: &[Expr],
        st: &mut State,
        line: Line,
    ) -> R<Val> {
        let Val::Str(s) = self.eval(obj, st)? else {
            return err(line, format!("`.{name}(...)` is only supported on strings"));
        };
        let len = format!("(str.len {s})");
        match name {
            "charAt" => {
                let i = self.eval_numeric(&args[0], st)?;
                let i = self.checked_index(&i, &len, "string", st, line);
                Ok(Val::Str(format!("(str.at {s} {i})")))
            }
            "startsWith" | "endsWith" | "includes" | "indexOf" => {
                let Val::Str(t) = self.eval(&args[0], st)? else {
                    return err(line, format!("`.{name}` needs a string argument"));
                };
                Ok(match name {
                    "startsWith" => Val::Bool(format!("(str.prefixof {t} {s})")),
                    "endsWith" => Val::Bool(format!("(str.suffixof {t} {s})")),
                    "includes" => Val::Bool(format!("(str.contains {s} {t})")),
                    _ => Val::Int(format!("(str.indexof {s} {t} 0)")),
                })
            }
            "slice" => {
                let what = "string slice arguments are non-negative integers (negative indices count from the end in JS and are not modelled)";
                let a = self.eval_numeric(&args[0], st)?;
                let a = self.nat_arg(&a, what, st, line);
                let b = match args.get(1) {
                    Some(b) => {
                        let b = self.eval_numeric(b, st)?;
                        self.nat_arg(&b, what, st, line)
                    }
                    None => len,
                };
                // substr clamps like slice does for non-negative arguments:
                // empty when a >= len or b <= a, otherwise s[a .. min(b, len)].
                Ok(Val::Str(format!("(str.substr {s} {a} (- {b} {a}))")))
            }
            _ => err(line, format!("method `.{name}` is not supported")),
        }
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
        if callee.params.len() != args.len() {
            return err(
                line,
                format!("`{name}` expects {} arguments", callee.params.len()),
            );
        }
        let mut callee_st = State {
            path: st.path.clone(),
            ..State::default()
        };
        for ((pname, pty), a) in callee.params.iter().zip(args) {
            let v = self.eval(a, st)?;
            if !conforms(&v, pty) {
                return err(
                    line,
                    format!("argument `{pname}` of `{name}` does not have the parameter's type"),
                );
            }
            callee_st.env.insert(pname.clone(), v);
        }
        callee_st.path = st.path.clone();

        let saved = std::mem::replace(&mut self.assume_mode, true);
        let mut pres = Vec::new();
        for req in &callee.requires {
            pres.push((self.eval_bool(req, &mut callee_st)?, req.line));
        }
        self.assume_mode = saved;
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
        let result = match &callee.ret {
            Ty::Void => Val::Bool("true".into()),
            ty => {
                let int = *ty == Ty::Number && !self.float && result_is_integer(&callee.ensures);
                self.declare_val(
                    ty,
                    &r,
                    "",
                    &mut st.path,
                    int,
                    false,
                    Some("functions returning arrays cannot be called yet"),
                    line,
                )?
            }
        };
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
/// convert exactly (lengths and small literals are far below 2^53).
fn numt(float: bool, v: &Val) -> String {
    match v {
        Val::Int(t) if float => match t.parse::<i64>() {
            Ok(n) if n.unsigned_abs() < 1 << 53 => fp_literal(n as f64),
            _ => format!("((_ to_fp 11 53) RNE (to_real {t}))"),
        },
        Val::Int(t) => format!("(to_real {t})"),
        Val::Num(t) | Val::Bool(t) | Val::Str(t) => t.clone(),
        Val::Arr { arr, .. } => arr.clone(),
        Val::Obj(_) => String::new(),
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
            Stmt::Assign { name, .. } => {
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
            Stmt::While { body, .. } => {
                for n in assigned(body) {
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
    fn slice_requires_non_negative_integers() {
        let o =
            plan_of("@verify\nfunction f(s: string, a: number): string { return s.slice(a); }\n")
                .unwrap();
        assert!(o[0].what.contains("non-negative"));
        assert!(o[0].script.contains("(and (is_int p_a) (<= 0.0 p_a))"));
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
        assert!(e.message.contains("return type"), "{}", e.message);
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
