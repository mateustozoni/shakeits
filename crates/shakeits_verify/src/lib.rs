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

mod smt;

use std::collections::HashMap;

use shakeits_syntax::ir::*;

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

/// Generate the obligations for every opted-in function in `module`.
pub fn plan(module: &Module) -> Vec<FunctionPlan> {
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
                Ok(body) => Gen::new(&funcs, f).run(f, body),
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
    /// An SMT term of sort Real.
    Num(String),
    /// An SMT term of sort Bool.
    Bool(String),
    /// An array parameter: `(Array Int Real)` plus its length (sort Int).
    Arr { arr: String, len: String },
}

#[derive(Clone, Default)]
struct State {
    env: HashMap<String, Val>,
    /// Facts assumed on this path (SMT Bool terms).
    path: Vec<String>,
    /// Value of `result` while checking `@ensures`.
    result: Option<Val>,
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
}

impl<'m> Gen<'m> {
    fn new(funcs: &'m HashMap<&'m str, &'m Function>, f: &Function) -> Self {
        Gen {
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
            let v = match ty {
                Ty::Number => {
                    self.decls.push(format!("(declare-const {smt} Real)"));
                    self.watch.push((name.clone(), smt.clone()));
                    Val::Num(smt)
                }
                Ty::Boolean => {
                    self.decls.push(format!("(declare-const {smt} Bool)"));
                    self.watch.push((name.clone(), smt.clone()));
                    Val::Bool(smt)
                }
                Ty::NumberArray => {
                    let len = format!("{smt}__len");
                    self.decls
                        .push(format!("(declare-const {smt} (Array Int Real))"));
                    self.decls.push(format!("(declare-const {len} Int)"));
                    st.path.push(format!("(>= {len} 0)"));
                    self.watch.push((format!("{name}.length"), len.clone()));
                    Val::Arr { arr: smt, len }
                }
                Ty::Void => return err(f.line, "parameter of type void"),
            };
            st.env.insert(name.clone(), v);
        }
        // Preconditions are checked for well-formedness left to right, then assumed.
        for req in &f.requires {
            let c = self.eval_bool(req, &mut st)?;
            st.path.push(c);
        }
        self.exec(body, st, f)?;
        Ok(self.obligations)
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
                self.check_ensures(f, &st, v, *line)
            }
            Stmt::Assert { cond, line } => {
                let c = self.eval_bool(cond, &mut st)?;
                self.oblige(&st, c.clone(), "console.assert".into(), *line);
                st.path.push(c);
                self.exec(rest, st, f)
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

    fn eval_num(&mut self, e: &Expr, st: &mut State) -> R<String> {
        match self.eval(e, st)? {
            Val::Num(t) => Ok(t),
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
            ExprKind::Num(v) => Val::Num(real_literal(*v)),
            ExprKind::Bool(b) => Val::Bool(b.to_string()),
            ExprKind::Var(n) => match st.env.get(n) {
                Some(v) => v.clone(),
                None => return err(line, format!("unknown variable `{n}`")),
            },
            ExprKind::Result => match &st.result {
                Some(v) => v.clone(),
                None => return err(line, "`result` used where there is no return value"),
            },
            ExprKind::Length(a) => match self.eval(a, st)? {
                Val::Arr { len, .. } => Val::Num(format!("(to_real {len})")),
                _ => return err(line, "`.length` is only supported on number[]"),
            },
            ExprKind::Index(a, i) => {
                let Val::Arr { arr, len } = self.eval(a, st)? else {
                    return err(line, "indexing is only supported on number[]");
                };
                let i = self.eval_num(i, st)?;
                self.oblige(
                    st,
                    format!("(and (is_int {i}) (<= 0.0 {i}) (< {i} (to_real {len})))"),
                    "array index is an integer within bounds".into(),
                    line,
                );
                Val::Num(format!("(select {arr} (to_int {i}))"))
            }
            ExprKind::IsInteger(a) => Val::Bool(format!("(is_int {})", self.eval_num(a, st)?)),
            ExprKind::Unary(UnOp::Neg, a) => Val::Num(format!("(- {})", self.eval_num(a, st)?)),
            ExprKind::Unary(UnOp::Not, a) => Val::Bool(format!("(not {})", self.eval_bool(a, st)?)),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), l, r) => {
                let l = self.eval_bool(l, st)?;
                let guard = if *op == BinOp::And {
                    l.clone()
                } else {
                    format!("(not {l})")
                };
                let Val::Bool(r) = self.eval_under(r, st, guard)? else {
                    return err(line, "expected a boolean");
                };
                let smt_op = if *op == BinOp::And { "and" } else { "or" };
                Val::Bool(format!("({smt_op} {l} {r})"))
            }
            ExprKind::Binary(op, l, r) => {
                let lv = self.eval(l, st)?;
                let rv = self.eval(r, st)?;
                match (op, lv, rv) {
                    (BinOp::Eq | BinOp::Ne, Val::Num(a), Val::Num(b))
                    | (BinOp::Eq | BinOp::Ne, Val::Bool(a), Val::Bool(b)) => {
                        let eq = format!("(= {a} {b})");
                        Val::Bool(if *op == BinOp::Eq {
                            eq
                        } else {
                            format!("(not {eq})")
                        })
                    }
                    (_, Val::Num(a), Val::Num(b)) => {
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
                        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) {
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
                match (a, b) {
                    (Val::Num(a), Val::Num(b)) => Val::Num(format!("(ite {c} {a} {b})")),
                    (Val::Bool(a), Val::Bool(b)) => Val::Bool(format!("(ite {c} {a} {b})")),
                    _ => return err(line, "both branches of `?:` must be number or boolean"),
                }
            }
            ExprKind::Call(name, args) => self.call(name, args, st, line)?,
        })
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
        for ((pname, _), a) in callee.params.iter().zip(args) {
            let v = self.eval(a, st)?;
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
        let result = match callee.ret {
            Ty::Number => {
                self.decls.push(format!("(declare-const {r} Real)"));
                Val::Num(r)
            }
            Ty::Boolean => {
                self.decls.push(format!("(declare-const {r} Bool)"));
                Val::Bool(r)
            }
            Ty::Void => Val::Bool("true".into()),
            Ty::NumberArray => return err(line, "functions returning arrays cannot be called yet"),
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
        assert!(o[0].script.contains("(assert (< p_x 0.0))"));
        assert!(o[1].script.contains("(assert (not (< p_x 0.0)))"));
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
        assert!(post.script.contains("(assert (> r1_g 1.0))"));
    }
}
