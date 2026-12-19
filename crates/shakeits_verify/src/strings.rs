//! String methods (docs/DESIGN.md A16, A17, A27).
//!
//! Every method here either has a total, deterministic SMT definition or
//! introduces fresh constants that are *functionally* defined (exactly one
//! value satisfies the facts, for every input), so the added path facts can
//! never make a path vacuous. Arguments that JavaScript would coerce
//! (`NaN`, fractions, `undefined`) are required to be integers instead.

use super::*;

/// ECMAScript `WhiteSpace` and `LineTerminator` as one SMT-LIB regular
/// expression over single code units: TAB..CR (U+0009-U+000D, which holds
/// TAB, LF, VT, FF and CR), SPACE, NBSP, OGHAM SPACE MARK, EN QUAD..HAIR SPACE
/// (U+2000-U+200A), LS/PS (U+2028, U+2029), NNBSP, MMSP, IDEOGRAPHIC SPACE and
/// the byte order mark U+FEFF. (U+180E is not white space since Unicode 6.3.)
pub(crate) const JS_WHITESPACE_RE: &str = "(re.union (re.range \"\\u{9}\" \"\\u{d}\") (str.to_re \" \") (str.to_re \"\\u{a0}\") (str.to_re \"\\u{1680}\") (re.range \"\\u{2000}\" \"\\u{200a}\") (re.range \"\\u{2028}\" \"\\u{2029}\") (str.to_re \"\\u{202f}\") (str.to_re \"\\u{205f}\") (str.to_re \"\\u{3000}\") (str.to_re \"\\u{feff}\"))";

const ASCII_RE: &str = "(re.* (re.range \"\\u{0}\" \"\\u{7f}\"))";

/// Largest literal `n` accepted by `repeat` (the result is unrolled).
const MAX_REPEAT: u64 = 256;

/// The largest integer for which JS prints every digit exactly (2^53).
const MAX_EXACT: &str = "9007199254740992";

fn imax(a: &str, b: &str) -> String {
    format!("(ite (>= {a} {b}) {a} {b})")
}

fn imin(a: &str, b: &str) -> String {
    format!("(ite (<= {a} {b}) {a} {b})")
}

/// Resolve a `slice` index against length `len`: negative counts from the end.
fn slice_index(x: &str, len: &str) -> String {
    format!(
        "(ite (< {x} 0) {} {})",
        imax("0", &format!("(+ {len} {x})")),
        imin(x, len)
    )
}

/// Resolve a `substring` index: clamp into `[0, len]` (negative is 0).
fn clamp_index(x: &str, len: &str) -> String {
    imin(&imax(x, "0"), len)
}

/// The pairs of backing arrays of two columns of the same shape.
fn col_pairs(a: &Col, b: &Col, out: &mut Vec<(String, String)>) {
    match (a, b) {
        (Col::Num(x), Col::Num(y)) | (Col::Bool(x), Col::Bool(y)) | (Col::Str(x), Col::Str(y)) => {
            out.push((x.clone(), y.clone()));
        }
        (Col::Obj(xs), Col::Obj(ys)) => {
            for ((_, x), (_, y)) in xs.iter().zip(ys) {
                col_pairs(x, y, out);
            }
        }
        _ => {}
    }
}

/// Does the SMT term name a constant (so it can be repeated freely)?
fn is_atom(t: &str) -> bool {
    !t.contains([' ', '(', ')'])
}

impl Gen<'_> {
    /// An integer-valued `number` as an Int term; the obligation says it is one.
    fn int_arg(&mut self, v: &Val, what: &str, st: &State, line: Line) -> String {
        match v {
            Val::Int(i) => i.clone(),
            other if self.float => {
                let i = numt(true, other);
                self.oblige(st, fp_is_int(&i), what.to_string(), line);
                format!("(to_int (fp.to_real {i}))")
            }
            other => {
                let i = numt(false, other);
                self.oblige(st, format!("(is_int {i})"), what.to_string(), line);
                format!("(to_int {i})")
            }
        }
    }

    /// Repeating a long term is exponential in nesting, so name it once.
    fn name_str(&mut self, t: String, st: &mut State) -> String {
        if is_atom(&t) {
            t
        } else {
            self.bind("String", t, st)
        }
    }

    fn str_arg(&mut self, e: &Expr, name: &str, st: &mut State) -> R<String> {
        match self.eval(e, st)? {
            Val::Str(t) => Ok(t),
            _ => err(e.line, format!("`.{name}` needs a string argument")),
        }
    }

    /// `String(x)` / `${x}`: a string is itself, a boolean its name, an
    /// integer its decimal digits (A27).
    pub(crate) fn stringify_val(&mut self, v: Val, st: &mut State, line: Line) -> R<Val> {
        match v {
            Val::Str(s) => Ok(Val::Str(s)),
            Val::Bool(b) => Ok(Val::Str(format!("(ite {b} \"true\" \"false\")"))),
            Val::Num(_) | Val::Int(_) => {
                let n = self.int_arg(
                    &v,
                    "number converted to a string is an integer (fractions are not modelled)",
                    st,
                    line,
                );
                let n = if is_atom(&n) {
                    n
                } else {
                    self.bind("Int", n, st)
                };
                self.oblige(
                    st,
                    format!("(and (<= (- {MAX_EXACT}) {n}) (<= {n} {MAX_EXACT}))"),
                    "number converted to a string is within +-2^53 (JS prints inexact digits beyond)"
                        .to_string(),
                    line,
                );
                // |n| as a digit string, with its length spelled out: Z3 knows
                // little about `str.from_int` on its own.
                let m = self.bind("Int", format!("(ite (>= {n} 0) {n} (- {n}))"), st);
                let d = self.bind("String", format!("(str.from_int {m})"), st);
                let digits = (1..16).rev().fold("16".to_string(), |acc, k| {
                    format!("(ite (< {m} {}) {k} {acc})", 10u64.pow(k))
                });
                st.path.push(format!(
                    "(and (= (str.len {d}) {digits}) (str.in_re {d} (re.+ (re.range \"0\" \"9\"))))"
                ));
                Ok(Val::Str(format!("(ite (>= {n} 0) {d} (str.++ \"-\" {d}))")))
            }
            _ => err(
                line,
                "only strings, booleans and integers can be converted to a string",
            ),
        }
    }

    /// A fresh Int constrained to be the unique value satisfying `facts`
    /// (which receive its name).
    fn define_int(&mut self, facts: impl FnOnce(&str) -> String, st: &mut State) -> String {
        self.fresh += 1;
        let name = format!("m{}", self.fresh);
        self.decls.push(format!("(declare-const {name} Int)"));
        st.path.push(facts(&name));
        name
    }

    /// `xs.slice(a, b)` on an array (A28): a fresh array `r` with
    /// `r[k] = xs[from + k]` for `0 <= k < n`, `n = max(to - from, 0)`, where
    /// `from`/`to` are resolved exactly as for strings.
    pub(crate) fn array_slice(
        &mut self,
        elem: Col,
        len: String,
        args: &[Expr],
        st: &mut State,
        line: Line,
    ) -> R<Val> {
        if args.len() > 2 {
            return err(line, "`slice` takes at most two arguments");
        }
        let len = if is_atom(&len) {
            len
        } else {
            self.bind("Int", len, st)
        };
        let a = self.eval_numeric(&args[0], st)?;
        let a = self.int_arg(&a, "`slice` arguments are integers", st, line);
        let from = self.bind("Int", slice_index(&a, &len), st);
        let to = match args.get(1) {
            Some(b) => {
                let b = self.eval_numeric(b, st)?;
                let b = self.int_arg(&b, "`slice` arguments are integers", st, line);
                self.bind("Int", slice_index(&b, &len), st)
            }
            None => len.clone(),
        };
        let n = self.bind(
            "Int",
            format!("(ite (> {to} {from}) (- {to} {from}) 0)"),
            st,
        );
        self.fresh += 1;
        let name = format!("u{}", self.fresh);
        let new = self.declare_col(&elem.ty(), &name, &mut st.path, line)?;
        let mut pairs = Vec::new();
        col_pairs(&new, &elem, &mut pairs);
        let eqs: Vec<String> = pairs
            .iter()
            .map(|(n, o)| format!("(= (select {n} k) (select {o} (+ {from} k)))"))
            .collect();
        st.path.push(format!(
            "(forall ((k Int)) (=> (and (<= 0 k) (< k {n})) (and {})))",
            eqs.join(" ")
        ));
        Ok(Val::Arr { elem: new, len: n })
    }

    /// `s.split(sep)` (A28): a fresh string array `p` of length `n` that is
    /// uniquely determined. For a non-empty separator, `e[k]` is where piece
    /// `k` starts: `e[0] = 0`, piece `k < n - 1` runs to the next occurrence of
    /// `sep` (`str.indexof` from `e[k]`) and `e[k+1]` is just past it, and the
    /// last piece is the rest, after which `sep` no longer occurs. An empty
    /// separator gives one piece per UTF-16 unit (so none for `""`).
    fn split(&mut self, s: String, args: &[Expr], st: &mut State, line: Line) -> R<Val> {
        if args.is_empty() {
            let elem = self.col_filled(&Val::Str(s), line)?;
            return Ok(Val::Arr {
                elem,
                len: "1".into(),
            });
        }
        let sep = match self.eval(&args[0], st)? {
            Val::Str(t) => t,
            _ => {
                return err(
                    line,
                    "`split` needs a string separator (regular expressions and `undefined` are not modelled, DESIGN A28)",
                );
            }
        };
        let s = self.name_str(s, st);
        let sep = self.name_str(sep, st);
        self.fresh += 1;
        let (p, e, n) = (
            format!("u{}", self.fresh),
            format!("sp{}", self.fresh),
            format!("sn{}", self.fresh),
        );
        let elem = self.declare_col(&Ty::String, &p, &mut st.path, line)?;
        self.decls
            .push(format!("(declare-const {e} (Array Int Int))"));
        self.decls.push(format!("(declare-const {n} Int)"));
        let len = format!("(str.len {s})");
        let each = format!(
            "(and (= {n} {len}) (forall ((k Int)) (=> (and (<= 0 k) (< k {n})) (= (select {p} k) (str.at {s} k)))))"
        );
        let ek = format!("(select {e} k)");
        let idx = format!("(str.indexof {s} {sep} {ek})");
        let last = format!("(select {e} (- {n} 1))");
        let pieces = format!(
            "(and (>= {n} 1) (= (select {e} 0) 0) \
             (forall ((k Int)) (=> (and (<= 0 k) (< k (- {n} 1))) \
                (and (>= {idx} 0) \
                     (= (select {p} k) (str.substr {s} {ek} (- {idx} {ek}))) \
                     (= (select {e} (+ k 1)) (+ {idx} (str.len {sep})))))) \
             (= (str.indexof {s} {sep} {last}) (- 1)) \
             (= (select {p} (- {n} 1)) (str.substr {s} {last} (- {len} {last}))))"
        );
        st.path.push(if sep == "\"\"" {
            each
        } else if sep.starts_with('"') {
            pieces
        } else {
            format!("(ite (= {sep} \"\") {each} {pieces})")
        });
        Ok(Val::Arr { elem, len: n })
    }

    pub(crate) fn string_method(
        &mut self,
        s: String,
        name: &str,
        args: &[Expr],
        st: &mut State,
        line: Line,
    ) -> R<Val> {
        if name == "$isAscii" {
            return Ok(Val::Bool(format!("(str.in_re {s} {ASCII_RE})")));
        }
        if name == "split" {
            return self.split(s, args, st, line);
        }
        if name == "slice" && args.is_empty() {
            return err(line, "string `slice` needs at least one argument");
        }
        let len = format!("(str.len {s})");
        match name {
            "charAt" => {
                let i = self.eval_numeric(&args[0], st)?;
                let i = self.checked_index(&i, &len, "string", st, line);
                Ok(Val::Str(format!("(str.at {s} {i})")))
            }
            "at" => {
                let i = self.eval_numeric(&args[0], st)?;
                let i = self.int_arg(&i, "`at` index is an integer", st, line);
                let k = format!("(ite (< {i} 0) (+ {len} {i}) {i})");
                self.oblige(
                    st,
                    format!("(and (<= 0 {k}) (< {k} {len}))"),
                    "string `at` index is within bounds (JS returns undefined otherwise)"
                        .to_string(),
                    line,
                );
                Ok(Val::Str(format!("(str.at {s} {k})")))
            }
            "startsWith" | "endsWith" | "includes" | "indexOf" => {
                let t = self.str_arg(&args[0], name, st)?;
                Ok(match name {
                    "startsWith" => Val::Bool(format!("(str.prefixof {t} {s})")),
                    "endsWith" => Val::Bool(format!("(str.suffixof {t} {s})")),
                    "includes" => Val::Bool(format!("(str.contains {s} {t})")),
                    _ => Val::Int(format!("(str.indexof {s} {t} 0)")),
                })
            }
            "lastIndexOf" => {
                let t = self.str_arg(&args[0], name, st)?;
                let s = self.name_str(s, st);
                let t = self.name_str(t, st);
                let (len, tl) = (format!("(str.len {s})"), format!("(str.len {t})"));
                // The last k <= len - |t| with s[k..k+|t|] = t, else -1. For
                // `t = ""` that is len, as in JS.
                let r = self.define_int(
                    |r| {
                        format!(
                            "(ite (str.contains {s} {t}) (and (<= 0 {r}) (<= {r} (- {len} {tl})) \
                             (= (str.substr {s} {r} {tl}) {t}) \
                             (or (= {r} (- {len} {tl})) \
                             (not (str.contains (str.substr {s} (+ {r} 1) (- {len} (+ {r} 1))) {t})))) \
                             (= {r} (- 1)))"
                        )
                    },
                    st,
                );
                Ok(Val::Int(r))
            }
            "slice" => {
                let s = self.name_str(s, st);
                let len = format!("(str.len {s})");
                let a = self.eval_numeric(&args[0], st)?;
                let a = self.int_arg(&a, "`slice` arguments are integers", st, line);
                let from = slice_index(&a, &len);
                let to = match args.get(1) {
                    Some(b) => {
                        let b = self.eval_numeric(b, st)?;
                        let b = self.int_arg(&b, "`slice` arguments are integers", st, line);
                        slice_index(&b, &len)
                    }
                    None => len.clone(),
                };
                // A negative length gives "" in SMT-LIB, as `from >= to` does in JS.
                Ok(Val::Str(format!("(str.substr {s} {from} (- {to} {from}))")))
            }
            "substring" => {
                let s = self.name_str(s, st);
                let len = format!("(str.len {s})");
                let a = self.eval_numeric(&args[0], st)?;
                let a = self.int_arg(&a, "`substring` arguments are integers", st, line);
                let a = clamp_index(&a, &len);
                let b = match args.get(1) {
                    Some(b) => {
                        let b = self.eval_numeric(b, st)?;
                        let b = self.int_arg(&b, "`substring` arguments are integers", st, line);
                        clamp_index(&b, &len)
                    }
                    None => len.clone(),
                };
                // Swapped when the first is larger.
                let from = imin(&a, &b);
                let to = imax(&a, &b);
                Ok(Val::Str(format!("(str.substr {s} {from} (- {to} {from}))")))
            }
            "repeat" => {
                let n = match &args[0].kind {
                    ExprKind::Num(n)
                        if n.fract() == 0.0 && *n >= 0.0 && *n <= MAX_REPEAT as f64 =>
                    {
                        *n as u64
                    }
                    _ => {
                        return err(
                            args[0].line,
                            format!(
                                "`repeat` needs an integer literal count 0..={MAX_REPEAT}: a symbolic count would make the length nonlinear (DESIGN A27)"
                            ),
                        );
                    }
                };
                let s = self.name_str(s, st);
                Ok(Val::Str(match n {
                    0 => "\"\"".to_string(),
                    1 => s,
                    n => format!("(str.++ {})", vec![s; n as usize].join(" ")),
                }))
            }
            "padStart" | "padEnd" => {
                let target = self.eval_numeric(&args[0], st)?;
                let target = self.int_arg(&target, "padding length is an integer", st, line);
                let pad: Vec<u16> = match args.get(1).map(|a| &a.kind) {
                    None => vec![0x20],
                    Some(ExprKind::Str(p)) if !p.is_empty() => p.clone(),
                    Some(_) => {
                        return err(
                            line,
                            format!(
                                "`.{name}` needs a non-empty string literal as padding (DESIGN A27)"
                            ),
                        );
                    }
                };
                let s = self.name_str(s, st);
                let len = format!("(str.len {s})");
                let m = format!("(ite (> {target} {len}) (- {target} {len}) 0)");
                // The fill is the first `m` units of the endless repetition
                // of the padding: `pad*` followed by a proper prefix of it.
                let prefixes: Vec<String> = (0..pad.len())
                    .map(|k| format!("(str.to_re {})", smt_string(&pad[..k])))
                    .collect();
                let re = format!(
                    "(re.++ (re.* (str.to_re {})) (re.union {}))",
                    smt_string(&pad),
                    prefixes.join(" ")
                );
                self.fresh += 1;
                let f = format!("m{}", self.fresh);
                self.decls.push(format!("(declare-const {f} String)"));
                st.path
                    .push(format!("(and (= (str.len {f}) {m}) (str.in_re {f} {re}))"));
                Ok(Val::Str(if name == "padStart" {
                    format!("(str.++ {f} {s})")
                } else {
                    format!("(str.++ {s} {f})")
                }))
            }
            "trim" | "trimStart" | "trimEnd" => {
                // s = p ++ r ++ q with p, q white space and r empty or
                // starting/ending with a non-white-space unit. `r` is unique
                // (p and q need not be when s is all white space, but then
                // r = ""), and a decomposition exists for every s.
                let (head, tail) = (name != "trimEnd", name != "trimStart");
                let nw = format!("(re.inter re.allchar (re.comp {JS_WHITESPACE_RE}))");
                let any = "(re.* re.allchar)";
                let r_re = match name {
                    "trim" => format!("(re.union (str.to_re \"\") {nw} (re.++ {nw} {any} {nw}))"),
                    "trimStart" => format!("(re.union (str.to_re \"\") (re.++ {nw} {any}))"),
                    _ => format!("(re.union (str.to_re \"\") (re.++ {any} {nw}))"),
                };
                let ws_star = format!("(re.* {JS_WHITESPACE_RE})");
                let fresh_str = |this: &mut Self| {
                    this.fresh += 1;
                    let n = format!("m{}", this.fresh);
                    this.decls.push(format!("(declare-const {n} String)"));
                    n
                };
                let r = fresh_str(self);
                let mut parts = Vec::new();
                let mut facts = vec![format!("(str.in_re {r} {r_re})")];
                if head {
                    let p = fresh_str(self);
                    facts.push(format!("(str.in_re {p} {ws_star})"));
                    parts.push(p);
                }
                parts.push(r.clone());
                if tail {
                    let q = fresh_str(self);
                    facts.push(format!("(str.in_re {q} {ws_star})"));
                    parts.push(q);
                }
                facts.push(format!("(= {s} (str.++ {}))", parts.join(" ")));
                st.path.push(format!("(and {})", facts.join(" ")));
                Ok(Val::Str(r))
            }
            "toUpperCase" | "toLowerCase" => {
                self.oblige(
                    st,
                    format!("(str.in_re {s} {ASCII_RE})"),
                    format!(
                        "string is ASCII (`{name}` is only modelled for ASCII; state `isAscii(s)` in @requires)"
                    ),
                    line,
                );
                let mut t = s;
                for i in 0..26u8 {
                    let (up, low) = ((b'A' + i) as char, (b'a' + i) as char);
                    let (from, to) = if name == "toUpperCase" {
                        (low, up)
                    } else {
                        (up, low)
                    };
                    t = format!("(str.replace_all {t} \"{from}\" \"{to}\")");
                }
                Ok(Val::Str(t))
            }
            "replace" | "replaceAll" => {
                let pat = self.str_arg(&args[0], name, st)?;
                let rep = self.str_arg(&args[1], name, st)?;
                match &args[1].kind {
                    ExprKind::Str(u) if u.contains(&(b'$' as u16)) => {
                        return err(
                            line,
                            format!(
                                "`.{name}` replacement contains `$`, which JS treats as a pattern (`$&`, `$1`...); it is not modelled (DESIGN A27)"
                            ),
                        );
                    }
                    ExprKind::Str(_) => {}
                    _ => self.oblige(
                        st,
                        format!("(not (str.contains {rep} \"$\"))"),
                        format!("`{name}` replacement has no `$` (JS expands `$` patterns)"),
                        line,
                    ),
                }
                if name == "replace" {
                    // SMT-LIB's `str.replace` also prepends for an empty pattern.
                    return Ok(Val::Str(format!("(str.replace {s} {pat} {rep})")));
                }
                // JS inserts the replacement between every unit for an empty
                // pattern; `str.replace_all` leaves the string alone.
                if !matches!(&args[0].kind, ExprKind::Str(u) if !u.is_empty()) {
                    self.oblige(
                        st,
                        format!("(> (str.len {pat}) 0)"),
                        "`replaceAll` pattern is non-empty (an empty pattern is not modelled)"
                            .to_string(),
                        line,
                    );
                }
                Ok(Val::Str(format!("(str.replace_all {s} {pat} {rep})")))
            }
            _ => err(line, format!("method `.{name}` is not supported")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plan_of(src: &str) -> Result<Vec<Obligation>, LowerError> {
        let m = shakeits_syntax::parse_module(src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        let mut plans = plan(&m);
        assert!(!plans.is_empty(), "no function planned: {src}");
        plans.remove(0).obligations
    }

    /// `Some(true)` when z3 proves every obligation, `None` without z3.
    fn proves(src: &str) -> Option<bool> {
        let obs = plan_of(src).unwrap_or_else(|e| panic!("{}: {src}", e.message));
        let mut all = true;
        for o in &obs {
            match check(o, std::path::Path::new("z3"), 30) {
                Verdict::Proved => {}
                Verdict::Refuted(_) => all = false,
                Verdict::Unknown(m) if m.contains("could not run") => return None,
                Verdict::Unknown(m) => panic!("{m}\n{src}"),
            }
        }
        Some(all)
    }

    fn expect(cases: &[(&str, bool)]) {
        for (src, want) in cases {
            if let Some(got) = proves(src) {
                assert_eq!(got, *want, "{src}");
            }
        }
    }

    /// Ground cases whose expected value was computed by running the same
    /// expression in Node (tests/js_strings.tsv: expression, type, literal).
    #[test]
    fn solver_matches_javascript_on_known_results() {
        for line in include_str!("../tests/js_strings.tsv").lines() {
            let [expr, ty, lit] = line.split('\t').collect::<Vec<_>>()[..] else {
                panic!("bad line {line}");
            };
            let src =
                format!("@ensures result === {lit}\nfunction f(): {ty} {{ return {expr}; }}\n");
            if let Some(got) = proves(&src) {
                assert!(got, "{expr} should be {lit}");
            }
            // And the solver must not agree with a wrong answer.
            let wrong = if ty == "string" {
                format!("{}!\"", &lit[..lit.len() - 1])
            } else {
                format!("{lit} + 1")
            };
            let src =
                format!("@ensures result === {wrong}\nfunction f(): {ty} {{ return {expr}; }}\n");
            if let Some(got) = proves(&src) {
                assert!(!got, "{expr} must not be {wrong}");
            }
        }
    }

    #[test]
    fn symbolic_properties_of_slice_substring_at() {
        expect(&[
            // negative slice: the last n units
            (
                "@requires Number.isInteger(n) && 0 < n && n <= s.length\n@ensures result.length === n && s.endsWith(result)\nfunction f(s: string, n: number): string { return s.slice(-n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && 0 < n && n <= s.length\n@ensures result === s.slice(s.length - n)\nfunction f(s: string, n: number): string { return s.slice(-n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && n > 0\n@ensures result.length === n\nfunction f(s: string, n: number): string { return s.slice(-n); }",
                false,
            ),
            (
                "@requires Number.isInteger(a) && Number.isInteger(b)\n@ensures result === s.substring(b, a)\nfunction f(s: string, a: number, b: number): string { return s.substring(a, b); }",
                true,
            ),
            (
                "@requires Number.isInteger(a) && Number.isInteger(b)\n@ensures result.length <= s.length\nfunction f(s: string, a: number, b: number): string { return s.substring(a, b); }",
                true,
            ),
            (
                "@requires s.length > 0\n@ensures result === s[s.length - 1]\nfunction f(s: string): string { return s.at(-1); }",
                true,
            ),
            // out of range `at` is an obligation
            (
                "@requires Number.isInteger(i)\n@verify\nfunction f(s: string, i: number): string { return s.at(i); }",
                false,
            ),
            (
                "@requires Number.isInteger(i) && -s.length <= i && i < s.length\n@ensures result.length === 1\nfunction f(s: string, i: number): string { return s.at(i); }",
                true,
            ),
            // fractional indices are rejected, not truncated
            (
                "@verify\nfunction f(s: string, i: number): string { return s.slice(i); }",
                false,
            ),
        ]);
    }

    #[test]
    fn symbolic_properties_of_search_and_edit() {
        expect(&[
            (
                "@ensures result >= -1 && (result === -1) === !s.includes(t)\nfunction f(s: string, t: string): number { return s.lastIndexOf(t); }",
                true,
            ),
            (
                "@ensures result === -1 || s.slice(result, result + t.length) === t\nfunction f(s: string, t: string): number { return s.lastIndexOf(t); }",
                true,
            ),
            (
                "@ensures result === s.length\nfunction f(s: string): number { return s.lastIndexOf(\"\"); }",
                true,
            ),
            (
                "@ensures result.length === 3 * s.length\nfunction f(s: string): string { return s.repeat(3); }",
                true,
            ),
            (
                "@ensures !s.includes(a) ? result === s : result.length === s.length - a.length + 1\nfunction f(s: string, a: string): string { return s.replace(a, \"x\"); }",
                true,
            ),
            // empty pattern: the obligation, not a wrong model
            (
                "@verify\nfunction f(s: string, a: string): string { return s.replaceAll(a, \"x\"); }",
                false,
            ),
            (
                "@requires a.length > 0\n@verify\nfunction f(s: string, a: string): string { return s.replaceAll(a, \"x\"); }",
                true,
            ),
            // `$` in a replacement is an obligation unless it is a safe literal
            (
                "@verify\nfunction f(s: string, b: string): string { return s.replace(\"a\", b); }",
                false,
            ),
            (
                "@requires !b.includes(\"$\")\n@verify\nfunction f(s: string, b: string): string { return s.replace(\"a\", b); }",
                true,
            ),
        ]);
    }

    #[test]
    fn rejections_are_clear() {
        for (src, needle) in [
            (
                "@verify\nfunction f(s: string): string { return s.replace(\"a\", \"$&\"); }",
                "`$`",
            ),
            (
                "@verify\nfunction f(s: string, n: number): string { return s.repeat(n); }",
                "integer literal",
            ),
            (
                "@verify\nfunction f(s: string, p: string): string { return s.padStart(5, p); }",
                "string literal",
            ),
            (
                "@verify\nfunction f(s: string): string[] { return s.split(\",\", 2); }",
                "limit",
            ),
            (
                "@verify\nfunction f(s: string): string { return s + 1; }",
                "strings only combine",
            ),
            (
                "@verify\nfunction f(x: number): string { return `${x / 2}`; }",
                "integer",
            ),
        ] {
            let m = shakeits_syntax::parse_module(src);
            let r = plan(&m).remove(0).obligations;
            match r {
                Err(e) => assert!(e.message.contains(needle), "{}: {src}", e.message),
                Ok(obs) => {
                    // A obligation-based rejection: must fail to prove.
                    let mut failed = false;
                    for o in &obs {
                        if let Verdict::Refuted(_) = check(o, std::path::Path::new("z3"), 30) {
                            failed = true;
                        }
                    }
                    assert!(failed, "{src}");
                }
            }
        }
    }

    #[test]
    fn trim_properties() {
        expect(&[
            (
                "@ensures result.length <= s.length && s.includes(result)\nfunction f(s: string): string { return s.trim(); }",
                true,
            ),
            (
                "@ensures result === result.trim()\nfunction f(s: string): string { return s.trim(); }",
                true,
            ),
            (
                "@ensures result === s.trim()\nfunction f(s: string): string { return \" \\t\" + s + \"\\n\"; }",
                false,
            ),
            (
                "@ensures result.length === s.length\nfunction f(s: string): string { return s.trim(); }",
                false,
            ),
        ]);
    }

    #[test]
    fn case_conversion_needs_ascii() {
        expect(&[
            (
                "@requires isAscii(s)\n@ensures result.toLowerCase() === result\nfunction f(s: string): string { return s.toLowerCase(); }",
                true,
            ),
            (
                "@requires isAscii(s)\n@ensures result === s.toUpperCase().toLowerCase()\nfunction f(s: string): string { return s.toLowerCase(); }",
                true,
            ),
            (
                "@verify\nfunction f(s: string): string { return s.toUpperCase(); }",
                false,
            ),
            (
                "@ensures result === \"ABC\"\nfunction f(s: string): string { return \"abc\".toUpperCase(); }",
                true,
            ),
        ]);
    }

    #[test]
    fn pad_and_number_to_string() {
        expect(&[
            (
                "@requires Number.isInteger(n) && n >= 0\n@ensures result.length === Math.max(n, s.length) && result.endsWith(s)\nfunction f(s: string, n: number): string { return s.padStart(n, \"ab\"); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && n >= 0\n@ensures result.length === Math.max(n, s.length) && result.startsWith(s)\nfunction f(s: string, n: number): string { return s.padEnd(n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && 0 <= n && n < 10\n@ensures result.length === 1\nfunction f(n: number): string { return String(n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && -10 < n && n < 0\n@ensures result.length === 2 && result.startsWith(\"-\")\nfunction f(n: number): string { return `${n}`; }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && 0 <= n && n < 1000\n@ensures result === `${n}` + `${n}`\nfunction f(n: number): string { return String(n) + String(n); }",
                true,
            ),
            // not provably an integer / in range
            (
                "@verify\nfunction f(n: number): string { return String(n); }",
                false,
            ),
            (
                "@requires Number.isInteger(n)\n@verify\nfunction f(n: number): string { return String(n); }",
                false,
            ),
        ]);
    }

    #[test]
    fn array_slice_has_js_semantics() {
        expect(&[
            // ground cases, all index shapes (Node: [1,2,3,4,5].slice(..))
            (
                "@ensures result.length === 2 && result[0] === 4 && result[1] === 5\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(-2); }",
                true,
            ),
            (
                "@ensures result.length === 2 && result[0] === 2 && result[1] === 3\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(1, 3); }",
                true,
            ),
            (
                "@ensures result.length === 3 && result[0] === 2 && result[2] === 4\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(-4, -1); }",
                true,
            ),
            (
                "@ensures result.length === 0\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(3, 1); }",
                true,
            ),
            (
                "@ensures result.length === 5\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(-99, 99); }",
                true,
            ),
            (
                "@ensures result.length === 0\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(99); }",
                true,
            ),
            (
                "@ensures result.length === 1\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(-2, -1); }",
                true,
            ),
            (
                "@ensures result.length === 2\nfunction f(): number[] { return [1, 2, 3, 4, 5].slice(-2, -1); }",
                false,
            ),
            // symbolic
            (
                "@requires xs.length >= 2\n@ensures result.length === xs.length - 1 && result[0] === xs[1]\nfunction f(xs: number[]): number[] { return xs.slice(1); }",
                true,
            ),
            (
                "@requires xs.length >= 2\n@ensures result.length === xs.length\nfunction f(xs: number[]): number[] { return xs.slice(1); }",
                false,
            ),
            (
                "@requires Number.isInteger(n) && 0 <= n && n <= xs.length\n@ensures result.length === n && forall(0, n, i => result[i] === xs[i])\nfunction f(xs: number[], n: number): number[] { return xs.slice(0, n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && 0 < n && n <= xs.length\n@ensures result.length === n && result[0] === xs[xs.length - n]\nfunction f(xs: string[], n: number): string[] { return xs.slice(-n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n)\n@ensures result.length <= xs.length\nfunction f(xs: boolean[], n: number): boolean[] { return xs.slice(n); }",
                true,
            ),
            (
                "@requires Number.isInteger(n) && Number.isInteger(m)\n@ensures result.length >= 0 && result.length <= xs.length\nfunction f(xs: number[], n: number, m: number): number[] { return xs.slice(n, m); }",
                true,
            ),
            // a slice is a fresh array: it can be mutated, the source is not
            (
                "@requires xs.length >= 2\n@ensures result.length === xs.length - 1 && result[0] === 7\nfunction f(xs: number[]): number[] { const ys = xs.slice(1); ys[0] = 7; return ys; }",
                true,
            ),
            (
                "@verify\nfunction f(xs: number[], n: number): number[] { return xs.slice(n); }",
                false,
            ),
        ]);
    }

    #[test]
    fn split_has_js_semantics() {
        expect(&[
            (
                "@ensures result.length === 3 && result[0] === \"a\" && result[1] === \"b\" && result[2] === \"c\"\nfunction f(): string[] { return \"a,b,c\".split(\",\"); }",
                true,
            ),
            (
                "@ensures result.length === 4 && result[0] === \"\" && result[1] === \"a\" && result[2] === \"\" && result[3] === \"\"\nfunction f(): string[] { return \",a,,\".split(\",\"); }",
                true,
            ),
            (
                "@ensures result.length === 1 && result[0] === \"\"\nfunction f(): string[] { return \"\".split(\",\"); }",
                true,
            ),
            (
                "@ensures result.length === 0\nfunction f(): string[] { return \"\".split(\"\"); }",
                true,
            ),
            (
                "@ensures result.length === 3 && result[1] === \"b\"\nfunction f(): string[] { return \"abc\".split(\"\"); }",
                true,
            ),
            (
                "@ensures result.length === 2 && result[0] === \"a\" && result[1] === \"b\"\nfunction f(): string[] { return \"a--b\".split(\"--\"); }",
                true,
            ),
            (
                "@ensures result.length === 3 && result[1] === \"\"\nfunction f(): string[] { return \"a---b\".split(\"--\"); }",
                false,
            ),
            (
                "@ensures result.length === 1 && result[0] === \"abc\"\nfunction f(): string[] { return \"abc\".split(); }",
                true,
            ),
            // overlapping candidates are consumed left to right: "aaa".split("aa") is ["", "a"]
            (
                "@ensures result.length === 2 && result[0] === \"\" && result[1] === \"a\"\nfunction f(): string[] { return \"aaa\".split(\"aa\"); }",
                true,
            ),
            // symbolic
            (
                "@ensures result.length >= 1\nfunction f(s: string): string[] { return s.split(\",\"); }",
                true,
            ),
            (
                "@ensures result.length >= 1\nfunction f(s: string, t: string): string[] { return s.split(t); }",
                false,
            ),
            (
                "@requires !s.includes(\",\")\n@ensures result.length === 1 && result[0] === s\nfunction f(s: string): string[] { return s.split(\",\"); }",
                true,
            ),
            (
                "@requires s.includes(\",\")\n@ensures result.length >= 2\nfunction f(s: string): string[] { return s.split(\",\"); }",
                true,
            ),
            (
                "@requires t.length > 0\n@ensures result.length >= 1\nfunction f(s: string, t: string): string[] { return s.split(t); }",
                true,
            ),
            (
                "@ensures result.length === s.length\nfunction f(s: string): string[] { return s.split(\"\"); }",
                true,
            ),
            (
                "@requires s.startsWith(\"k=\") && s.indexOf(\",\") < 0\n@ensures result.length === 1\nfunction f(s: string): string[] { return s.split(\",\"); }",
                true,
            ),
        ]);
    }

    #[test]
    fn whitespace_table_is_the_ecmascript_set() {
        // WhiteSpace + LineTerminator, as run through Node in js_strings.tsv.
        for u in [
            0x9u32, 0xa, 0xb, 0xc, 0xd, 0x20, 0xa0, 0x1680, 0x2000, 0x2005, 0x200a, 0x2028, 0x2029,
            0x202f, 0x205f, 0x3000, 0xfeff,
        ] {
            let c = char::from_u32(u).unwrap();
            assert!(c.to_string().trim().is_empty() || u == 0xfeff, "{u:x}");
            let src = format!(
                "@ensures result === \"x\"\nfunction f(): string {{ return \"\\u{{{u:x}}}x\\u{{{u:x}}}\".trim(); }}"
            );
            if let Some(got) = proves(&src) {
                assert!(got, "U+{u:04X} is white space");
            }
        }
        for u in [0x85u32, 0x180e, 0x200b, 0x2060, 0x61] {
            let src = format!(
                "@ensures result.length === 3\nfunction f(): string {{ return \"\\u{{{u:x}}}x\\u{{{u:x}}}\".trim(); }}"
            );
            if let Some(got) = proves(&src) {
                assert!(got, "U+{u:04X} is not white space");
            }
        }
    }
}
