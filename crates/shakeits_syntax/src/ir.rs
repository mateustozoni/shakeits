//! The ShakeITS intermediate representation.
//!
//! This is a deliberately small, owned (lifetime-free) IR for the subset of
//! TypeScript that ShakeITS can verify today. The verifier receives the
//! same IR from ordinary and compiler-checked source files.

/// 1-based source line, used for diagnostics.
pub type Line = u32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    /// TS `number`. A mathematical real by default, an IEEE 754 double with
    /// `--float` (docs/DESIGN.md A2, A20).
    Number,
    Boolean,
    /// `T[]` / `readonly T[]` / `Array<T>` / `ReadonlyArray<T>`. The element is
    /// `number`, `boolean`, `string` or an object of those (no arrays of
    /// arrays, no arrays inside array elements).
    Array(Box<Ty>),
    /// TS `string`: an SMT string whose characters are UTF-16 code units
    /// (docs/DESIGN.md A16).
    String,
    /// An immutable object: its fields in declaration order. Fields are
    /// `number`, `boolean`, `string`, arrays or nested objects.
    Object(Vec<(String, Ty)>),
    Void,
    /// `T | undefined`, including an optional field or parameter (DESIGN A26).
    Optional(Box<Ty>),
    /// `T | null`. Unlike `undefined`, `null` never denotes an omitted argument.
    Nullable(Box<Ty>),
    /// A union of string literals (`"a" | "b"`) or of integer literals
    /// (`0 | 1 | 2`); a single literal is a one-element union.
    Lits(Vec<Lit>),
    /// A discriminated union of object types: `tag` is the field every
    /// variant fixes to one literal (docs/DESIGN.md A26).
    Union {
        tag: String,
        variants: Vec<Variant>,
    },
}

/// A literal type: a string or an integer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lit {
    /// The same UTF-16 code units as `ExprKind::Str`, including lone surrogates.
    Str(Vec<u16>),
    Int(i64),
}

/// One member of a discriminated union.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    /// The literal this variant's tag field has.
    pub lit: Lit,
    /// The other fields, in declaration order (not the tag).
    pub fields: Vec<(String, Ty)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    /// Loose equality with `null` or `undefined`.
    IsNullish,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    /// JavaScript `%`: the sign of the result follows the dividend.
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// `implies(a, b)`
    Implies,
}

/// `Math.abs`, `Math.min`, ... (docs/DESIGN.md A23).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MathFn {
    Abs,
    /// Two or more arguments.
    Min,
    /// Two or more arguments.
    Max,
    Floor,
    Ceil,
    Trunc,
}

impl MathFn {
    pub fn name(self) -> &'static str {
        match self {
            MathFn::Abs => "abs",
            MathFn::Min => "min",
            MathFn::Max => "max",
            MathFn::Floor => "floor",
            MathFn::Ceil => "ceil",
            MathFn::Trunc => "trunc",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub line: Line,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Num(f64),
    Bool(bool),
    /// A string literal as UTF-16 code units (escapes resolved), which is
    /// how JavaScript sees it.
    Str(Vec<u16>),
    Var(String),
    /// `result` inside an `@ensures` clause.
    Result,
    /// `xs.length`
    Length(Box<Expr>),
    /// `p.x` on an object
    Field(Box<Expr>, String),
    /// One chain, e.g. `p?.x.y`. Each link records its name and whether it
    /// short-circuits the rest of this chain on a nullish receiver.
    OptField(Box<Expr>, Vec<(String, bool)>),
    /// `a ?? b`
    Coalesce(Box<Expr>, Box<Expr>),
    Undef,
    Null,
    /// `typeof e === "number"` (the string is the type name compared with).
    TypeIs(Box<Expr>, String),
    /// `const x: T = e`, for the types whose shape the annotation decides
    /// (optional, literal unions, discriminated unions).
    Ascribe(Box<Expr>, Ty),
    /// `{ x: e, y: f }`
    Object(Vec<(String, Expr)>),
    /// `s.startsWith(t)`, `s.slice(a, b)`, ... : a method call on a string.
    Method(Box<Expr>, String, Vec<Expr>),
    /// `[a, b]`; the type is only given for an empty literal written with
    /// an annotation (`const xs: number[] = []`).
    ArrayLit(Vec<Expr>, Option<Ty>),
    /// `new Array(n).fill(v)` / `Array(n).fill(v)`
    ArrayFill(Box<Expr>, Box<Expr>),
    /// `xs[i]`
    Index(Box<Expr>, Box<Expr>),
    /// `Number.isInteger(e)`
    IsInteger(Box<Expr>),
    /// `Number.isNaN(e)`
    IsNaN(Box<Expr>),
    /// `Number.isFinite(e)`
    IsFinite(Box<Expr>),
    /// `Math.abs(e)`, `Math.min(a, b, ...)`, ...
    Math(MathFn, Vec<Expr>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `c ? a : b`
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    /// Call to another function in the same module, checked modularly
    /// through the callee's contract.
    Call(String, Vec<Expr>),
    /// `forall(lo, hi, k => body)` / `exists(lo, hi, k => body)`: `k` ranges
    /// over the integers with `lo <= k < hi`.
    Quant {
        forall: bool,
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

// Compare IR structurally, including signed zero and NaN payloads. Runtime
// equality in the verified program is a separate operation.
impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        self.line == other.line
            && match (&self.kind, &other.kind) {
                (ExprKind::Num(a), ExprKind::Num(b)) => a.to_bits() == b.to_bits(),
                _ => self.kind == other.kind,
            }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    /// Constructor-only `this.name = value`, evaluated in source order.
    InitField {
        name: String,
        value: Expr,
        line: Line,
    },
    /// End of a constructor. Return the fields captured by `InitField`.
    ReturnThis {
        line: Line,
    },
    /// `const x = e` / `let x = e`
    Let {
        name: String,
        init: Expr,
        line: Line,
    },
    /// Leave a lexical block. Outer assignments survive, block-local
    /// bindings (including values from pop) and their ownership do not.
    EndScope(Vec<String>),
    /// `xs[i] = v` on a locally created array (in-bounds only).
    Store {
        name: String,
        index: Expr,
        value: Expr,
        line: Line,
    },
    /// `xs.push(v)` as a statement.
    Push {
        name: String,
        value: Expr,
        line: Line,
    },
    /// `xs.pop();` or `const x = xs.pop();` (`bind` names the popped value).
    Pop {
        name: String,
        bind: Option<String>,
        line: Line,
    },
    /// `x = e`
    Assign {
        name: String,
        value: Expr,
        line: Line,
    },
    If {
        cond: Expr,
        then: Vec<Stmt>,
        els: Vec<Stmt>,
        line: Line,
    },
    Return {
        value: Option<Expr>,
        line: Line,
    },
    /// `console.assert(e)`: a proof obligation, not a runtime check.
    Assert {
        cond: Expr,
        line: Line,
    },
    /// `while (cond) body` (a `for` loop is lowered to this too), with the
    /// `@invariant` clauses written above it.
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        /// `@decreases`: a measure that is `>= 0` while the loop runs and
        /// strictly decreases every iteration (termination).
        decreases: Option<Expr>,
        body: Vec<Stmt>,
        /// A `for` loop's update clause: runs after `body` and after every
        /// `continue`.
        step: Vec<Stmt>,
        line: Line,
    },
    /// `break`: leave the innermost loop.
    Break {
        line: Line,
    },
    /// `continue`: go to the next iteration of the innermost loop.
    Continue {
        line: Line,
    },
    /// Internal to the verifier: end of one loop iteration, where the
    /// invariants must hold again. Never produced by the front end.
    InvariantCheck {
        invariants: Vec<Expr>,
        line: Line,
    },
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    /// `@decreases` on the function: a measure over the parameters that is
    /// `>= 0` and strictly smaller at every recursive call (docs/DESIGN.md A25).
    pub decreases: Option<Expr>,
    /// `Err` when the body uses TypeScript ShakeITS cannot verify yet. The
    /// contract is still usable by callers, but the function itself is
    /// reported as skipped.
    pub body: Result<Vec<Stmt>, LowerError>,
    pub line: Line,
    /// True when the function opted in with `@requires`, `@ensures`,
    /// `@decreases` or `@verify`. Other functions are only lowered so that callers can use
    /// their (empty) contracts.
    pub verify: bool,
}

#[derive(Clone, Debug)]
pub struct LowerError {
    pub message: String,
    pub line: Line,
}

impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    /// Every top-level function declaration that could be lowered.
    pub functions: Vec<Function>,
    /// Problems that stop a whole function (or the file) from being lowered.
    pub errors: Vec<LowerError>,
    /// Every top-level function, verifiable or not, for `@context` tracking.
    pub docs: Vec<FunctionDoc>,
}

/// What `@context` tracking needs to know about a function. Kept apart from
/// [`Function`] so that functions outside the verifiable subset still get it.
#[derive(Clone, Debug)]
pub struct FunctionDoc {
    pub name: String,
    pub line: Line,
    /// First annotation or declaration line, before which to insert context.
    pub context_insert_line: Line,
    /// The `@context` block, if any.
    pub context: Option<crate::contracts::ContextText>,
    /// Fingerprint of the function's code and contracts (8 hex digits). A
    /// `@context` stamp that differs from it means the context is stale.
    pub fingerprint: String,
    /// The function's source text (contract lines blanked out).
    pub source: String,
    /// Contract clauses as written, for prompts.
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
}

impl FunctionDoc {
    pub fn context_status(&self) -> ContextStatus {
        match &self.context {
            None => ContextStatus::Missing,
            Some(c) => match &c.stamp {
                None => ContextStatus::Unstamped,
                Some(s) if *s == self.fingerprint => ContextStatus::Fresh,
                Some(s) => ContextStatus::Stale { stamp: s.clone() },
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContextStatus {
    Missing,
    /// Has a context but it was never stamped against the code.
    Unstamped,
    Fresh,
    /// The code or contracts changed since the context was stamped.
    Stale {
        stamp: String,
    },
}
