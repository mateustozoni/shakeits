//! Runtime syntax shared by the pinned TypeScript compiler and the proof
//! parser. Each parser walks its own tree. A flat prefix sequence keeps
//! nesting out of the JSON protocol. Skip type-only nodes and comments.
//! Every step starts at the first token, in UTF-8 bytes, without trivia.
//! Counts and flags give the arity. Visit children in source order.

use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Body {
    /// First step is Block or the expression of a concise arrow.
    Parsed(Vec<Step>),
    /// Outside the verifier's syntax, or reached the traversal limit.
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Step {
    pub at: u32,
    pub op: Op,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Op {
    Block(usize),
    Empty,
    /// Expression statement, followed by its expression.
    Eval,
    /// True if a return value follows.
    Return(bool),
    /// Test, then branch, optional else branch.
    If(bool),
    While,
    /// Init (Vars or expression), condition, update, body.
    For {
        init: bool,
        test: bool,
        update: bool,
    },
    Break,
    Continue,
    /// Discriminant then one Case per clause.
    Switch(usize),
    /// Optional test then the statements.
    Case {
        test: bool,
        count: usize,
    },
    /// First token of the declaration list (let or const).
    Vars {
        constant: bool,
        count: usize,
    },
    /// Name and exclusive token end, followed by the optional initializer.
    Binding {
        name: String,
        end: u32,
        init: bool,
    },

    /// A decoded identifier and the exclusive end of its token.
    Name(String, u32),
    This,
    Null,
    Bool(bool),
    /// IEEE 754 bits of the source literal, independent of JSON numbers.
    Number(u64),
    String(Vec<u16>),
    /// Cooked chunks interleaved with chunks.len() - 1 child expressions.
    Template(Vec<Vec<u16>>),
    Array(usize),
    Object(usize),
    /// A decoded property name followed by its value, even for {x}.
    Property(String),
    /// Receiver only. Preserve optionality at each step of a chain.
    Member(String, bool),
    /// Receiver and index.
    Index,
    /// Callee then each argument. Type parameters are erased.
    Call(usize),
    New(usize),
    /// Parentheses matter for optional chaining.
    Paren,
    NonNull,
    /// Token spellings, e.g. "typeof", "!", "++" or "-".
    Prefix(String),
    Postfix(String),
    /// Includes logical operators, assignment and compound assignment.
    Binary(String),
    Conditional,
    /// A single expression-bodied, single-argument quantifier callback.
    /// Followed by the parameter Name and the body expression.
    Arrow,
}
