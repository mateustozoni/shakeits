//! Types supplied by a compiler outside the oxc dependency graph. Match by
//! byte spans AND spelling, including each parameter, before using any type.
//! The signature never supplies statements or contracts.

use crate::ir::Ty;
use std::collections::HashMap;
use std::ops::Range;

#[derive(Debug)]
pub struct Parameter {
    pub name: String,
    pub span: Range<u32>,
    pub ty: Option<Ty>,
}

#[derive(Debug)]
pub struct Signature {
    pub name: String,
    pub span: Range<u32>,
    pub parameters: Vec<Parameter>,
    pub result: Option<Ty>,
}

/// Indexed by the start byte of the function's identifier.
pub type Signatures = HashMap<u32, Signature>;
