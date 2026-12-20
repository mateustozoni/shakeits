//! Types supplied by a compiler outside the oxc dependency graph. Match by
//! byte spans AND spelling, including each parameter, before using any type.
//! Runtime syntax is compared with the proof parser's input before proof.

use crate::ir::Ty;
use std::collections::HashMap;
use std::ops::Range;

mod references;
pub use references::References;
pub(crate) use references::{Literals, Reference};

#[derive(Debug)]
pub struct Parameter {
    pub name: String,
    pub span: Range<u32>,
    pub ty: Option<Ty>,
}

#[derive(Debug)]
pub struct Local {
    pub binding: Parameter,
    pub annotated: bool,
}

#[derive(Debug)]
pub struct Signature {
    pub name: String,
    pub span: Range<u32>,
    pub parameters: Vec<Parameter>,
    pub result: Option<Ty>,
    /// Required by compiler protocol 2. Tests and direct users of the
    /// syntax library may supply a signature without a compiler program.
    pub body: Option<shakeits_body::Body>,
}

#[derive(Debug)]
pub struct Method {
    pub is_static: bool,
    pub signature: Signature,
}

#[derive(Debug)]
pub struct Class {
    pub name: String,
    pub span: Range<u32>,
    pub fields: HashMap<u32, Parameter>,
    pub methods: HashMap<u32, Method>,
}

/// Each map is indexed by the start byte of its identifier. Methods
/// belong to exactly one class, even when the spelling is shared.
#[derive(Debug, Default)]
pub struct Signatures {
    pub functions: HashMap<u32, Signature>,
    pub classes: HashMap<u32, Class>,
    pub locals: HashMap<u32, Local>,
    /// Absent only when building signatures without a compiler program.
    pub references: Option<References>,
}
