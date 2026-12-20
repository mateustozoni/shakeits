//! The compiler resolves each use. Match both ends of that edge against
//! the original syntax before importing a value into the verification IR.

use std::collections::HashMap;

use oxc_ast::ast::{
    BindingPattern, Declaration, Expression, IdentifierReference, Program, Statement,
    VariableDeclarationKind,
};
use oxc_span::{GetSpan, Span};
use serde::Deserialize;

use crate::ir::{ExprKind, Line, LowerError};
use crate::names::Bindings;

const MAX_SAFE: u64 = 9_007_199_254_740_991;

#[derive(Debug, Deserialize)]
struct Identifier {
    name: String,
    start: u32,
    end: u32,
}

impl Identifier {
    fn matches(&self, name: &str, span: Span) -> bool {
        self.name == name && self.start == span.start && self.end == span.end
    }

    fn valid(&self, len: usize) -> bool {
        !self.name.is_empty() && self.start < self.end && self.end as usize <= len
    }
}

#[derive(Debug, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum Literal {
    Number(u64),
    Boolean(bool),
    String(Vec<u16>),
}

#[derive(Debug, Deserialize)]
pub(crate) struct Reference {
    #[serde(flatten)]
    site: Identifier,
    declaration: Option<Identifier>,
    constant: Option<Literal>,
}

/// Checked value references indexed by their original UTF-8 byte offset.
#[derive(Debug)]
pub struct References(HashMap<u32, Reference>);

/// Independent evidence of an actual initializer, indexed by binding site.
/// Record the end of the entire statement so a function cannot depend on
/// another declarator from its own statement.
#[derive(Default)]
pub(crate) struct Literals(HashMap<u32, (u32, Literal)>);

impl Literals {
    pub fn collect(program: &Program<'_>) -> Self {
        let mut map = HashMap::new();
        for stmt in &program.body {
            let decl = match stmt {
                Statement::ExportDeclaration(e) => Some(&e.declaration),
                other => other.as_declaration(),
            };
            let Some(Declaration::VariableDeclaration(v)) = decl else {
                continue;
            };
            if v.declare || v.kind != VariableDeclarationKind::Const {
                continue;
            }
            for d in &v.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else {
                    continue;
                };
                let literal = match &d.init {
                    Some(Expression::BooleanLiteral(b)) => Literal::Boolean(b.value),
                    Some(Expression::StringLiteral(s)) => {
                        Literal::String(s.value.encode_utf16().collect())
                    }
                    Some(Expression::NumericLiteral(n))
                        if n.value.fract() == 0.0 && (0.0..=MAX_SAFE as f64).contains(&n.value) =>
                    {
                        Literal::Number(n.value as u64)
                    }
                    _ => continue,
                };
                map.insert(id.span.start, (stmt.span().end, literal));
            }
        }
        Self(map)
    }
}

impl References {
    pub(crate) fn checked(
        facts: Vec<Reference>,
        len: usize,
        module: Option<bool>,
    ) -> Result<Self, String> {
        let mut map = HashMap::new();
        for fact in facts {
            if !fact.site.valid(len)
                || fact
                    .declaration
                    .as_ref()
                    .is_some_and(|d| !d.valid(len) || d.name != fact.site.name)
            {
                return Err("invalid identifier in compiler reference".into());
            }
            if fact.constant.is_some()
                && (module == Some(false)
                    || fact
                        .declaration
                        .as_ref()
                        .is_none_or(|d| d.end > fact.site.start)
                    || matches!(&fact.constant, Some(Literal::Number(n)) if *n > MAX_SAFE))
            {
                return Err("invalid module constant in compiler reference".into());
            }
            if map.insert(fact.site.start, fact).is_some() {
                return Err("duplicate reference position in compiler response".into());
            }
        }
        Ok(Self(map))
    }

    pub(crate) fn resolve(
        &self,
        id: &IdentifierReference<'_>,
        body: Span,
        names: &Bindings,
        literals: &Literals,
        line: Line,
    ) -> Result<ExprKind, LowerError> {
        let name = id.name.as_str();
        let mismatch = || LowerError {
            line,
            message: format!("checked reference does not match `{name}`"),
        };
        let fact = self.0.get(&id.span.start).ok_or_else(mismatch)?;
        if !fact.site.matches(name, id.span) {
            return Err(mismatch());
        }
        let external = || LowerError {
            line,
            message: format!(
                "cannot verify a read of `{name}` outside this function without a checked module literal"
            ),
        };
        let decl = fact.declaration.as_ref().ok_or_else(external)?;
        let binding = names.declaration(id).ok_or_else(mismatch)?;
        if !decl.matches(name, binding) {
            return Err(mismatch());
        }
        if let Some(value) = &fact.constant {
            let (end, literal) = literals.0.get(&binding.start).ok_or_else(mismatch)?;
            if *end > body.start || literal != value {
                return Err(mismatch());
            }
            return Ok(match literal {
                Literal::Number(n) => ExprKind::Num(*n as f64),
                Literal::Boolean(b) => ExprKind::Bool(*b),
                Literal::String(units) => ExprKind::Str(units.clone()),
            });
        }
        if binding.start < body.start || binding.end > body.end {
            return Err(external());
        }
        Ok(ExprKind::Var(name.to_owned()))
    }
}
