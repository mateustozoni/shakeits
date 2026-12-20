//! Only apply built-in semantics when the name is unbound in the file.
//! Collect before lowering: a later declaration still shadows an earlier
//! use. Keep lexical ranges so a sibling block or function is unaffected.

use std::cell::Cell;
use std::collections::HashMap;

use oxc_ast::{AstKind, ast::*};
use oxc_ast_visit::Visit;
use oxc_span::{GetSpan, Span};
use oxc_syntax::scope::{ScopeFlags, ScopeId};

use crate::ir::{Line, LowerError};

pub(crate) fn builtin_value(name: &str) -> bool {
    matches!(
        name,
        "Array"
            | "Math"
            | "Number"
            | "String"
            | "console"
            | "undefined"
            | "NaN"
            | "Infinity"
            | "forall"
            | "exists"
            | "isAscii"
            | "implies"
    )
}

#[derive(Default)]
struct Scopes(HashMap<String, Vec<(Span, Span)>>);

impl Scopes {
    fn bind(&mut self, id: &BindingIdentifier<'_>, scope: Span) {
        self.0
            .entry(id.name.to_string())
            .or_default()
            .push((scope, id.span));
    }

    fn shadows(&self, name: &str, at: u32) -> bool {
        self.nearest(name, at).is_some()
    }

    fn nearest(&self, name: &str, at: u32) -> Option<Span> {
        self.0
            .get(name)?
            .iter()
            .filter(|(scope, _)| (scope.start..scope.end).contains(&at))
            .min_by_key(|(scope, _)| scope.end - scope.start)
            .map(|(_, id)| *id)
    }
}

#[derive(Default)]
pub(crate) struct Bindings {
    track_values: bool,
    values: Scopes,
    types: Scopes,
    parameters: Scopes,
}

impl Bindings {
    pub fn collect(program: &Program<'_>, track_values: bool) -> Self {
        let mut collector = Collector::default();
        collector.names.track_values = track_values;
        collector.visit_program(program);
        collector.names
    }

    pub fn declaration(&self, id: &IdentifierReference<'_>) -> Option<Span> {
        self.values.nearest(id.name.as_str(), id.span.start)
    }

    pub fn check_value(&self, name: &str, at: u32, line: Line) -> Result<(), LowerError> {
        check(&self.values, "value", name, at, line)
    }

    pub fn check_type(&self, name: &str, at: u32, line: Line) -> Result<(), LowerError> {
        check(&self.types, "type", name, at, line)
    }

    /// A generic parameter must not resolve to a file-level alias of the
    /// same name, e.g. `type T = number[]; function f<T>(xs: T)`.
    pub fn check_alias(&self, name: &str, at: u32, line: Line) -> Result<(), LowerError> {
        if self.parameters.shadows(name, at) {
            return Err(LowerError {
                line,
                message: format!("a type parameter shadows the file-level type `{name}`"),
            });
        }
        Ok(())
    }

    fn value(&mut self, id: &BindingIdentifier<'_>, scope: Span) {
        if self.track_values || builtin_value(id.name.as_str()) {
            self.values.bind(id, scope);
        }
    }

    fn ty(&mut self, id: &BindingIdentifier<'_>, scope: Span) {
        if matches!(id.name.as_str(), "Array" | "ReadonlyArray" | "Readonly") {
            self.types.bind(id, scope);
        }
    }

    fn both(&mut self, id: &BindingIdentifier<'_>, scope: Span) {
        self.value(id, scope);
        self.ty(id, scope);
    }

    fn pattern(&mut self, pattern: &BindingPattern<'_>, scope: Span) {
        for id in pattern.get_binding_identifiers() {
            self.value(id, scope);
        }
    }
}

fn check(scopes: &Scopes, kind: &str, name: &str, at: u32, line: Line) -> Result<(), LowerError> {
    if scopes.shadows(name, at) {
        return Err(LowerError {
            line,
            message: format!(
                "a local declaration or import shadows the built-in {kind} `{name}`; rename the binding before verification"
            ),
        });
    }
    Ok(())
}

#[derive(Default)]
struct Collector<'a> {
    names: Bindings,
    nodes: Vec<AstKind<'a>>,
    scopes: Vec<(Span, ScopeFlags)>,
}

impl<'a> Visit<'a> for Collector<'a> {
    fn enter_scope(&mut self, flags: ScopeFlags, _: &Cell<Option<ScopeId>>) {
        let node = self.nodes.last().expect("oxc opens a scope inside a node");
        let mut span = node.span();
        // The switch discriminant is evaluated in the enclosing scope.
        if let AstKind::SwitchStatement(s) = node {
            span.start = s.discriminant.span().end;
        }
        self.scopes.push((span, flags));
    }

    fn leave_scope(&mut self) {
        self.scopes.pop();
    }

    fn leave_node(&mut self, _: AstKind<'a>) {
        self.nodes.pop();
    }

    fn enter_node(&mut self, node: AstKind<'a>) {
        self.nodes.push(node);
        let Some(&(scope, _)) = self.scopes.last() else {
            return;
        };
        match node {
            AstKind::VariableDeclaration(v) => {
                let target = if v.kind == VariableDeclarationKind::Var {
                    self.scopes
                        .iter()
                        .rev()
                        .find(|(_, flags)| flags.is_var())
                        .map_or(scope, |s| s.0)
                } else {
                    scope
                };
                for d in &v.declarations {
                    self.names.pattern(&d.id, target);
                }
            }
            AstKind::FormalParameters(p) => {
                for pattern in p.iter_bindings() {
                    self.names.pattern(pattern, scope);
                }
            }
            AstKind::Function(f) if f.is_declaration() => {
                if let Some(id) = &f.id {
                    self.names.value(id, scope);
                }
            }
            AstKind::Class(c) if c.is_declaration() => {
                if let Some(id) = &c.id {
                    self.names.both(id, scope);
                }
            }
            AstKind::TSTypeAliasDeclaration(d) => self.names.ty(&d.id, scope),
            AstKind::TSInterfaceDeclaration(d) => self.names.ty(&d.id, scope),
            AstKind::TSTypeParameter(d) => {
                self.names.ty(&d.name, scope);
                self.names.parameters.bind(&d.name, scope);
            }
            AstKind::TSNamespaceDeclaration(d) => self.names.both(&d.id, scope),
            AstKind::TSEnumDeclaration(d) => self.names.both(&d.id, scope),
            AstKind::TSImportEqualsDeclaration(d) => {
                self.names.ty(&d.id, scope);
                if !d.import_kind.is_type() {
                    self.names.value(&d.id, scope);
                }
            }
            AstKind::ImportDeclaration(d) => {
                for s in d.specifiers.iter().flatten() {
                    self.names.ty(s.local(), scope);
                    if !d.import_kind.is_type()
                        && !matches!(s, ImportDeclarationSpecifier::ImportSpecifier(i) if i.import_kind.is_type())
                    {
                        self.names.value(s.local(), scope);
                    }
                }
            }
            _ => {}
        }
    }
}
