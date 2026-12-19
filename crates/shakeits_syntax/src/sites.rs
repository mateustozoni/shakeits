//! Find contracts before lowering. The checker can use the lexical scope of a
//! method, arrow or loop even when the verifier cannot model its body.

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionExpression, BindingPattern, ClassElement, Declaration, Expression, ForStatement,
    Function, MethodDefinitionKind, Statement, WhileStatement,
};
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::scope::ScopeFlags;

use crate::{Lang, LineIndex, contracts};

/// A function with contracts, as source text.
#[derive(Clone, Debug)]
pub struct ContractSite {
    pub name: String,
    /// `<T extends X>` as written, or empty.
    pub type_params: String,
    /// The parameter list as written, without the parentheses.
    pub params: String,
    /// The return type annotation as written, if any.
    pub ret: Option<String>,
    /// `(clause text, 1-based line of the clause)`.
    pub requires: contracts::Clauses,
    pub ensures: contracts::Clauses,
    pub(crate) inferred_return: String,
    pub(crate) position: Position,
}

/// Put checks at function entry, or before the original expression of a
/// concise arrow or loop test. Declarations without a body need a copy.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Position {
    Block(u32),
    Class(u32),
    Expression(Span),
    Ambient,
}

#[derive(Clone, Debug)]
pub(crate) struct InvariantSite {
    pub name: String,
    pub position: Position,
    pub invariants: contracts::Clauses,
}

/// Result of [`contract_sites`].
#[derive(Clone, Debug, Default)]
pub struct Sites {
    /// The original file with native contract lines blanked out.
    pub ts_source: String,
    pub sites: Vec<ContractSite>,
    pub(crate) invariants: Vec<InvariantSite>,
}

enum Callable<'a> {
    Function(&'a Function<'a>),
    Arrow(&'a ArrowFunctionExpression<'a>),
}

fn initializer<'a>(expr: Option<&'a Expression<'a>>) -> Option<Callable<'a>> {
    match expr?.without_parentheses() {
        Expression::ArrowFunctionExpression(f) => Some(Callable::Arrow(f)),
        Expression::FunctionExpression(f) => Some(Callable::Function(f)),
        _ => None,
    }
}

struct Collector<'s> {
    source: &'s str,
    lines: LineIndex,
    comments: &'s [oxc_ast::Comment],
    native: std::collections::HashMap<u32, contracts::ContractText>,
    sites: Vec<ContractSite>,
    invariants: Vec<InvariantSite>,
    name: String,
}

impl Collector<'_> {
    fn contract(&mut self, start: u32) -> contracts::ContractText {
        let mut c = contracts::doc_comment_before(self.source, self.comments, start)
            .map(|(text, at)| contracts::parse_tags(text, self.lines.line(at)))
            .unwrap_or_default();
        if let Some(n) = self.native.remove(&start) {
            c.merge(n);
        }
        c
    }

    fn record(&mut self, start: u32, name: &str, f: Callable<'_>, class: Option<&str>) {
        self.name = class.map_or_else(|| name.to_owned(), |c| format!("{c}.{name}"));
        let (params, types, ret, position) = match f {
            Callable::Function(f) => {
                let pos = f.body.as_ref().map_or(Position::Ambient, |body| {
                    self.visit_function_body(body);
                    Position::Block(body.span.start + 1)
                });
                (&f.params, &f.type_parameters, &f.return_type, pos)
            }
            Callable::Arrow(f) => {
                self.visit_arrow_function_body(&f.body);
                let pos = if let Some(expr) = f.body.as_expression() {
                    Position::Expression(expr.span())
                } else {
                    Position::Block(f.body.span().start + 1)
                };
                (&f.params, &f.type_parameters, &f.return_type, pos)
            }
        };
        let c = self.contract(start);
        if c.requires.is_empty() && c.ensures.is_empty() {
            return;
        }
        let slice = |span: Span| &self.source[span.start as usize..span.end as usize];
        let params = slice(params.span).trim();
        let params = params
            .strip_prefix('(')
            .and_then(|p| p.strip_suffix(')'))
            .unwrap_or(params);
        let receiver = if class.is_some() { "this." } else { "" };
        // Use an instantiation expression rather than erasing T to unknown.
        let args = types
            .as_ref()
            .map(|t| {
                let names = t
                    .params
                    .iter()
                    .map(|p| p.name.name.as_str())
                    .collect::<Vec<_>>();
                format!("<{}>", names.join(", "))
            })
            .unwrap_or_default();
        self.sites.push(ContractSite {
            name: self.name.clone(),
            type_params: types
                .as_ref()
                .map(|t| slice(t.span).to_owned())
                .unwrap_or_default(),
            params: params.to_owned(),
            ret: ret
                .as_ref()
                .map(|r| slice(r.type_annotation.span()).to_owned()),
            requires: c.requires,
            ensures: c.ensures,
            inferred_return: if class.is_some() && name == "constructor" {
                "this".into()
            } else {
                format!("ReturnType<typeof {receiver}{name}{args}>")
            },
            position,
        });
    }

    fn record_loop(&mut self, start: u32, test: Span) {
        let (mut invariants, _) =
            contracts::loop_clauses_before(self.source, self.comments, start, |at| {
                self.lines.line(at)
            });
        if let Some(c) = self.native.remove(&start) {
            invariants.extend(c.invariants);
        }
        if !invariants.is_empty() {
            self.invariants.push(InvariantSite {
                name: self.name.clone(),
                position: Position::Expression(test),
                invariants,
            });
        }
    }
}

// Visit each callable's control flow without attributing nested closures to it.
impl<'a> Visit<'a> for Collector<'_> {
    fn visit_function(&mut self, _: &Function<'a>, _: ScopeFlags) {}
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {}

    fn visit_for_statement(&mut self, stmt: &ForStatement<'a>) {
        if let Some(test) = &stmt.test {
            self.record_loop(stmt.span.start, test.span());
        }
        walk::walk_for_statement(self, stmt);
    }

    fn visit_while_statement(&mut self, stmt: &WhileStatement<'a>) {
        self.record_loop(stmt.span.start, stmt.test.span());
        walk::walk_while_statement(self, stmt);
    }
}

/// Top-level named functions, single variable bindings and named class members.
pub fn contract_sites(source: &str, lang: Lang) -> Sites {
    let stripped = match lang {
        Lang::ShakeTs => contracts::strip_native(source),
        _ => contracts::Stripped {
            source: source.to_owned(),
            ..Default::default()
        },
    };
    let src = stripped.source.as_str();
    let allocator = Allocator::default();
    let source_type = match lang {
        Lang::JavaScript => SourceType::mjs(),
        _ => SourceType::ts(),
    };
    let ret = Parser::new(&allocator, src, source_type).parse();
    let mut collector = Collector {
        source: src,
        lines: LineIndex::new(src),
        comments: &ret.program.comments,
        native: stripped.contracts,
        sites: Vec::new(),
        invariants: Vec::new(),
        name: String::new(),
    };
    // Recovered syntax can have missing bodies and zero-length spans. The
    // normal front end reports these parse errors at their original locations.
    if !ret.fatal_error && ret.diagnostics.is_empty() {
        for stmt in &ret.program.body {
            let start = stmt.span().start;
            let decl = match stmt {
                Statement::ExportDeclaration(e) => Some(&e.declaration),
                Statement::ExportDefaultDeclaration(e) => {
                    if let oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) =
                        &e.declaration
                        && let Some(id) = &f.id
                    {
                        collector.record(start, id.name.as_str(), Callable::Function(f), None);
                    }
                    continue;
                }
                other => other.as_declaration(),
            };
            match decl {
                Some(Declaration::FunctionDeclaration(f)) => {
                    if let Some(id) = &f.id {
                        collector.record(start, id.name.as_str(), Callable::Function(f), None);
                    }
                }
                Some(Declaration::VariableDeclaration(v)) => {
                    if let [binding] = v.declarations.as_slice()
                        && let BindingPattern::BindingIdentifier(id) = &binding.id
                        && let Some(f) = initializer(binding.init.as_ref())
                    {
                        collector.record(start, id.name.as_str(), f, None);
                    }
                }
                Some(Declaration::ClassDeclaration(class)) => {
                    let Some(class_id) = &class.id else { continue };
                    let name = class_id.name.as_str();
                    let invariants = collector.contract(start).invariants;
                    if !invariants.is_empty() {
                        collector.invariants.push(InvariantSite {
                            name: name.to_owned(),
                            position: Position::Class(class.body.span.start + 1),
                            invariants,
                        });
                    }
                    for element in &class.body.body {
                        let (key, f) = match element {
                            ClassElement::MethodDefinition(m)
                                if matches!(
                                    m.kind,
                                    MethodDefinitionKind::Method
                                        | MethodDefinitionKind::Constructor
                                ) && !m.computed
                                    && m.value.body.is_some() =>
                            {
                                (&m.key, Callable::Function(&m.value))
                            }
                            ClassElement::PropertyDefinition(p) if !p.computed => {
                                let Some(f) = initializer(p.value.as_ref()) else {
                                    continue;
                                };
                                (&p.key, f)
                            }
                            _ => continue,
                        };
                        if let oxc_ast::ast::PropertyKey::StaticIdentifier(id) = key {
                            collector.record(element.span().start, id.name.as_str(), f, Some(name));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Sites {
        sites: collector.sites,
        invariants: collector.invariants,
        ts_source: stripped.source,
    }
}
