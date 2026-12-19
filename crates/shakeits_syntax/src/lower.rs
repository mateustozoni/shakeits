//! oxc AST → ShakeITS IR.

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    self, AssignmentOperator, AssignmentTarget, BindingPattern, Expression, ForStatementInit,
    PropertyKey, SimpleAssignmentTarget, Statement, TSSignature, TSType, TSTypeName,
    TSTypeOperatorOperator,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator, UpdateOperator};

use std::cell::RefCell;
use std::collections::HashMap;

use oxc_ast::Comment;

use crate::LineIndex;
use crate::contracts::ContractText;
use crate::ir::*;

type R<T> = Result<T, LowerError>;

fn err<T>(line: Line, message: impl Into<String>) -> R<T> {
    Err(LowerError {
        message: message.into(),
        line,
    })
}

/// A `type X = ...` or `interface X { ... }` declared at the top of the file.
pub(crate) enum TypeDef<'a> {
    Alias(&'a TSType<'a>),
    Interface(&'a ast::TSInterfaceDeclaration<'a>),
}

pub(crate) type TypeEnv<'a> = HashMap<String, TypeDef<'a>>;

pub(crate) fn lower_function<'a>(
    f: &ast::Function<'a>,
    contract: &ContractText,
    lines: &LineIndex,
    loops: &LoopCtx<'_>,
    types: &TypeEnv<'a>,
) -> R<Function> {
    let line = lines.line(f.span.start);
    let name = match &f.id {
        Some(id) => id.name.to_string(),
        None => return err(line, "anonymous function"),
    };
    if f.r#async || f.generator {
        return err(
            line,
            format!("`{name}`: async and generator functions are not supported yet"),
        );
    }

    let mut params = Vec::new();
    for p in &f.params.items {
        let pname = match &p.pattern {
            BindingPattern::BindingIdentifier(b) => b.name.to_string(),
            _ => {
                return err(
                    line,
                    format!("`{name}`: destructured parameters are not supported yet"),
                );
            }
        };
        let jsdoc = contract
            .param_types
            .iter()
            .find(|(n, _)| *n == pname)
            .map(|(_, t)| t.as_str());
        let ty = match (&p.type_annotation, jsdoc) {
            (Some(t), _) => lower_type(&t.type_annotation, lines.line(t.span.start), types, 0)?,
            (None, Some(t)) => jsdoc_ty(t, line)?,
            (None, None) => {
                return err(
                    line,
                    format!(
                        "`{name}`: parameter `{pname}` needs a type (`: number` in TS, `@param {{number}} {pname}` in JS)"
                    ),
                );
            }
        };
        params.push((pname, ty));
    }
    if f.params.rest.is_some() {
        return err(
            line,
            format!("`{name}`: rest parameters are not supported yet"),
        );
    }
    let ret = match (&f.return_type, &contract.return_type) {
        (Some(t), _) => lower_type(&t.type_annotation, lines.line(t.span.start), types, 0)?,
        (None, Some(t)) => jsdoc_ty(t, line)?,
        (None, None) => {
            return err(
                line,
                format!("`{name}`: needs an explicit return type (`@returns {{...}}` in JS)"),
            );
        }
    };

    let requires = contract
        .requires
        .iter()
        .map(|(text, l)| lower_contract_expr(text, *l, false))
        .collect::<R<Vec<_>>>()?;
    let ensures = contract
        .ensures
        .iter()
        .map(|(text, l)| lower_contract_expr(text, *l, true))
        .collect::<R<Vec<_>>>()?;

    if contract.decreases.len() > 1 {
        return err(
            contract.decreases[1].1,
            format!("`{name}` takes at most one `@decreases` measure"),
        );
    }
    let decreases = contract
        .decreases
        .first()
        .map(|(text, l)| {
            if text.is_empty() {
                err(*l, "`@decreases` needs an expression")
            } else {
                lower_contract_expr(text, *l, false)
            }
        })
        .transpose()?;

    let body = match &f.body {
        Some(b) => Lower {
            lines,
            in_ensures: false,
            loops: Some(loops),
            types: Some(types),
        }
        .stmts(&b.statements),
        None => err(line, "function has no body"),
    };

    Ok(Function {
        name,
        params,
        ret,
        requires,
        ensures,
        decreases,
        body,
        line,
        verify: contract.verify,
    })
}

const UNSUPPORTED_TYPE: &str = "supported types are `number`, `boolean`, `string`, arrays `T[]` / `Array<T>` (readonly or not) of those or of immutable objects, `void` and immutable objects (type literals, or `type`/`interface` declared in this file) of those";

/// `T[]`, where `T` is a scalar or an object without arrays.
fn array_of(elem: Ty, line: Line) -> R<Ty> {
    fn has_array(t: &Ty) -> bool {
        match t {
            Ty::Array(_) => true,
            Ty::Object(fs) => fs.iter().any(|(_, t)| has_array(t)),
            _ => false,
        }
    }
    if elem == Ty::Void || has_array(&elem) {
        return err(
            line,
            "array elements must be `number`, `boolean`, `string` or objects of those (no arrays of arrays, no arrays inside array elements)",
        );
    }
    Ok(Ty::Array(Box::new(elem)))
}

fn lower_type<'a>(t: &TSType<'a>, line: Line, env: &TypeEnv<'a>, depth: u32) -> R<Ty> {
    if depth > 16 {
        return err(
            line,
            "type nesting is too deep (recursive types are not supported)",
        );
    }
    Ok(match t {
        TSType::TSNumberKeyword(_) => Ty::Number,
        TSType::TSBooleanKeyword(_) => Ty::Boolean,
        TSType::TSStringKeyword(_) => Ty::String,
        TSType::TSVoidKeyword(_) => Ty::Void,
        TSType::TSArrayType(a) => {
            array_of(lower_type(&a.element_type, line, env, depth + 1)?, line)?
        }
        // `readonly T[]` is the same type: parameters are never mutated.
        TSType::TSTypeOperatorType(op) if op.operator == TSTypeOperatorOperator::Readonly => {
            return lower_type(&op.type_annotation, line, env, depth + 1);
        }
        TSType::TSTypeLiteral(l) => Ty::Object(object_fields(&l.members, line, env, depth)?),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else {
                return err(line, UNSUPPORTED_TYPE);
            };
            let name = id.name.as_str();
            if name == "Readonly"
                && let Some(args) = &r.type_arguments
                && let [inner] = args.params.as_slice()
            {
                return lower_type(inner, line, env, depth + 1);
            }
            if (name == "Array" || name == "ReadonlyArray")
                && let Some(args) = &r.type_arguments
                && let [inner] = args.params.as_slice()
            {
                return array_of(lower_type(inner, line, env, depth + 1)?, line);
            }
            if r.type_arguments.is_some() {
                return err(line, format!("generic type `{name}<...>` is not supported"));
            }
            match env.get(name) {
                Some(TypeDef::Alias(t)) => lower_type(t, line, env, depth + 1)?,
                Some(TypeDef::Interface(i)) => {
                    if !i.extends.is_empty() || i.type_parameters.is_some() {
                        return err(
                            line,
                            format!(
                                "interface `{name}` uses `extends` or generics, which are not supported"
                            ),
                        );
                    }
                    Ty::Object(object_fields(&i.body.body, line, env, depth)?)
                }
                None => {
                    return err(
                        line,
                        format!(
                            "unknown type `{name}` (only types declared in this file are supported)"
                        ),
                    );
                }
            }
        }
        _ => return err(line, UNSUPPORTED_TYPE),
    })
}

fn object_fields<'a>(
    members: &[TSSignature<'a>],
    line: Line,
    env: &TypeEnv<'a>,
    depth: u32,
) -> R<Vec<(String, Ty)>> {
    let mut fields: Vec<(String, Ty)> = Vec::new();
    for m in members {
        let TSSignature::TSPropertySignature(p) = m else {
            return err(
                line,
                "object types may only contain plain fields (no methods or index signatures)",
            );
        };
        let PropertyKey::StaticIdentifier(key) = &p.key else {
            return err(line, "object field names must be plain identifiers");
        };
        let name = key.name.to_string();
        if p.optional || p.computed {
            return err(
                line,
                format!("field `{name}` is optional or computed, which is not supported"),
            );
        }
        let Some(ann) = &p.type_annotation else {
            return err(line, format!("field `{name}` needs a type"));
        };
        let ty = lower_type(&ann.type_annotation, line, env, depth + 1)?;
        if ty == Ty::Void {
            return err(line, format!("field `{name}` cannot have type void"));
        }
        if fields.iter().any(|(n, _)| *n == name) {
            return err(line, format!("duplicate field `{name}`"));
        }
        fields.push((name, ty));
    }
    Ok(fields)
}

/// A JSDoc type string, for `.js` files. Objects are written inline:
/// `{x: number, y: string}`.
fn jsdoc_ty(t: &str, line: Line) -> R<Ty> {
    let t = t.trim();
    if let Some(inner) = t.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        let mut fields: Vec<(String, Ty)> = Vec::new();
        for part in split_top_level(inner) {
            let part = part.trim();
            if part.is_empty() {
                continue;
            }
            let Some((name, ty)) = part.split_once(':') else {
                return err(
                    line,
                    format!("JSDoc object field `{part}` needs `name: type`"),
                );
            };
            let name = name.trim();
            if name.is_empty()
                || !name
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '$')
            {
                return err(
                    line,
                    format!("JSDoc object field `{name}` is not a plain identifier"),
                );
            }
            let ty = jsdoc_ty(ty, line)?;
            if ty == Ty::Void || fields.iter().any(|(n, _)| n == name) {
                return err(
                    line,
                    format!("bad or duplicate JSDoc object field `{name}`"),
                );
            }
            fields.push((name.to_string(), ty));
        }
        return Ok(Ty::Object(fields));
    }
    if let Some(rest) = t.strip_prefix("readonly ") {
        return jsdoc_ty(rest, line);
    }
    if let Some(inner) = t.strip_suffix("[]") {
        return array_of(jsdoc_ty(inner, line)?, line);
    }
    for head in ["Array<", "ReadonlyArray<"] {
        if let Some(inner) = t.strip_prefix(head).and_then(|r| r.strip_suffix('>')) {
            return array_of(jsdoc_ty(inner, line)?, line);
        }
    }
    Ok(match t.replace(' ', "").as_str() {
        "number" => Ty::Number,
        "boolean" => Ty::Boolean,
        "string" => Ty::String,
        "void" | "undefined" => Ty::Void,
        other => return err(line, format!("JSDoc type `{other}` is not supported in v0")),
    })
}

/// Split at commas that are not inside `{}`, `<>` or `()`.
fn split_top_level(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0i32, 0);
    for (i, c) in s.char_indices() {
        match c {
            '{' | '<' | '(' | '[' => depth += 1,
            '}' | '>' | ')' | ']' => depth -= 1,
            ',' | ';' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

/// Contract expressions are parsed on their own with oxc's expression parser.
fn lower_contract_expr(text: &str, line: Line, in_ensures: bool) -> R<Expr> {
    if text.is_empty() {
        return err(line, "empty contract clause");
    }
    let allocator = Allocator::default();
    let src = allocator.alloc_str(text);
    let expr = Parser::new(&allocator, src, SourceType::ts())
        .parse_expression()
        .map_err(|e| LowerError {
            message: format!(
                "cannot parse contract `{text}`: {}",
                e.first().map(|d| d.to_string()).unwrap_or_default()
            ),
            line,
        })?;
    // Every node of a contract reports the line of its tag.
    let lines = LineIndex { starts: vec![0] };
    let mut e = Lower {
        lines: &lines,
        in_ensures,
        loops: None,
        types: None,
    }
    .expr(&expr)?;
    set_line(&mut e, line);
    Ok(e)
}

fn set_line(e: &mut Expr, line: Line) {
    e.line = line;
    match &mut e.kind {
        ExprKind::Num(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Var(_)
        | ExprKind::Result => {}
        ExprKind::Length(a)
        | ExprKind::IsInteger(a)
        | ExprKind::IsNaN(a)
        | ExprKind::IsFinite(a)
        | ExprKind::Unary(_, a)
        | ExprKind::Field(a, _) => set_line(a, line),
        ExprKind::Object(fields) => fields.iter_mut().for_each(|(_, a)| set_line(a, line)),
        ExprKind::ArrayLit(es, _) => es.iter_mut().for_each(|a| set_line(a, line)),
        ExprKind::ArrayFill(a, b) => {
            set_line(a, line);
            set_line(b, line);
        }
        ExprKind::Method(a, _, args) => {
            set_line(a, line);
            args.iter_mut().for_each(|a| set_line(a, line));
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            set_line(a, line);
            set_line(b, line);
        }
        ExprKind::Math(_, args) => args.iter_mut().for_each(|a| set_line(a, line)),
        ExprKind::Cond(a, b, c) => {
            set_line(a, line);
            set_line(b, line);
            set_line(c, line);
        }
        ExprKind::Call(_, args) => args.iter_mut().for_each(|a| set_line(a, line)),
        ExprKind::Quant { lo, hi, body, .. } => {
            set_line(lo, line);
            set_line(hi, line);
            set_line(body, line);
        }
    }
}

struct Lower<'l, 'c, 't> {
    lines: &'l LineIndex,
    in_ensures: bool,
    loops: Option<&'l LoopCtx<'c>>,
    /// The file's type declarations, to read `const xs: T[] = []`.
    types: Option<&'l TypeEnv<'t>>,
}

/// What the lowering of loop statements needs to find their `@invariant`s.
pub(crate) struct LoopCtx<'l> {
    /// `.sts` contract blocks by the offset of the statement they precede.
    pub native: RefCell<&'l mut HashMap<u32, ContractText>>,
    pub comments: &'l [Comment],
    pub source: &'l str,
}

impl<'t> Lower<'_, '_, 't> {
    fn line(&self, node: &impl GetSpan) -> Line {
        self.lines.line(node.span().start)
    }

    fn stmts(&self, stmts: &[Statement<'t>]) -> R<Vec<Stmt>> {
        let mut out = Vec::new();
        for s in stmts {
            self.stmt(s, &mut out)?;
        }
        Ok(out)
    }

    fn block(&self, s: &Statement<'t>) -> R<Vec<Stmt>> {
        match s {
            Statement::BlockStatement(b) => self.stmts(&b.body),
            other => self.stmts(std::slice::from_ref(other)),
        }
    }

    fn stmt(&self, s: &Statement<'t>, out: &mut Vec<Stmt>) -> R<()> {
        let line = self.line(s);
        match s {
            Statement::BlockStatement(b) => out.extend(self.stmts(&b.body)?),
            Statement::EmptyStatement(_) => {}
            Statement::VariableDeclaration(v) => self.var_decl(v, line, out)?,
            Statement::ReturnStatement(r) => {
                let value = r.argument.as_ref().map(|e| self.expr(e)).transpose()?;
                out.push(Stmt::Return { value, line });
            }
            Statement::IfStatement(i) => out.push(Stmt::If {
                cond: self.expr(&i.test)?,
                then: self.block(&i.consequent)?,
                els: match &i.alternate {
                    Some(a) => self.block(a)?,
                    None => Vec::new(),
                },
                line,
            }),
            Statement::ExpressionStatement(e) => self.expr_stmt(&e.expression, line, out)?,
            Statement::WhileStatement(w) => {
                let (invariants, decreases) = self.loop_clauses(w.span.start, line)?;
                out.push(Stmt::While {
                    cond: self.expr(&w.test)?,
                    invariants,
                    decreases,
                    body: self.block(&w.body)?,
                    step: Vec::new(),
                    line,
                });
            }
            Statement::ForStatement(f) => {
                let (invariants, decreases) = self.loop_clauses(f.span.start, line)?;
                match &f.init {
                    None => {}
                    Some(ForStatementInit::VariableDeclaration(v)) => {
                        self.var_decl(v, line, out)?
                    }
                    Some(init) => match init.as_expression() {
                        Some(e) => self.expr_stmt(e, line, out)?,
                        None => return err(line, "unsupported for-loop initialiser"),
                    },
                }
                let Some(test) = &f.test else {
                    return err(line, "a for loop needs a condition");
                };
                let body = self.block(&f.body)?;
                let mut step = Vec::new();
                if let Some(u) = &f.update {
                    self.expr_stmt(u, line, &mut step)?;
                }
                out.push(Stmt::While {
                    cond: self.expr(test)?,
                    invariants,
                    decreases,
                    body,
                    step,
                    line,
                });
            }
            Statement::DoWhileStatement(_)
            | Statement::ForOfStatement(_)
            | Statement::ForInStatement(_) => {
                return err(
                    line,
                    "only `while` and `for (init; cond; update)` loops are supported",
                );
            }
            Statement::BreakStatement(b) => {
                if b.label.is_some() {
                    return err(line, "labelled `break` is not supported");
                }
                out.push(Stmt::Break { line });
            }
            Statement::ContinueStatement(c) => {
                if c.label.is_some() {
                    return err(line, "labelled `continue` is not supported");
                }
                out.push(Stmt::Continue { line });
            }
            _ => return err(line, "statement not supported in v0"),
        }
        Ok(())
    }

    fn var_decl(&self, v: &ast::VariableDeclaration<'t>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        for d in &v.declarations {
            let name = match &d.id {
                BindingPattern::BindingIdentifier(b) => b.name.to_string(),
                _ => return err(line, "destructuring is not supported yet"),
            };
            let Some(init) = &d.init else {
                return err(
                    line,
                    format!("`{name}` must be initialised where it is declared"),
                );
            };
            if let Some((arr, "pop")) = self.array_method(init)
                && matches!(init, Expression::CallExpression(c) if c.arguments.is_empty())
            {
                out.push(Stmt::Pop {
                    name: arr,
                    bind: Some(name),
                    line,
                });
                continue;
            }
            let mut init_expr = self.expr(init)?;
            // `const xs: T[] = []`: the annotation gives the empty array its type.
            if let (Some(ann), ExprKind::ArrayLit(es, ty @ None)) =
                (&d.type_annotation, &mut init_expr.kind)
                && es.is_empty()
                && let Some(env) = self.types
            {
                *ty = Some(lower_type(&ann.type_annotation, line, env, 0)?);
            }
            out.push(Stmt::Let {
                name,
                init: init_expr,
                line,
            });
        }
        Ok(())
    }

    /// `xs.push(..)` / `xs.pop()`: the array's name and the method.
    fn array_method(&self, e: &Expression<'t>) -> Option<(String, &'static str)> {
        let Expression::CallExpression(c) = e else {
            return None;
        };
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return None;
        };
        let Expression::Identifier(id) = &m.object else {
            return None;
        };
        let method = match m.property.name.as_str() {
            "push" => "push",
            "pop" => "pop",
            _ => return None,
        };
        Some((id.name.to_string(), method))
    }

    /// `x = e`, `x += e`, `x++`, `xs[i] = e`, `xs.push(e)`, `xs.pop()`,
    /// `console.assert(e)`.
    fn expr_stmt(&self, e: &Expression<'t>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        let var = |name: &str| Expr {
            kind: ExprKind::Var(name.to_string()),
            line,
        };
        match e {
            Expression::AssignmentExpression(a) => {
                if let AssignmentTarget::ComputedMemberExpression(m) = &a.left
                    && let Expression::Identifier(id) = &m.object
                {
                    let name = id.name.to_string();
                    let index = self.expr(&m.expression)?;
                    let rhs = self.expr(&a.right)?;
                    let value = match a.operator {
                        AssignmentOperator::Assign => rhs,
                        op => {
                            let bop = match op {
                                AssignmentOperator::Addition => BinOp::Add,
                                AssignmentOperator::Subtraction => BinOp::Sub,
                                AssignmentOperator::Multiplication => BinOp::Mul,
                                AssignmentOperator::Division => BinOp::Div,
                                _ => return err(line, "this compound assignment is not supported"),
                            };
                            let cur = Expr {
                                kind: ExprKind::Index(
                                    Box::new(var(&name)),
                                    Box::new(index.clone()),
                                ),
                                line,
                            };
                            Expr {
                                kind: ExprKind::Binary(bop, Box::new(cur), Box::new(rhs)),
                                line,
                            }
                        }
                    };
                    out.push(Stmt::Store {
                        name,
                        index,
                        value,
                        line,
                    });
                    return Ok(());
                }
                let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else {
                    return err(
                        line,
                        "only assignment to local variables and `xs[i] = v` on local arrays is supported: object fields are immutable (build a new object instead of assigning a field)",
                    );
                };
                let name = id.name.to_string();
                let rhs = self.expr(&a.right)?;
                let op = match a.operator {
                    AssignmentOperator::Assign => None,
                    AssignmentOperator::Addition => Some(BinOp::Add),
                    AssignmentOperator::Subtraction => Some(BinOp::Sub),
                    AssignmentOperator::Multiplication => Some(BinOp::Mul),
                    AssignmentOperator::Division => Some(BinOp::Div),
                    AssignmentOperator::Remainder => Some(BinOp::Rem),
                    _ => return err(line, "this compound assignment is not supported"),
                };
                let value = match op {
                    None => rhs,
                    Some(op) => Expr {
                        kind: ExprKind::Binary(op, Box::new(var(&name)), Box::new(rhs)),
                        line,
                    },
                };
                out.push(Stmt::Assign { name, value, line });
            }
            Expression::UpdateExpression(u) => {
                let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument else {
                    return err(
                        line,
                        "`++`/`--` only on local variables (object fields cannot be mutated)",
                    );
                };
                let name = id.name.to_string();
                let op = match u.operator {
                    UpdateOperator::Increment => BinOp::Add,
                    UpdateOperator::Decrement => BinOp::Sub,
                };
                let one = Expr {
                    kind: ExprKind::Num(1.0),
                    line,
                };
                out.push(Stmt::Assign {
                    value: Expr {
                        kind: ExprKind::Binary(op, Box::new(var(&name)), Box::new(one)),
                        line,
                    },
                    name,
                    line,
                });
            }
            Expression::CallExpression(c) if let Some((name, method)) = self.array_method(e) => {
                match (method, c.arguments.as_slice()) {
                    ("push", [arg]) => {
                        let Some(arg) = arg.as_expression() else {
                            return err(line, "spread arguments are not supported");
                        };
                        out.push(Stmt::Push {
                            name,
                            value: self.expr(arg)?,
                            line,
                        });
                    }
                    ("pop", []) => out.push(Stmt::Pop {
                        name,
                        bind: None,
                        line,
                    }),
                    ("push", _) => {
                        return err(line, "`push` takes exactly one argument here");
                    }
                    _ => return err(line, "`pop` takes no arguments"),
                }
            }
            Expression::CallExpression(c) if is_member(&c.callee, "console", "assert") => {
                let [arg] = c.arguments.as_slice() else {
                    return err(line, "console.assert takes exactly one argument here");
                };
                let Some(arg) = arg.as_expression() else {
                    return err(line, "spread arguments are not supported");
                };
                out.push(Stmt::Assert {
                    cond: self.expr(arg)?,
                    line,
                });
            }
            _ => {
                return err(
                    line,
                    "only assignments, `++`/`--` and console.assert(...) are supported as expression statements",
                );
            }
        }
        Ok(())
    }

    /// The `@invariant` clauses written above the loop starting at `start`.
    fn loop_clauses(&self, start: u32, line: Line) -> R<(Vec<Expr>, Option<Expr>)> {
        let Some(ctx) = self.loops else {
            return err(line, "loops are not allowed here");
        };
        let native = ctx.native.borrow_mut().remove(&start).unwrap_or_default();
        let mut clauses = native.invariants;
        let mut decreases = native.decreases;
        let (inv, dec) =
            crate::contracts::loop_clauses_before(ctx.source, ctx.comments, start, |o| {
                self.lines.line(o)
            });
        clauses.extend(inv);
        decreases.extend(dec);
        if decreases.len() > 1 {
            return err(
                decreases[1].1,
                "a loop takes at most one `@decreases` measure",
            );
        }
        let invariants = clauses
            .iter()
            .map(|(text, l)| lower_contract_expr(text, *l, false))
            .collect::<R<Vec<_>>>()?;
        let decreases = decreases
            .first()
            .map(|(text, l)| {
                if text.is_empty() {
                    err(*l, "`@decreases` needs an expression")
                } else {
                    lower_contract_expr(text, *l, false)
                }
            })
            .transpose()?;
        Ok((invariants, decreases))
    }

    /// `forall(lo, hi, k => body)` and `exists(lo, hi, k => body)`.
    fn quantifier(&self, forall: bool, args: &[ast::Argument<'t>], line: Line) -> R<Expr> {
        let name = if forall { "forall" } else { "exists" };
        let usage = format!("{name}(lo, hi, k => condition)");
        let [lo, hi, f] = args else {
            return err(line, format!("{name} takes three arguments: {usage}"));
        };
        let (Some(lo), Some(hi), Some(Expression::ArrowFunctionExpression(f))) =
            (lo.as_expression(), hi.as_expression(), f.as_expression())
        else {
            return err(line, format!("expected {usage}"));
        };
        let var = match f.params.items.as_slice() {
            [p] => match &p.pattern {
                BindingPattern::BindingIdentifier(b) => b.name.to_string(),
                _ => return err(line, format!("expected {usage}")),
            },
            _ => return err(line, format!("the function in {name} takes one parameter")),
        };
        let body = match f.body.as_expression() {
            Some(e) => self.expr(e)?,
            None => {
                return err(
                    line,
                    format!("the function in {name} must be `k => expression`"),
                );
            }
        };
        Ok(Expr {
            kind: ExprKind::Quant {
                forall,
                var,
                lo: Box::new(self.expr(lo)?),
                hi: Box::new(self.expr(hi)?),
                body: Box::new(body),
            },
            line,
        })
    }

    /// `` `a${x}b` `` is `"a" + x + "b"`: the verifier then insists that `x`
    /// is a string, so no implicit number-to-string conversion sneaks in.
    fn template(&self, t: &ast::TemplateLiteral<'t>, line: Line) -> R<Expr> {
        let lit = |s: Vec<u16>| Expr {
            kind: ExprKind::Str(s),
            line,
        };
        let mut acc: Option<Expr> = None;
        let push = |acc: &mut Option<Expr>, e: Expr| {
            *acc = Some(match acc.take() {
                None => e,
                Some(a) => Expr {
                    kind: ExprKind::Binary(BinOp::Add, Box::new(a), Box::new(e)),
                    line,
                },
            });
        };
        for (i, q) in t.quasis.iter().enumerate() {
            let Some(cooked) = &q.value.cooked else {
                return err(line, "invalid escape in template literal");
            };
            if !cooked.is_empty() || i == 0 {
                push(&mut acc, lit(cooked.encode_utf16().collect()));
            }
            if let Some(e) = t.expressions.get(i) {
                push(&mut acc, self.expr(e)?);
            }
        }
        Ok(acc.unwrap_or_else(|| lit(Vec::new())))
    }

    /// `new Array(n).fill(v)` / `Array(n).fill(v)`.
    fn array_fill(&self, c: &ast::CallExpression<'t>, line: Line) -> R<Option<Expr>> {
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return Ok(None);
        };
        if m.property.name != "fill" {
            return Ok(None);
        }
        let ctor_args = match &m.object {
            Expression::NewExpression(n) if matches!(&n.callee, Expression::Identifier(id) if id.name == "Array") => {
                &n.arguments
            }
            Expression::CallExpression(k) if matches!(&k.callee, Expression::Identifier(id) if id.name == "Array") => {
                &k.arguments
            }
            _ => return Ok(None),
        };
        let ([len], [val]) = (ctor_args.as_slice(), c.arguments.as_slice()) else {
            return err(
                line,
                "write `new Array(n).fill(v)` with exactly one argument each",
            );
        };
        let (Some(len), Some(val)) = (len.as_expression(), val.as_expression()) else {
            return err(line, "spread arguments are not supported");
        };
        Ok(Some(Expr {
            kind: ExprKind::ArrayFill(Box::new(self.expr(len)?), Box::new(self.expr(val)?)),
            line,
        }))
    }

    fn expr(&self, e: &Expression<'t>) -> R<Expr> {
        let line = self.line(e);
        let b = |x: Expr| Box::new(x);
        let kind = match e {
            Expression::NumericLiteral(n) => ExprKind::Num(n.value),
            Expression::BooleanLiteral(v) => ExprKind::Bool(v.value),
            Expression::StringLiteral(s) => ExprKind::Str(s.value.encode_utf16().collect()),
            Expression::TemplateLiteral(t) => return self.template(t, line),
            Expression::ArrayExpression(a) => {
                let mut elems = Vec::new();
                for el in &a.elements {
                    match el.as_expression() {
                        Some(e) => elems.push(self.expr(e)?),
                        None => {
                            return err(
                                line,
                                "spread and holes in array literals are not supported",
                            );
                        }
                    }
                }
                ExprKind::ArrayLit(elems, None)
            }
            Expression::ObjectExpression(o) => {
                let mut fields: Vec<(String, Expr)> = Vec::new();
                for p in &o.properties {
                    let ast::ObjectPropertyKind::ObjectProperty(p) = p else {
                        return err(line, "object spread is not supported");
                    };
                    if p.kind != ast::PropertyKind::Init || p.method || p.computed {
                        return err(
                            line,
                            "object literals may only contain `name: value` fields",
                        );
                    }
                    let PropertyKey::StaticIdentifier(key) = &p.key else {
                        return err(line, "object field names must be plain identifiers");
                    };
                    let name = key.name.to_string();
                    if fields.iter().any(|(n, _)| *n == name) {
                        return err(line, format!("duplicate field `{name}`"));
                    }
                    fields.push((name, self.expr(&p.value)?));
                }
                ExprKind::Object(fields)
            }
            Expression::Identifier(id) => {
                if self.in_ensures && id.name == "result" {
                    ExprKind::Result
                } else if id.name == "NaN" {
                    ExprKind::Num(f64::NAN)
                } else if id.name == "Infinity" {
                    ExprKind::Num(f64::INFINITY)
                } else {
                    ExprKind::Var(id.name.to_string())
                }
            }
            Expression::ParenthesizedExpression(p) => return self.expr(&p.expression),
            // `xs[i]!` is fine: the bounds obligation on `xs[i]` proves it is defined.
            Expression::TSNonNullExpression(n)
                if matches!(n.expression, Expression::ComputedMemberExpression(_)) =>
            {
                return self.expr(&n.expression);
            }
            Expression::TSAsExpression(_) | Expression::TSNonNullExpression(_) => {
                return err(
                    line,
                    "type assertions are not supported (they would be trusted, not checked)",
                );
            }
            Expression::StaticMemberExpression(m) if m.property.name == "length" && !m.optional => {
                ExprKind::Length(b(self.expr(&m.object)?))
            }
            Expression::StaticMemberExpression(m) if !m.optional => {
                ExprKind::Field(b(self.expr(&m.object)?), m.property.name.to_string())
            }
            Expression::ComputedMemberExpression(m) if !m.optional => {
                ExprKind::Index(b(self.expr(&m.object)?), b(self.expr(&m.expression)?))
            }
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::UnaryNegation => {
                    ExprKind::Unary(UnOp::Neg, b(self.expr(&u.argument)?))
                }
                UnaryOperator::LogicalNot => ExprKind::Unary(UnOp::Not, b(self.expr(&u.argument)?)),
                op => {
                    return err(
                        line,
                        format!("unary operator `{}` not supported", op.as_str()),
                    );
                }
            },
            Expression::BinaryExpression(x) => {
                let op = match x.operator {
                    BinaryOperator::Addition => BinOp::Add,
                    BinaryOperator::Subtraction => BinOp::Sub,
                    BinaryOperator::Multiplication => BinOp::Mul,
                    BinaryOperator::Division => BinOp::Div,
                    BinaryOperator::Remainder => BinOp::Rem,
                    BinaryOperator::StrictEquality => BinOp::Eq,
                    BinaryOperator::StrictInequality => BinOp::Ne,
                    BinaryOperator::LessThan => BinOp::Lt,
                    BinaryOperator::LessEqualThan => BinOp::Le,
                    BinaryOperator::GreaterThan => BinOp::Gt,
                    BinaryOperator::GreaterEqualThan => BinOp::Ge,
                    BinaryOperator::Equality | BinaryOperator::Inequality => {
                        return err(line, "use `===` / `!==`; loose equality is not supported");
                    }
                    op => {
                        return err(
                            line,
                            format!("operator `{}` not supported in v0", op.as_str()),
                        );
                    }
                };
                ExprKind::Binary(op, b(self.expr(&x.left)?), b(self.expr(&x.right)?))
            }
            Expression::LogicalExpression(x) => {
                let op = match x.operator {
                    LogicalOperator::And => BinOp::And,
                    LogicalOperator::Or => BinOp::Or,
                    LogicalOperator::Coalesce => return err(line, "`??` not supported"),
                };
                ExprKind::Binary(op, b(self.expr(&x.left)?), b(self.expr(&x.right)?))
            }
            Expression::ConditionalExpression(c) => ExprKind::Cond(
                b(self.expr(&c.test)?),
                b(self.expr(&c.consequent)?),
                b(self.expr(&c.alternate)?),
            ),
            Expression::CallExpression(c) => {
                if c.optional {
                    return err(line, "optional calls are not supported");
                }
                if let Expression::Identifier(id) = &c.callee
                    && (id.name == "forall" || id.name == "exists")
                {
                    return self.quantifier(id.name == "forall", &c.arguments, line);
                }

                if let Some(fill) = self.array_fill(c, line)? {
                    return Ok(fill);
                }
                let mut args = Vec::new();
                for a in &c.arguments {
                    match a.as_expression() {
                        Some(a) => args.push(self.expr(a)?),
                        None => return err(line, "spread arguments are not supported"),
                    }
                }
                if let Expression::StaticMemberExpression(m) = &c.callee
                    && matches!(&m.object, Expression::Identifier(id) if id.name == "Math")
                {
                    let (f, arity) = match m.property.name.as_str() {
                        "abs" => (MathFn::Abs, 1..=1),
                        "min" => (MathFn::Min, 2..=usize::MAX),
                        "max" => (MathFn::Max, 2..=usize::MAX),
                        "floor" => (MathFn::Floor, 1..=1),
                        "ceil" => (MathFn::Ceil, 1..=1),
                        "trunc" => (MathFn::Trunc, 1..=1),
                        other => {
                            return err(
                                line,
                                format!(
                                    "`Math.{other}` is not supported (abs, min, max, floor, ceil, trunc are)"
                                ),
                            );
                        }
                    };
                    if !arity.contains(&args.len()) {
                        return err(
                            line,
                            format!(
                                "wrong number of arguments to `Math.{}` (min and max need at least two)",
                                f.name()
                            ),
                        );
                    }
                    return Ok(Expr {
                        kind: ExprKind::Math(f, args),
                        line,
                    });
                }
                let number_pred = ["isInteger", "isNaN", "isFinite"]
                    .into_iter()
                    .find(|p| is_member(&c.callee, "Number", p));
                if let Some(pred) = number_pred {
                    let [a] = <[Expr; 1]>::try_from(args).map_err(|_| LowerError {
                        message: format!("Number.{pred} takes one argument"),
                        line,
                    })?;
                    match pred {
                        "isInteger" => ExprKind::IsInteger(b(a)),
                        "isNaN" => ExprKind::IsNaN(b(a)),
                        _ => ExprKind::IsFinite(b(a)),
                    }
                } else if let Expression::StaticMemberExpression(m) = &c.callee
                    && !m.optional
                {
                    let name = m.property.name.as_str();
                    let ok = match name {
                        "charAt" | "startsWith" | "endsWith" | "includes" | "indexOf" => {
                            args.len() == 1
                        }
                        "slice" => matches!(args.len(), 0..=2),
                        _ => {
                            return err(
                                line,
                                format!(
                                    "method `.{name}(...)` is not supported (strings: charAt, startsWith, endsWith, includes, indexOf, slice)"
                                ),
                            );
                        }
                    };
                    if !ok {
                        return err(line, format!("wrong number of arguments to `.{name}`"));
                    }
                    ExprKind::Method(b(self.expr(&m.object)?), name.to_string(), args)
                } else if let Expression::Identifier(id) = &c.callee
                    && id.name == "implies"
                {
                    let [a, b] = <[Expr; 2]>::try_from(args).map_err(|_| LowerError {
                        message: "implies takes two arguments".into(),
                        line,
                    })?;
                    ExprKind::Binary(BinOp::Implies, Box::new(a), Box::new(b))
                } else if let Expression::Identifier(id) = &c.callee {
                    ExprKind::Call(id.name.to_string(), args)
                } else {
                    return err(
                        line,
                        "only calls to top-level functions in the same file are supported",
                    );
                }
            }
            _ => return err(line, "expression not supported in v0"),
        };
        Ok(Expr { kind, line })
    }
}

fn is_member(e: &Expression<'_>, object: &str, property: &str) -> bool {
    matches!(e, Expression::StaticMemberExpression(m)
        if m.property.name == property
        && matches!(&m.object, Expression::Identifier(id) if id.name == object))
}
