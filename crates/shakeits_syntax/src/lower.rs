//! oxc AST → ShakeITS IR.

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    self, AssignmentOperator, AssignmentTarget, BindingPattern, Expression, ForStatementInit,
    SimpleAssignmentTarget, Statement, TSType, TSTypeOperatorOperator,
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

pub(crate) fn lower_function(
    f: &ast::Function<'_>,
    contract: &ContractText,
    lines: &LineIndex,
    loops: &LoopCtx<'_>,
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
            (Some(t), _) => lower_type(&t.type_annotation, lines.line(t.span.start))?,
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
        (Some(t), _) => lower_type(&t.type_annotation, lines.line(t.span.start))?,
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

    let body = match &f.body {
        Some(b) => Lower {
            lines,
            in_ensures: false,
            loops: Some(loops),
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
        body,
        line,
        verify: contract.verify,
    })
}

fn lower_type(t: &TSType<'_>, line: Line) -> R<Ty> {
    Ok(match t {
        TSType::TSNumberKeyword(_) => Ty::Number,
        TSType::TSBooleanKeyword(_) => Ty::Boolean,
        TSType::TSVoidKeyword(_) => Ty::Void,
        TSType::TSArrayType(a) if matches!(a.element_type, TSType::TSNumberKeyword(_)) => {
            Ty::NumberArray
        }
        // `readonly number[]`: v0 never mutates arrays, so this is the same type.
        TSType::TSTypeOperatorType(op) if op.operator == TSTypeOperatorOperator::Readonly => {
            return lower_type(&op.type_annotation, line);
        }
        _ => {
            return err(
                line,
                "only `number`, `boolean`, `number[]` and `void` are supported in v0",
            );
        }
    })
}

/// A JSDoc type string, for `.js` files.
fn jsdoc_ty(t: &str, line: Line) -> R<Ty> {
    Ok(match t.replace(' ', "").as_str() {
        "number" => Ty::Number,
        "boolean" => Ty::Boolean,
        "void" | "undefined" => Ty::Void,
        "number[]" | "Array<number>" | "readonlynumber[]" | "ReadonlyArray<number>" => {
            Ty::NumberArray
        }
        other => return err(line, format!("JSDoc type `{other}` is not supported in v0")),
    })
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
    }
    .expr(&expr)?;
    set_line(&mut e, line);
    Ok(e)
}

fn set_line(e: &mut Expr, line: Line) {
    e.line = line;
    match &mut e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Result => {}
        ExprKind::Length(a) | ExprKind::IsInteger(a) | ExprKind::Unary(_, a) => set_line(a, line),
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            set_line(a, line);
            set_line(b, line);
        }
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

struct Lower<'l, 'c> {
    lines: &'l LineIndex,
    in_ensures: bool,
    loops: Option<&'l LoopCtx<'c>>,
}

/// What the lowering of loop statements needs to find their `@invariant`s.
pub(crate) struct LoopCtx<'l> {
    /// `.sts` contract blocks by the offset of the statement they precede.
    pub native: RefCell<&'l mut HashMap<u32, ContractText>>,
    pub comments: &'l [Comment],
    pub source: &'l str,
}

impl Lower<'_, '_> {
    fn line(&self, node: &impl GetSpan) -> Line {
        self.lines.line(node.span().start)
    }

    fn stmts(&self, stmts: &[Statement<'_>]) -> R<Vec<Stmt>> {
        let mut out = Vec::new();
        for s in stmts {
            self.stmt(s, &mut out)?;
        }
        Ok(out)
    }

    fn block(&self, s: &Statement<'_>) -> R<Vec<Stmt>> {
        match s {
            Statement::BlockStatement(b) => self.stmts(&b.body),
            other => self.stmts(std::slice::from_ref(other)),
        }
    }

    fn stmt(&self, s: &Statement<'_>, out: &mut Vec<Stmt>) -> R<()> {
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
                let invariants = self.invariants(w.span.start, line)?;
                out.push(Stmt::While {
                    cond: self.expr(&w.test)?,
                    invariants,
                    body: self.block(&w.body)?,
                    line,
                });
            }
            Statement::ForStatement(f) => {
                let invariants = self.invariants(f.span.start, line)?;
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
                let mut body = self.block(&f.body)?;
                if let Some(u) = &f.update {
                    self.expr_stmt(u, line, &mut body)?;
                }
                out.push(Stmt::While {
                    cond: self.expr(test)?,
                    invariants,
                    body,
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
            Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
                return err(line, "`break` and `continue` are not supported yet");
            }
            _ => return err(line, "statement not supported in v0"),
        }
        Ok(())
    }

    fn var_decl(&self, v: &ast::VariableDeclaration<'_>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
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
            out.push(Stmt::Let {
                name,
                init: self.expr(init)?,
                line,
            });
        }
        Ok(())
    }

    /// `x = e`, `x += e`, `x++`, `console.assert(e)`.
    fn expr_stmt(&self, e: &Expression<'_>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        let var = |name: &str| Expr {
            kind: ExprKind::Var(name.to_string()),
            line,
        };
        match e {
            Expression::AssignmentExpression(a) => {
                let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else {
                    return err(
                        line,
                        "only assignment to local variables is supported (no mutation of arrays or objects yet)",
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
                    return err(line, "`++`/`--` only on local variables");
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
    fn invariants(&self, start: u32, line: Line) -> R<Vec<Expr>> {
        let Some(ctx) = self.loops else {
            return err(line, "loops are not allowed here");
        };
        let mut clauses = ctx
            .native
            .borrow_mut()
            .remove(&start)
            .map(|c| c.invariants)
            .unwrap_or_default();
        clauses.extend(crate::contracts::invariants_before(
            ctx.source,
            ctx.comments,
            start,
            |o| self.lines.line(o),
        ));
        clauses
            .iter()
            .map(|(text, l)| lower_contract_expr(text, *l, false))
            .collect()
    }

    /// `forall(lo, hi, k => body)` and `exists(lo, hi, k => body)`.
    fn quantifier(&self, forall: bool, args: &[ast::Argument<'_>], line: Line) -> R<Expr> {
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

    fn expr(&self, e: &Expression<'_>) -> R<Expr> {
        let line = self.line(e);
        let b = |x: Expr| Box::new(x);
        let kind = match e {
            Expression::NumericLiteral(n) => ExprKind::Num(n.value),
            Expression::BooleanLiteral(v) => ExprKind::Bool(v.value),
            Expression::Identifier(id) => {
                if self.in_ensures && id.name == "result" {
                    ExprKind::Result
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

                let mut args = Vec::new();
                for a in &c.arguments {
                    match a.as_expression() {
                        Some(a) => args.push(self.expr(a)?),
                        None => return err(line, "spread arguments are not supported"),
                    }
                }
                if is_member(&c.callee, "Number", "isInteger") {
                    let [a] = <[Expr; 1]>::try_from(args).map_err(|_| LowerError {
                        message: "Number.isInteger takes one argument".into(),
                        line,
                    })?;
                    ExprKind::IsInteger(b(a))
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
