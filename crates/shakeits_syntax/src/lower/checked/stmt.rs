//! Lower statements from the checked runtime tree, in source order.

use super::*;

fn var(name: &str, line: Line) -> Expr {
    Expr {
        kind: ExprKind::Var(name.to_owned()),
        line,
    }
}

fn binary(op: BinOp, left: Expr, right: Expr, line: Line) -> Expr {
    Expr {
        kind: ExprKind::Binary(op, Box::new(left), Box::new(right)),
        line,
    }
}

/// Recognize a direct method call on a named receiver.
fn method<'a, 'b>(callee: &'a Tree<'b>) -> Option<(&'a Tree<'b>, &'b str)> {
    let (Op::Member(name, false), [receiver]) = (callee.op, callee.children.as_slice()) else {
        return None;
    };
    matches!(receiver.op, Op::Name(..)).then_some((receiver, name))
}

impl Checked<'_, '_, '_, '_> {
    pub(super) fn statements(&self, root: &Tree<'_>, site: &Site<'_>, line: Line) -> R<Vec<Stmt>> {
        if !matches!(root.op, Op::Block(_)) {
            let value = self.expr(root)?;
            return Ok(vec![Stmt::Return {
                line: value.line,
                value: Some(value),
            }]);
        }
        // Directive strings precede the function's ordinary statements.
        let mut body = root.children.as_slice();
        while let [first, rest @ ..] = body
            && matches!(first.op, Op::Eval)
            && matches!(first.children.as_slice(), [s] if matches!(s.op, Op::String(_)))
        {
            body = rest;
        }
        if matches!(site, Site::Ctor(_)) {
            self.constructor(body, line)
        } else {
            self.sequence(body, false)
        }
    }

    fn constructor(&self, body: &[Tree<'_>], ctor_line: Line) -> R<Vec<Stmt>> {
        let mut out = Vec::new();
        for stmt in body {
            let line = self.line(stmt);
            if matches!(stmt.op, Op::Vars { .. }) {
                self.variables(stmt, line, &mut out)?;
                continue;
            }
            let (Op::Eval, [assignment]) = (stmt.op, stmt.children.as_slice()) else {
                return err(line, CTOR_RULE);
            };
            let (Op::Binary(op), [left, right]) = (assignment.op, assignment.children.as_slice())
            else {
                return err(line, CTOR_RULE);
            };
            let (Op::Member(name, false), [receiver]) = (left.op, left.children.as_slice()) else {
                return err(line, CTOR_RULE);
            };
            if op != "=" || !matches!(receiver.op, Op::This) {
                return err(line, CTOR_RULE);
            }
            out.push(Stmt::InitField {
                name: name.clone(),
                value: self.expr(right)?,
                line,
            });
        }
        out.push(Stmt::ReturnThis { line: ctor_line });
        Ok(out)
    }

    fn sequence(&self, stmts: &[Tree<'_>], scoped: bool) -> R<Vec<Stmt>> {
        let mut out = Vec::new();
        let mut locals = Vec::new();
        for stmt in stmts {
            let line = self.line(stmt);
            match (stmt.op, stmt.children.as_slice()) {
                (Op::Block(_), body) => out.extend(self.sequence(body, true)?),
                (Op::Empty, []) => {}
                (Op::Vars { .. }, _) => {
                    let names = self.variables(stmt, line, &mut out)?;
                    if scoped {
                        locals.extend(names);
                    }
                }
                (Op::Return(_), args) => out.push(Stmt::Return {
                    value: args.first().map(|n| self.expr(n)).transpose()?,
                    line,
                }),
                (Op::If(_), [test, yes, rest @ ..]) => out.push(Stmt::If {
                    cond: self.expr(test)?,
                    then: self.branch(yes)?,
                    els: self.sequence(rest, false)?,
                    line,
                }),
                (Op::Eval, [expr]) => out.push(self.effect(expr, line)?),
                (Op::Switch(_), [value, cases @ ..]) => {
                    self.switch(stmt, value, cases, &mut out)?
                }
                (Op::For { .. } | Op::While, _) => self.loop_stmt(stmt, line, &mut out)?,
                (Op::Break, []) => out.push(Stmt::Break { line }),
                (Op::Continue, []) => out.push(Stmt::Continue { line }),
                _ => return err(line, "unsupported checked statement"),
            }
        }
        if !locals.is_empty() && !matches!(out.last(), Some(Stmt::Return { .. })) {
            // A trailing break must remain visible to the enclosing switch.
            let end = out.len() - usize::from(matches!(out.last(), Some(Stmt::Break { .. })));
            out.insert(end, Stmt::EndScope(locals));
        }
        Ok(out)
    }

    fn branch(&self, stmt: &Tree<'_>) -> R<Vec<Stmt>> {
        self.sequence(std::slice::from_ref(stmt), false)
    }

    fn loop_stmt(&self, stmt: &Tree<'_>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        let (invariants, decreases) = self.loop_clauses(stmt.at, line)?;
        let mut parts = stmt.children.as_slice();
        let mut bindings = Vec::new();
        if let Op::For { init: true, .. } = stmt.op {
            let Some((init, rest)) = parts.split_first() else {
                return err(line, "missing checked loop initializer");
            };
            parts = rest;
            if matches!(init.op, Op::Vars { .. }) {
                bindings = self.variables(init, line, out)?;
            } else {
                out.push(self.effect(init, line)?);
            }
        }
        if matches!(stmt.op, Op::For { test: false, .. }) {
            return err(line, "a for loop needs a condition");
        }
        let (test, step, body) = match parts {
            [test, body] => (test, Vec::new(), body),
            [test, update, body] => (test, vec![self.effect(update, line)?], body),
            _ => return err(line, "missing checked loop condition or body"),
        };
        out.push(Stmt::While {
            cond: self.expr(test)?,
            invariants,
            decreases,
            body: self.branch(body)?,
            step,
            line,
        });
        if !bindings.is_empty() {
            out.push(Stmt::EndScope(bindings));
        }
        Ok(())
    }

    /// Return the names introduced here, including values bound by pop().
    fn variables(&self, stmt: &Tree<'_>, line: Line, out: &mut Vec<Stmt>) -> R<Vec<String>> {
        let mut names = Vec::new();
        for binding in &stmt.children {
            let Op::Binding { name, .. } = binding.op else {
                return err(line, "expected a checked local binding");
            };
            let annotation = self.local(binding, line)?;
            names.push(name.clone());
            let mut init = match binding.children.as_slice() {
                [] if matches!(annotation, Some(Ty::Optional(_))) => Expr {
                    kind: ExprKind::Undef,
                    line,
                },
                [value] => {
                    if let (Op::Call(0), [callee]) = (value.op, value.children.as_slice())
                        && let Some((receiver, "pop")) = method(callee)
                    {
                        out.push(Stmt::Pop {
                            name: self.target(receiver, line)?,
                            bind: Some(name.clone()),
                            line,
                        });
                        continue;
                    }
                    self.expr(value)?
                }
                _ => return err(line, "expected a checked initializer"),
            };
            if let ExprKind::ArrayLit(values, ty @ None) = &mut init.kind
                && values.is_empty()
            {
                *ty = annotation.clone();
            }
            if let Some(ty) = annotation.filter(needs_ascription) {
                init = Expr {
                    kind: ExprKind::Ascribe(Box::new(init), ty),
                    line,
                };
            }
            out.push(Stmt::Let {
                name: name.clone(),
                init,
                line,
            });
        }
        Ok(names)
    }

    /// Effects are shared by expression statements and the two effectful
    /// positions of a for loop. Generated expressions inherit that line.
    fn effect(&self, expr: &Tree<'_>, line: Line) -> R<Stmt> {
        match (expr.op, expr.children.as_slice()) {
            (Op::Binary(op), [left, right]) => {
                let (target, index) = match (left.op, left.children.as_slice()) {
                    (Op::Name(..), []) => (left, None),
                    (Op::Index, [array, key]) => (array, Some(self.expr(key)?)),
                    _ => return err(line, "unsupported checked assignment target"),
                };
                let name = self.target(target, line)?;
                let mut value = self.expr(right)?;
                if op != "=" {
                    let operator = match op.as_str() {
                        "+=" => BinOp::Add,
                        "-=" => BinOp::Sub,
                        "*=" => BinOp::Mul,
                        "/=" => BinOp::Div,
                        "%=" if index.is_none() => BinOp::Rem,
                        _ => return err(line, "unsupported checked assignment"),
                    };
                    let mut current = var(&name, line);
                    if let Some(key) = &index {
                        current = Expr {
                            kind: ExprKind::Index(Box::new(current), Box::new(key.clone())),
                            line,
                        };
                    }
                    value = binary(operator, current, value, line);
                }
                Ok(match index {
                    Some(index) => Stmt::Store {
                        name,
                        index,
                        value,
                        line,
                    },
                    None => Stmt::Assign { name, value, line },
                })
            }
            (Op::Prefix(op) | Op::Postfix(op), [target]) => {
                let operator = match op.as_str() {
                    "++" => BinOp::Add,
                    "--" => BinOp::Sub,
                    _ => return err(line, "unsupported checked update"),
                };
                let name = self.target(target, line)?;
                let one = Expr {
                    kind: ExprKind::Num(1.0),
                    line,
                };
                let value = binary(operator, var(&name, line), one, line);
                Ok(Stmt::Assign { name, value, line })
            }
            (Op::Call(_), [callee, args @ ..]) => match (method(callee), args) {
                (Some((obj, "push")), [value]) => Ok(Stmt::Push {
                    name: self.target(obj, line)?,
                    value: self.expr(value)?,
                    line,
                }),
                (Some((obj, "pop")), []) => Ok(Stmt::Pop {
                    name: self.target(obj, line)?,
                    bind: None,
                    line,
                }),
                (Some((obj, "assert")), [arg]) if matches!(obj.op, Op::Name(n, _) if n == "console") =>
                {
                    self.builtin("console", expr.at, line)?;
                    Ok(Stmt::Assert {
                        cond: self.expr(arg)?,
                        line,
                    })
                }
                _ => err(line, "unsupported checked call statement"),
            },
            _ => err(line, "unsupported checked expression statement"),
        }
    }

    /// Evaluate the discriminant once. Adjacent empty labels share one
    /// condition, then wrap the arms around the optional default in reverse.
    fn switch(
        &self,
        stmt: &Tree<'_>,
        value: &Tree<'_>,
        cases: &[Tree<'_>],
        out: &mut Vec<Stmt>,
    ) -> R<()> {
        let line = self.line(stmt);
        let name = format!("#switch${}", stmt.at);
        out.push(Stmt::Let {
            name: name.clone(),
            init: self.expr(value)?,
            line,
        });
        let mut groups = Vec::new();
        let mut pending = None;
        for (i, case) in cases.iter().enumerate() {
            let last = i + 1 == cases.len();
            let stmts = match (case.op, case.children.as_slice()) {
                (Op::Case { test: true, .. }, [test, body @ ..]) => {
                    let eq = binary(
                        BinOp::Eq,
                        var(&name, line),
                        self.expr(test)?,
                        self.line(case),
                    );
                    pending = Some(match pending {
                        Some(previous) => binary(BinOp::Or, previous, eq, line),
                        None => eq,
                    });
                    if body.is_empty() && !last {
                        continue;
                    }
                    body
                }
                (Op::Case { test: false, .. }, body) if last && pending.is_none() => body,
                _ => return err(self.line(case), "unsupported checked switch clause"),
            };
            let mut body = self.sequence(stmts, true)?;
            if matches!(body.last(), Some(Stmt::Break { .. })) {
                body.pop();
            }
            groups.push((pending.take(), body));
        }
        let mut chain = Vec::new();
        for (test, body) in groups.into_iter().rev() {
            chain = match test {
                Some(cond) => vec![Stmt::If {
                    cond,
                    then: body,
                    els: chain,
                    line,
                }],
                None => body,
            };
        }
        out.extend(chain);
        out.push(Stmt::EndScope(vec![name]));
        Ok(())
    }
}
