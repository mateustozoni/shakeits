//! Lower expression nodes from the compiler's runtime tree. This pass runs
//! before the proof engine, independently of the source parser's lowering.

use super::*;

impl Checked<'_, '_, '_, '_> {
    pub(super) fn expr(&self, node: &Tree<'_>) -> R<Expr> {
        let line = self.line(node);
        let kind = match (node.op, node.children.as_slice()) {
            (Op::Number(bits), []) => ExprKind::Num(f64::from_bits(*bits)),
            (Op::String(text), []) => ExprKind::Str(text.clone()),
            (Op::Bool(value), []) => ExprKind::Bool(*value),
            (Op::Null, []) => ExprKind::Null,
            (Op::Name(name, _), []) => {
                let value = match name.as_str() {
                    "undefined" => ExprKind::Undef,
                    "NaN" => ExprKind::Num(f64::NAN),
                    "Infinity" => ExprKind::Num(f64::INFINITY),
                    _ => {
                        return Ok(Expr {
                            kind: self.reference(node)?,
                            line,
                        });
                    }
                };
                self.builtin(name, node.at, line)?;
                value
            }
            (Op::This, []) => match self.input.this {
                ThisMode::Param => ExprKind::Var("this".into()),
                ThisMode::Result => ExprKind::Result,
                ThisMode::Off => return err(line, "unexpected this outside an instance"),
            },
            (Op::Template(chunks), parts) => return self.template(chunks, parts, line),
            (Op::Array(_), elements) => ExprKind::ArrayLit(self.expr_list(elements)?, None),
            (Op::Object(_), properties) => self.object(properties, line)?,
            (Op::Paren, [inner]) => return self.expr(inner),
            (Op::NonNull, [inner]) if matches!(inner.op, Op::Index) => return self.expr(inner),
            (Op::Member(..), [_]) => return self.members(node),
            (Op::Index, [base, index]) => {
                ExprKind::Index(self.boxed_expr(base)?, self.boxed_expr(index)?)
            }
            (Op::Prefix(op), [arg]) => {
                let operator = match op.as_str() {
                    "!" => UnOp::Not,
                    "-" => UnOp::Neg,
                    _ => return err(line, "unsupported prefix operator in compiler expression"),
                };
                ExprKind::Unary(operator, self.boxed_expr(arg)?)
            }
            (Op::Binary(op), [left, right]) => self.binary(op, left, right, line)?,
            (Op::Conditional, [test, yes, no]) => ExprKind::Cond(
                self.boxed_expr(test)?,
                self.boxed_expr(yes)?,
                self.boxed_expr(no)?,
            ),
            (Op::Call(_), [callee, args @ ..]) => self.call(callee, args, node.at, line)?,
            _ => return err(line, "unsupported compiler expression"),
        };
        Ok(Expr { kind, line })
    }

    fn boxed_expr(&self, node: &Tree<'_>) -> R<Box<Expr>> {
        self.expr(node).map(Box::new)
    }

    fn expr_list(&self, nodes: &[Tree<'_>]) -> R<Vec<Expr>> {
        nodes.iter().map(|n| self.expr(n)).collect()
    }

    fn object(&self, properties: &[Tree<'_>], line: Line) -> R<ExprKind> {
        let mut fields = Vec::with_capacity(properties.len());
        for prop in properties {
            let (Op::Property(name), [value]) = (prop.op, prop.children.as_slice()) else {
                return err(line, "expected a named property in the compiler object");
            };
            if fields.iter().any(|(key, _)| key == name) {
                return err(line, format!("duplicate field `{name}`"));
            }
            fields.push((name.clone(), self.expr(value)?));
        }
        Ok(ExprKind::Object(fields))
    }

    // Even a template starting with a substitution needs an initial string.
    // Subsequent empty chunks contribute no addition. Each conversion keeps
    // the line of the interpolated expression rather than the template.
    fn template(&self, chunks: &[Vec<u16>], parts: &[Tree<'_>], line: Line) -> R<Expr> {
        let Some((first, tails)) = chunks.split_first() else {
            return err(line, "missing template text");
        };
        if parts.len() != tails.len() {
            return err(line, "template substitutions do not match its chunks");
        }
        let literal = |text: &[u16]| Expr {
            kind: ExprKind::Str(text.to_vec()),
            line,
        };
        let add = |a, b| Expr {
            kind: ExprKind::Binary(BinOp::Add, Box::new(a), Box::new(b)),
            line,
        };
        let mut value = literal(first);
        for (part, tail) in parts.iter().zip(tails) {
            let part = self.expr(part)?;
            let text = Expr {
                line: part.line,
                kind: ExprKind::Method(Box::new(part), "$toString".into(), vec![]),
            };
            value = add(value, text);
            if !tail.is_empty() {
                value = add(value, literal(tail));
            }
        }
        Ok(value)
    }

    // A short circuit applies to every following link of the same chain,
    // including ordinary fields. A Paren terminates this scan.
    fn members(&self, node: &Tree<'_>) -> R<Expr> {
        let mut base = node;
        let mut links = Vec::new();
        while let Op::Member(name, optional) = base.op {
            let [object] = base.children.as_slice() else {
                return err(self.line(base), "missing field receiver");
            };
            links.push((name, *optional, self.line(base)));
            base = object;
        }
        let mut value = self.expr(base)?;
        let optional = links.iter().any(|(_, flag, _)| *flag);
        let links = links.into_iter().rev();
        if optional {
            let chain = links.map(|(name, flag, _)| (name.clone(), flag)).collect();
            return Ok(Expr {
                kind: ExprKind::OptField(Box::new(value), chain),
                line: self.line(node),
            });
        }
        for (name, _, line) in links {
            let kind = if name == "length" {
                ExprKind::Length(Box::new(value))
            } else {
                ExprKind::Field(Box::new(value), name.clone())
            };
            value = Expr { kind, line };
        }
        Ok(value)
    }

    fn binary(&self, op: &str, left: &Tree<'_>, right: &Tree<'_>, line: Line) -> R<ExprKind> {
        let comparison = |kind| {
            if matches!(op, "!=" | "!==") {
                ExprKind::Unary(UnOp::Not, Box::new(Expr { kind, line }))
            } else {
                kind
            }
        };
        if matches!(op, "==" | "!=") {
            let absent = |node: &Tree<'_>| {
                matches!(node.op, Op::Null) || matches!(node.op, Op::Name(n, _) if n == "undefined")
            };
            if !absent(left) && !absent(right) {
                return err(line, "loose equality requires null or undefined");
            }
            // Resolve both sides, including a potentially shadowed undefined.
            let a = self.boxed_expr(left)?;
            let b = self.boxed_expr(right)?;
            let tested = if absent(left) { b } else { a };
            return Ok(comparison(ExprKind::Unary(UnOp::IsNullish, tested)));
        }
        if matches!(op, "===" | "!==") {
            for (test, literal) in [(left, right), (right, left)] {
                if let (Op::Prefix(prefix), [value], Op::String(tag)) =
                    (test.op, test.children.as_slice(), literal.op)
                    && prefix == "typeof"
                {
                    return Ok(comparison(ExprKind::TypeIs(
                        self.boxed_expr(value)?,
                        String::from_utf16_lossy(tag),
                    )));
                }
            }
        }
        let operator = match op {
            "+" => BinOp::Add,
            "-" => BinOp::Sub,
            "*" => BinOp::Mul,
            "/" => BinOp::Div,
            "%" => BinOp::Rem,
            "===" => BinOp::Eq,
            "!==" => BinOp::Ne,
            "<" => BinOp::Lt,
            "<=" => BinOp::Le,
            ">" => BinOp::Gt,
            ">=" => BinOp::Ge,
            "&&" => BinOp::And,
            "||" => BinOp::Or,
            "??" => {
                return Ok(ExprKind::Coalesce(
                    self.boxed_expr(left)?,
                    self.boxed_expr(right)?,
                ));
            }
            _ => return err(line, format!("unsupported compiler binary operator `{op}`")),
        };
        Ok(ExprKind::Binary(
            operator,
            self.boxed_expr(left)?,
            self.boxed_expr(right)?,
        ))
    }

    fn call(&self, callee: &Tree<'_>, args: &[Tree<'_>], at: u32, line: Line) -> R<ExprKind> {
        match (callee.op, callee.children.as_slice()) {
            (Op::Name(name, _), []) => match (name.as_str(), args) {
                ("forall" | "exists", _) => {
                    self.builtin(name, callee.at, line)?;
                    self.quantifier(name == "forall", args, line)
                }
                ("implies", [a, b]) => {
                    self.builtin(name, callee.at, line)?;
                    Ok(ExprKind::Binary(
                        BinOp::Implies,
                        self.boxed_expr(a)?,
                        self.boxed_expr(b)?,
                    ))
                }
                ("implies", _) => err(line, "implies takes two arguments"),
                ("String" | "isAscii", [arg]) => {
                    self.builtin(name, callee.at, line)?;
                    let method = if name == "String" {
                        "$toString"
                    } else {
                        "$isAscii"
                    };
                    Ok(ExprKind::Method(
                        self.boxed_expr(arg)?,
                        method.into(),
                        vec![],
                    ))
                }
                _ => Ok(ExprKind::Call(name.clone(), self.expr_list(args)?)),
            },
            (Op::Member(name, false), [receiver]) => self.method(receiver, name, args, at, line),
            _ => err(line, "unsupported compiler call target"),
        }
    }

    fn quantifier(&self, forall: bool, args: &[Tree<'_>], line: Line) -> R<ExprKind> {
        let [lo, hi, callback] = args else {
            return err(line, "expected two bounds and a quantifier callback");
        };
        let (Op::Arrow, [binder, body]) = (callback.op, callback.children.as_slice()) else {
            return err(line, "expected an expression-bodied quantifier callback");
        };
        let Op::Name(var, _) = binder.op else {
            return err(line, "expected a quantifier variable");
        };
        if var == "result" || builtin_value(var) {
            return err(line, format!("reserved quantifier variable `{var}`"));
        }
        Ok(ExprKind::Quant {
            forall,
            var: var.clone(),
            lo: self.boxed_expr(lo)?,
            hi: self.boxed_expr(hi)?,
            body: self.boxed_expr(body)?,
        })
    }

    fn method(
        &self,
        receiver: &Tree<'_>,
        name: &str,
        args: &[Tree<'_>],
        at: u32,
        line: Line,
    ) -> R<ExprKind> {
        match receiver.op {
            Op::This => return err(line, "method calls on this are unsupported"),
            Op::New(1) | Op::Call(1) if name == "fill" => {
                let ([ctor, len], [value]) = (receiver.children.as_slice(), args) else {
                    return err(line, "expected a length and a fill value");
                };
                if !matches!(ctor.op, Op::Name(id, _) if id == "Array") {
                    return err(line, "expected an array constructor before fill");
                }
                self.builtin("Array", at, line)?;
                return Ok(ExprKind::ArrayFill(
                    self.boxed_expr(len)?,
                    self.boxed_expr(value)?,
                ));
            }
            Op::Name(id, _) if id == "Math" => {
                self.builtin(id, at, line)?;
                let f = match (name, args.len()) {
                    ("abs", 1) => MathFn::Abs,
                    ("min", 2..) => MathFn::Min,
                    ("max", 2..) => MathFn::Max,
                    ("floor", 1) => MathFn::Floor,
                    ("ceil", 1) => MathFn::Ceil,
                    ("trunc", 1) => MathFn::Trunc,
                    _ => {
                        return err(
                            line,
                            format!("unsupported Math.{name} call or argument count"),
                        );
                    }
                };
                return Ok(ExprKind::Math(f, self.expr_list(args)?));
            }
            Op::Name(id, _)
                if id == "Number" && matches!(name, "isInteger" | "isNaN" | "isFinite") =>
            {
                self.builtin(id, at, line)?;
                let [arg] = args else {
                    return err(line, format!("Number.{name} takes one argument"));
                };
                let arg = self.boxed_expr(arg)?;
                return Ok(match name {
                    "isInteger" => ExprKind::IsInteger(arg),
                    "isNaN" => ExprKind::IsNaN(arg),
                    _ => ExprKind::IsFinite(arg),
                });
            }
            _ => {}
        }
        let valid = match name {
            "charAt" | "startsWith" | "endsWith" | "includes" | "indexOf" | "lastIndexOf"
            | "at" | "repeat" => args.len() == 1,
            "slice" => args.len() <= 2,
            "substring" | "padStart" | "padEnd" => matches!(args.len(), 1..=2),
            "replace" | "replaceAll" => args.len() == 2,
            "trim" | "trimStart" | "trimEnd" | "toUpperCase" | "toLowerCase" => args.is_empty(),
            "split" => args.len() <= 1,
            _ => false,
        };
        if !valid {
            return err(
                line,
                format!("unsupported compiler method `{name}` or argument count"),
            );
        }
        Ok(ExprKind::Method(
            self.boxed_expr(receiver)?,
            name.into(),
            self.expr_list(args)?,
        ))
    }
}
