//! Lower the runtime tree produced by tsc-rs. Signature identity, source
//! scopes and loop predicates have already been checked. Neither the
//! expression nor statement pass below takes an oxc syntax node as input.

use super::*;
use shakeits_body::{Body as Runtime, Op, Step};

mod expr;
mod stmt;

struct Tree<'a> {
    at: u32,
    op: &'a Op,
    children: Vec<Tree<'a>>,
}

impl<'a> Tree<'a> {
    // Read the prefix sequence backwards. Each operand is already on the
    // stack when its parent is reached. Do not allocate from untrusted
    // counts or recurse through an unchecked sequence.
    fn read(steps: &'a [Step]) -> Option<Tree<'a>> {
        let mut stack: Vec<(Self, u32)> = Vec::new();
        for step in steps.iter().rev() {
            let count = arity(&step.op)?;
            if count > stack.len() {
                return None;
            }
            let mut children = Vec::with_capacity(count);
            let mut depth = 1;
            for _ in 0..count {
                let (child, height) = stack.pop()?;
                depth = depth.max(height + 1);
                if depth > 128 {
                    return None;
                }
                children.push(child);
            }
            stack.push((
                Tree {
                    at: step.at,
                    op: &step.op,
                    children,
                },
                depth,
            ));
        }
        if stack.len() != 1 {
            return None;
        }
        Some(stack.pop()?.0)
    }
}

fn arity(op: &Op) -> Option<usize> {
    use Op::*;
    Some(match op {
        Empty | Break | Continue | Name(..) | This | Null | Bool(_) | Number(_) | String(_) => 0,
        Eval | Property(_) | Member(..) | Paren | NonNull | Prefix(_) | Postfix(_) => 1,
        While | Index | Binary(_) | Arrow => 2,
        Conditional => 3,
        Return(has_value)
        | Binding {
            init: has_value, ..
        } => usize::from(*has_value),
        If(has_else) => 2 + usize::from(*has_else),
        For { init, test, update } => {
            1 + usize::from(*init) + usize::from(*test) + usize::from(*update)
        }
        Block(n) | Array(n) | Object(n) | Vars { count: n, .. } => *n,
        Switch(n) | Call(n) | New(n) => n.checked_add(1)?,
        Case { test, count } => count.checked_add(usize::from(*test))?,
        Template(chunks) => chunks.len().checked_sub(1)?,
    })
}

pub(super) fn lower(
    input: &Lower<'_, '_, '_>,
    body: &Runtime,
    site: &Site<'_>,
    line: Line,
) -> R<Vec<Stmt>> {
    let Runtime::Parsed(steps) = body else {
        return err(line, "unsupported compiler body");
    };
    let Some(root) = Tree::read(steps) else {
        return err(line, "invalid compiler body structure");
    };
    let code = Checked { input }.statements(&root, site, line)?;
    if !input.annotations.borrow().is_empty() {
        return err(line, "missing loop in compiler body");
    }
    Ok(code)
}

struct Checked<'a, 'l, 'c, 't> {
    input: &'a Lower<'l, 'c, 't>,
}

impl Checked<'_, '_, '_, '_> {
    fn line(&self, node: &Tree<'_>) -> Line {
        self.input.lines.line(node.at)
    }

    fn builtin(&self, name: &str, at: u32, line: Line) -> R<()> {
        self.input.builtin(name, at, line)
    }

    fn reference(&self, node: &Tree<'_>) -> R<ExprKind> {
        let line = self.line(node);
        let (Op::Name(name, end), Origin::Body(span), Some((refs, literals))) =
            (node.op, &self.input.origin, &self.input.types.references)
        else {
            return err(line, "missing compiler binding for value reference");
        };
        refs.resolve(
            (name, Span::new(node.at, *end)),
            *span,
            &self.input.types.names,
            literals,
            line,
        )
    }

    fn target(&self, node: &Tree<'_>, line: Line) -> R<String> {
        match self.reference(node)? {
            ExprKind::Var(name) => Ok(name),
            _ => err(line, "expected a local mutation target in compiler body"),
        }
    }

    fn local(&self, node: &Tree<'_>, line: Line) -> R<Option<Ty>> {
        let Op::Binding { name, end, .. } = node.op else {
            return err(line, "expected local binding in compiler body");
        };
        let Some(local) = self.input.types.locals.and_then(|ls| ls.get(&node.at)) else {
            return err(line, format!("missing checked local variable `{name}`"));
        };
        if local.binding.name != *name || local.binding.span != (node.at..*end) {
            return err(
                line,
                format!("checked local variable does not match `{name}`"),
            );
        }
        if !local.annotated {
            return Ok(None);
        }
        match &local.binding.ty {
            Some(ty) => Ok(Some(ty.clone())),
            None => err(
                line,
                format!("unsupported compiler type for local variable `{name}`"),
            ),
        }
    }

    fn loop_clauses(&self, at: u32, line: Line) -> R<LoopAnnotations> {
        self.input
            .annotations
            .borrow_mut()
            .remove(&at)
            .ok_or_else(|| LowerError {
                line,
                message: "unexpected loop in compiler body".into(),
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_prefix_operands_in_source_order() {
        let ops = [
            Op::Binary("-".into()),
            Op::Number(4_f64.to_bits()),
            Op::Number(0),
        ];
        let steps = ops
            .into_iter()
            .enumerate()
            .map(|(i, op)| Step { at: i as u32, op })
            .collect::<Vec<_>>();
        let expr = Tree::read(&steps).unwrap();
        assert_eq!(expr.children[0].op, &Op::Number(4_f64.to_bits()));
        assert_eq!(expr.children[1].op, &Op::Number(0));
        assert!(Tree::read(&steps[..2]).is_none());
        assert!(Tree::read(&steps[1..]).is_none());
    }

    #[test]
    fn malformed_counts_and_deep_trees_fail_before_lowering() {
        for op in [
            Op::Template(vec![]),
            Op::Call(usize::MAX),
            Op::Block(usize::MAX),
            Op::Switch(usize::MAX),
            Op::Case {
                test: true,
                count: usize::MAX,
            },
        ] {
            assert!(Tree::read(&[Step { at: 0, op }]).is_none());
        }
        let mut steps = vec![
            Step {
                at: 0,
                op: Op::Paren
            };
            128
        ];
        steps.push(Step {
            at: 128,
            op: Op::Null,
        });
        assert!(Tree::read(&steps[1..]).is_some());
        assert!(Tree::read(&steps).is_none());
    }

    #[test]
    fn ir_equivalence_preserves_signed_zero_and_nan() {
        let num = |n| Expr {
            line: 1,
            kind: ExprKind::Num(n),
        };
        assert_ne!(num(-0.0), num(0.0));
        assert_eq!(num(f64::NAN), num(f64::NAN));
    }
}
