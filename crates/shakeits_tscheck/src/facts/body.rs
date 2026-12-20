//! Project the checked compiler's runtime syntax onto the shared prefix format.
//! Pick children explicitly: compiler visits also include types and tokens.

use super::{string_units, utf8};
use shakeits_body::{Body, Op, Step};
use ts_goport::frontend::prelude::{
    GoOffsets, Node, SyntaxKind as K, get_token_pos_of_node, has_async_modifier,
    is_assignment_operator, is_var_const, is_var_let, skip_parentheses, token_to_string,
};
use ts_goport::jsnum;

pub(super) fn read(file: Node, body: Node, offsets: &GoOffsets) -> Body {
    walk(file, body, offsets).map_or(Body::Unsupported, Body::Parsed)
}

fn walk(file: Node, body: Node, offsets: &GoOffsets) -> Option<Vec<Step>> {
    let mut steps = Vec::new();
    let mut children = Vec::new();
    let mut stack = vec![(body, 1)];
    while let Some((mut node, depth)) = stack.pop() {
        // Count runtime steps, including the root, just like the proof parser.
        if depth > 128 || node.is_nil() {
            return None;
        }
        if node.kind() == K::VariableStatement {
            // A for-loop initializer already has the declaration-list shape.
            node = node.declaration_list();
        }
        let pos = get_token_pos_of_node(node, file, false);
        let at = u32::try_from(offsets.go_offset(pos)).ok()?;
        let op = step(node, offsets, &mut children)?;
        steps.push(Step { at, op });
        stack.extend(children.drain(..).rev().map(|child| (child, depth + 1)));
    }
    Some(steps)
}

fn operator(kind: K) -> Option<String> {
    let token = token_to_string(kind);
    (!token.is_empty()).then(|| token.to_owned())
}

/// The proof parser removes parentheses immediately around an assignment
/// target. Parentheses inside its receiver or index still matter.
fn target(node: Node) -> Option<Node> {
    let node = skip_parentheses(node);
    matches!(
        node.kind(),
        K::Identifier
            | K::PropertyAccessExpression
            | K::ElementAccessExpression
            | K::NonNullExpression
    )
    .then_some(node)
}

fn step(node: Node, offsets: &GoOffsets, children: &mut Vec<Node>) -> Option<Op> {
    let kind = node.kind();
    Some(match kind {
        K::Block => {
            children.extend(node.statements());
            Op::Block(children.len())
        }
        K::EmptyStatement => Op::Empty,
        K::ExpressionStatement => {
            children.push(node.expression());
            Op::Eval
        }
        K::ReturnStatement => {
            let value = node.expression();
            if value.is_some() {
                children.push(value);
            }
            Op::Return(value.is_some())
        }
        K::IfStatement => {
            children.extend([node.expression(), node.then_statement()]);
            let other = node.else_statement();
            if other.is_some() {
                children.push(other);
            }
            Op::If(other.is_some())
        }
        K::WhileStatement => {
            children.extend([node.expression(), node.statement()]);
            Op::While
        }
        K::ForStatement => {
            let init = node.initializer();
            let test = node.condition();
            let update = node.incrementor();
            children.extend([init, test, update].into_iter().filter(|n| n.is_some()));
            children.push(node.statement());
            Op::For {
                init: init.is_some(),
                test: test.is_some(),
                update: update.is_some(),
            }
        }
        K::BreakStatement if node.label().is_nil() => Op::Break,
        K::ContinueStatement if node.label().is_nil() => Op::Continue,
        K::SwitchStatement => {
            let cases = node.case_block().clauses().nodes();
            children.push(node.expression());
            children.extend(cases);
            Op::Switch(cases.len())
        }
        K::CaseClause | K::DefaultClause => {
            let test = kind == K::CaseClause;
            if test {
                children.push(node.expression());
            }
            let statements = node.statements();
            children.extend(statements);
            Op::Case {
                test,
                count: statements.len(),
            }
        }
        K::VariableDeclarationList if is_var_const(node) || is_var_let(node) => {
            children.extend(node.declarations().nodes());
            Op::Vars {
                constant: is_var_const(node),
                count: children.len(),
            }
        }
        K::VariableDeclaration if node.name().kind() == K::Identifier => {
            let name = node.name();
            let init = node.initializer();
            if init.is_some() {
                children.push(init);
            }
            Op::Binding {
                name: utf8(name.text()),
                end: u32::try_from(offsets.go_offset(name.end())).ok()?,
                init: init.is_some(),
            }
        }
        K::Identifier => Op::Name(
            utf8(node.text()),
            u32::try_from(offsets.go_offset(node.end())).ok()?,
        ),
        K::ThisKeyword => Op::This,
        K::NullKeyword => Op::Null,
        K::TrueKeyword | K::FalseKeyword => Op::Bool(kind == K::TrueKeyword),
        K::NumericLiteral => {
            // Use the same normalized token and JS number conversion as the
            // checker. Unary minus, including -0, is a separate prefix step.
            let value = jsnum::from_string(node.text()).value();
            if value.is_nan() {
                return None;
            }
            Op::Number(value.to_bits())
        }
        K::StringLiteral => Op::String(string_units(node.text())?),
        K::NoSubstitutionTemplateLiteral => Op::Template(vec![string_units(node.text())?]),
        K::TemplateExpression => {
            let mut chunks = vec![string_units(node.head().text())?];
            for span in node.template_spans().nodes() {
                children.push(span.expression());
                chunks.push(string_units(span.literal().text())?);
            }
            Op::Template(chunks)
        }
        K::ArrayLiteralExpression => {
            children.extend(node.elements());
            Op::Array(children.len())
        }
        K::ObjectLiteralExpression => {
            children.extend(node.properties());
            Op::Object(children.len())
        }
        K::PropertyAssignment if node.name().kind() == K::Identifier => {
            children.push(node.initializer());
            Op::Property(utf8(node.name().text()))
        }
        K::ShorthandPropertyAssignment if node.object_assignment_initializer().is_nil() => {
            children.push(node.name());
            Op::Property(utf8(node.name().text()))
        }
        K::PropertyAccessExpression if node.name().kind() == K::Identifier => {
            children.push(node.expression());
            Op::Member(
                utf8(node.name().text()),
                node.question_dot_token().is_some(),
            )
        }
        K::ElementAccessExpression if node.question_dot_token().is_nil() => {
            children.extend([node.expression(), node.argument_expression()]);
            Op::Index
        }
        K::CallExpression | K::NewExpression if node.question_dot_token().is_nil() => {
            let args = node.arguments();
            children.push(node.expression());
            children.extend(args);
            if kind == K::NewExpression {
                Op::New(args.len())
            } else {
                Op::Call(args.len())
            }
        }
        K::ParenthesizedExpression | K::NonNullExpression => {
            children.push(node.expression());
            if kind == K::ParenthesizedExpression {
                Op::Paren
            } else {
                Op::NonNull
            }
        }
        K::TypeOfExpression | K::VoidExpression | K::DeleteExpression => {
            children.push(node.expression());
            let token = match kind {
                K::TypeOfExpression => K::TypeOfKeyword,
                K::VoidExpression => K::VoidKeyword,
                _ => K::DeleteKeyword,
            };
            Op::Prefix(operator(token)?)
        }
        K::PrefixUnaryExpression | K::PostfixUnaryExpression => {
            let op = node.operator();
            let arg = node.operand();
            children.push(if matches!(op, K::PlusPlusToken | K::MinusMinusToken) {
                target(arg)?
            } else {
                arg
            });
            if kind == K::PrefixUnaryExpression {
                Op::Prefix(operator(op)?)
            } else {
                Op::Postfix(operator(op)?)
            }
        }
        K::BinaryExpression => {
            let op = node.operator_token().kind();
            if op == K::CommaToken {
                return None;
            }
            let left = if is_assignment_operator(op) {
                target(node.left())?
            } else {
                node.left()
            };
            children.extend([left, node.right()]);
            Op::Binary(operator(op)?)
        }
        K::ConditionalExpression => {
            children.extend([node.condition(), node.when_true(), node.when_false()]);
            Op::Conditional
        }
        K::ArrowFunction if !has_async_modifier(node) && node.body().kind() != K::Block => {
            let params = node.parameters();
            if params.len() != 1 {
                return None;
            }
            let p = params.get(0);
            if p.name().kind() != K::Identifier
                || p.dot_dot_dot_token().is_some()
                || p.initializer().is_some()
            {
                return None;
            }
            children.extend([p.name(), node.body()]);
            Op::Arrow
        }
        _ => return None,
    })
}
