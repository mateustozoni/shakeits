//! Project the original oxc function body before any proof-specific rewrites.
//! Keep every runtime child, including assignment targets and directives.
//! If a node has no faithful representation, discard the whole projection.

use crate::sites;
use oxc_ast::ast::{self, BindingPattern, Expression as Expr, Statement as Stmt};
use oxc_span::GetSpan;
use shakeits_body::{Body, Op, Step};

pub(crate) fn project(body: &sites::Body<'_>) -> Body {
    let mut steps = Vec::new();
    let mut root = Level {
        steps: &mut steps,
        depth: 0,
    };
    let done = match body {
        sites::Body::Ambient => None,
        sites::Body::Block(b) => root.function_body(b),
        sites::Body::Expression(e) => root.expr(e),
    };
    match done {
        Some(()) => Body::Parsed(steps),
        None => Body::Unsupported,
    }
}

// The depth counts emitted nodes, including the root, not parser-specific
// wrappers (e.g. ChainExpression). Siblings share a level and a prefix list.
struct Level<'a> {
    steps: &'a mut Vec<Step>,
    depth: u32,
}

impl Level<'_> {
    fn node(&mut self, at: u32, op: Op) -> Option<Level<'_>> {
        if self.depth >= 128 {
            return None;
        }
        self.steps.push(Step { at, op });
        Some(Level {
            steps: self.steps,
            depth: self.depth + 1,
        })
    }

    fn leaf(&mut self, at: u32, op: Op) -> Option<()> {
        self.node(at, op)?;
        Some(())
    }

    fn function_body(&mut self, b: &ast::FunctionBody<'_>) -> Option<()> {
        let mut block = self.node(
            b.span.start,
            Op::Block(b.directives.len() + b.statements.len()),
        )?;
        // oxc separates a directive prologue from ordinary statements.
        for d in &b.directives {
            let s = &d.expression;
            block
                .node(d.span.start, Op::Eval)?
                .leaf(s.span.start, Op::String(s.value.encode_utf16().collect()))?;
        }
        block.stmts(&b.statements)
    }

    fn stmts(&mut self, statements: &[Stmt<'_>]) -> Option<()> {
        statements.iter().try_for_each(|s| self.stmt(s))
    }

    fn stmt(&mut self, s: &Stmt<'_>) -> Option<()> {
        let at = s.span().start;
        match s {
            Stmt::BlockStatement(b) => self.node(at, Op::Block(b.body.len()))?.stmts(&b.body),
            Stmt::EmptyStatement(_) => self.leaf(at, Op::Empty),
            Stmt::ExpressionStatement(e) => self.node(at, Op::Eval)?.expr(&e.expression),
            Stmt::VariableDeclaration(v) => self.vars(v),
            Stmt::ReturnStatement(r) => self
                .node(at, Op::Return(r.argument.is_some()))?
                .optional(&r.argument),
            Stmt::IfStatement(i) => {
                let mut child = self.node(at, Op::If(i.alternate.is_some()))?;
                child.expr(&i.test)?;
                child.stmt(&i.consequent)?;
                if let Some(other) = &i.alternate {
                    child.stmt(other)?;
                }
                Some(())
            }
            Stmt::WhileStatement(w) => {
                let mut child = self.node(at, Op::While)?;
                child.expr(&w.test)?;
                child.stmt(&w.body)
            }
            Stmt::ForStatement(f) => {
                let mut child = self.node(
                    at,
                    Op::For {
                        init: f.init.is_some(),
                        test: f.test.is_some(),
                        update: f.update.is_some(),
                    },
                )?;
                match &f.init {
                    Some(ast::ForStatementInit::VariableDeclaration(v)) => child.vars(v)?,
                    Some(init) => child.expr(init.as_expression()?)?,
                    None => {}
                }
                child.optional(&f.test)?;
                child.optional(&f.update)?;
                child.stmt(&f.body)
            }
            Stmt::BreakStatement(b) if b.label.is_none() => self.leaf(at, Op::Break),
            Stmt::ContinueStatement(c) if c.label.is_none() => self.leaf(at, Op::Continue),
            Stmt::SwitchStatement(s) => {
                let mut child = self.node(at, Op::Switch(s.cases.len()))?;
                child.expr(&s.discriminant)?;
                for c in &s.cases {
                    let mut case = child.node(
                        c.span.start,
                        Op::Case {
                            test: c.test.is_some(),
                            count: c.consequent.len(),
                        },
                    )?;
                    case.optional(&c.test)?;
                    case.stmts(&c.consequent)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    fn vars(&mut self, v: &ast::VariableDeclaration<'_>) -> Option<()> {
        let constant = match v.kind {
            ast::VariableDeclarationKind::Let => false,
            ast::VariableDeclarationKind::Const => true,
            _ => return None,
        };
        if v.declare {
            return None;
        }
        let mut vars = self.node(
            v.span.start,
            Op::Vars {
                constant,
                count: v.declarations.len(),
            },
        )?;
        for d in &v.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else {
                return None;
            };
            let binding = Op::Binding {
                name: id.name.to_string(),
                end: id.span.end,
                init: d.init.is_some(),
            };
            vars.node(id.span.start, binding)?.optional(&d.init)?;
        }
        Some(())
    }

    fn optional(&mut self, e: &Option<Expr<'_>>) -> Option<()> {
        if let Some(e) = e {
            self.expr(e)?;
        }
        Some(())
    }

    fn member(&mut self, m: &ast::MemberExpression<'_>) -> Option<()> {
        match m {
            ast::MemberExpression::StaticMemberExpression(m) => {
                let op = Op::Member(m.property.name.to_string(), m.optional);
                self.node(m.span.start, op)?.expr(&m.object)
            }
            ast::MemberExpression::ComputedMemberExpression(m) if !m.optional => {
                let mut child = self.node(m.span.start, Op::Index)?;
                child.expr(&m.object)?;
                child.expr(&m.expression)
            }
            _ => None,
        }
    }

    fn name(&mut self, id: &ast::IdentifierReference<'_>) -> Option<()> {
        self.leaf(id.span.start, Op::Name(id.name.to_string(), id.span.end))
    }

    fn target(&mut self, lhs: &ast::SimpleAssignmentTarget<'_>) -> Option<()> {
        // oxc removes parentheses enclosing the entire target during parsing.
        match lhs {
            ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => self.name(id),
            ast::SimpleAssignmentTarget::TSNonNullExpression(n) => {
                self.node(n.span.start, Op::NonNull)?.expr(&n.expression)
            }
            _ => self.member(lhs.as_member_expression()?),
        }
    }

    fn arguments(&mut self, callee: &Expr<'_>, args: &[ast::Argument<'_>]) -> Option<()> {
        self.expr(callee)?;
        args.iter().try_for_each(|a| self.expr(a.as_expression()?))
    }

    fn call(&mut self, c: &ast::CallExpression<'_>) -> Option<()> {
        if c.optional {
            return None;
        }
        self.node(c.span.start, Op::Call(c.arguments.len()))?
            .arguments(&c.callee, &c.arguments)
    }

    fn arrow(&mut self, f: &ast::ArrowFunctionExpression<'_>) -> Option<()> {
        let [p] = f.params.items.as_slice() else {
            return None;
        };
        if f.r#async
            || f.params.rest.is_some()
            || p.initializer.is_some()
            || !p.decorators.is_empty()
        {
            return None;
        }
        let BindingPattern::BindingIdentifier(id) = &p.pattern else {
            return None;
        };
        let mut child = self.node(f.span.start, Op::Arrow)?;
        child.leaf(id.span.start, Op::Name(id.name.to_string(), id.span.end))?;
        child.expr(f.body.as_expression()?)
    }

    fn object(&mut self, o: &ast::ObjectExpression<'_>) -> Option<()> {
        let mut child = self.node(o.span.start, Op::Object(o.properties.len()))?;
        for prop in &o.properties {
            let ast::ObjectPropertyKind::ObjectProperty(p) = prop else {
                return None;
            };
            let ast::PropertyKey::StaticIdentifier(key) = &p.key else {
                return None;
            };
            if p.kind != ast::PropertyKind::Init || p.method || p.computed {
                return None;
            }
            // A shorthand property has a real identifier value at the key.
            child
                .node(key.span.start, Op::Property(key.name.to_string()))?
                .expr(&p.value)?;
        }
        Some(())
    }

    fn template(&mut self, t: &ast::TemplateLiteral<'_>) -> Option<()> {
        let chunks = t
            .quasis
            .iter()
            .map(|q| Some(q.value.cooked.as_ref()?.encode_utf16().collect()))
            .collect::<Option<Vec<_>>>()?;
        let mut child = self.node(t.span.start, Op::Template(chunks))?;
        t.expressions.iter().try_for_each(|e| child.expr(e))
    }

    fn binary(&mut self, at: u32, op: &str, left: &Expr<'_>, right: &Expr<'_>) -> Option<()> {
        let mut child = self.node(at, Op::Binary(op.into()))?;
        child.expr(left)?;
        child.expr(right)
    }

    fn expr(&mut self, e: &Expr<'_>) -> Option<()> {
        let at = e.span().start;
        match e {
            Expr::Identifier(id) => self.name(id),
            Expr::ThisExpression(_) => self.leaf(at, Op::This),
            Expr::NullLiteral(_) => self.leaf(at, Op::Null),
            Expr::BooleanLiteral(b) => self.leaf(at, Op::Bool(b.value)),
            Expr::NumericLiteral(n) => self.leaf(at, Op::Number(n.value.to_bits())),
            Expr::StringLiteral(s) => self.leaf(at, Op::String(s.value.encode_utf16().collect())),
            Expr::TemplateLiteral(t) => self.template(t),
            Expr::ArrayExpression(a) => {
                let mut child = self.node(at, Op::Array(a.elements.len()))?;
                a.elements
                    .iter()
                    .try_for_each(|item| child.expr(item.as_expression()?))
            }
            Expr::ObjectExpression(o) => self.object(o),
            Expr::ParenthesizedExpression(p) => self.node(at, Op::Paren)?.expr(&p.expression),
            Expr::TSNonNullExpression(n) => self.node(at, Op::NonNull)?.expr(&n.expression),
            Expr::CallExpression(c) => self.call(c),
            Expr::NewExpression(n) => self
                .node(at, Op::New(n.arguments.len()))?
                .arguments(&n.callee, &n.arguments),
            Expr::ArrowFunctionExpression(f) => self.arrow(f),
            Expr::ChainExpression(c) => match &c.expression {
                ast::ChainElement::CallExpression(call) => self.call(call),
                ast::ChainElement::TSNonNullExpression(n) => {
                    self.node(at, Op::NonNull)?.expr(&n.expression)
                }
                member => self.member(member.as_member_expression()?),
            },
            Expr::UnaryExpression(u) => self
                .node(at, Op::Prefix(u.operator.as_str().into()))?
                .expr(&u.argument),
            Expr::UpdateExpression(u) => {
                let op = u.operator.as_str().into();
                let update = if u.prefix {
                    Op::Prefix(op)
                } else {
                    Op::Postfix(op)
                };
                self.node(at, update)?.target(&u.argument)
            }
            Expr::BinaryExpression(b) => self.binary(at, b.operator.as_str(), &b.left, &b.right),
            Expr::LogicalExpression(b) => self.binary(at, b.operator.as_str(), &b.left, &b.right),
            Expr::AssignmentExpression(a) => {
                let mut child = self.node(at, Op::Binary(a.operator.as_str().into()))?;
                child.target(a.left.as_simple_assignment_target()?)?;
                child.expr(&a.right)
            }
            Expr::ConditionalExpression(c) => {
                let mut child = self.node(at, Op::Conditional)?;
                child.expr(&c.test)?;
                child.expr(&c.consequent)?;
                child.expr(&c.alternate)
            }
            _ => self.member(e.as_member_expression()?),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Op::*;
    use oxc_allocator::Allocator;
    use oxc_parser::Parser;
    use oxc_span::SourceType;

    fn parse(src: &str) -> Body {
        let alloc = Allocator::default();
        let parsed = Parser::new(&alloc, src, SourceType::ts()).parse();
        assert!(
            parsed.diagnostics.is_empty(),
            "{src}: {:?}",
            parsed.diagnostics
        );
        let f = crate::top_level_function(&parsed.program.body[0]).unwrap();
        project(&f.body)
    }

    fn steps(src: &str) -> Vec<(u32, Op)> {
        let Body::Parsed(steps) = parse(src) else {
            panic!("{src}")
        };
        steps.into_iter().map(|step| (step.at, step.op)).collect()
    }

    fn string(s: &str) -> Op {
        String(s.encode_utf16().collect())
    }

    #[test]
    fn byte_positions_exclude_trivia_and_types_but_include_directives() {
        let src = r#"function f() { "use strict"; /* 🦀 */ let \u0078: number = 1, y; return {x, y: this.y}; }"#;
        assert_eq!(
            steps(src),
            [
                (13, Block(3)),
                (15, Eval),
                (15, string("use strict")),
                (
                    40,
                    Vars {
                        constant: false,
                        count: 2
                    }
                ),
                (
                    44,
                    Binding {
                        name: "x".into(),
                        end: 50,
                        init: true
                    }
                ),
                (61, Number(1.0f64.to_bits())),
                (
                    64,
                    Binding {
                        name: "y".into(),
                        end: 65,
                        init: false
                    }
                ),
                (67, Return(true)),
                (74, Object(2)),
                (75, Property("x".into())),
                (75, Name("x".into(), 76)),
                (78, Property("y".into())),
                (81, Member("y".into(), false)),
                (81, This),
            ]
        );
    }

    #[test]
    fn optional_links_and_parentheses_are_distinct() {
        assert_eq!(
            steps("const f = () => (p?.a.b)?.c ?? xs[0]!"),
            [
                (16, Binary("??".into())),
                (16, Member("c".into(), true)),
                (16, Paren),
                (17, Member("b".into(), false)),
                (17, Member("a".into(), true)),
                (17, Name("p".into(), 18)),
                (31, NonNull),
                (31, Index),
                (31, Name("xs".into(), 33)),
                (34, Number(0)),
            ]
        );
    }

    #[test]
    fn assignment_targets_are_read_in_order() {
        assert_eq!(
            steps("function f(){(x)=1; ++(x); (a)[i] += x;}"),
            [
                (12, Block(3)),
                (13, Eval),
                (13, Binary("=".into())),
                (14, Name("x".into(), 15)),
                (17, Number(1.0f64.to_bits())),
                (20, Eval),
                (20, Prefix("++".into())),
                (23, Name("x".into(), 24)),
                (27, Eval),
                (27, Binary("+=".into())),
                (27, Index),
                (27, Paren),
                (28, Name("a".into(), 29)),
                (31, Name("i".into(), 32)),
                (37, Name("x".into(), 38)),
            ]
        );
    }

    #[test]
    fn loop_update_precedes_the_body() {
        let src = "function f(){for(let i=0;i<2;i++){if(i)continue;else break;} while(true);}";
        assert_eq!(
            steps(src),
            [
                (12, Block(2)),
                (
                    13,
                    For {
                        init: true,
                        test: true,
                        update: true
                    }
                ),
                (
                    17,
                    Vars {
                        constant: false,
                        count: 1
                    }
                ),
                (
                    21,
                    Binding {
                        name: "i".into(),
                        end: 22,
                        init: true
                    }
                ),
                (23, Number(0)),
                (25, Binary("<".into())),
                (25, Name("i".into(), 26)),
                (27, Number(2.0f64.to_bits())),
                (29, Postfix("++".into())),
                (29, Name("i".into(), 30)),
                (33, Block(1)),
                (34, If(true)),
                (37, Name("i".into(), 38)),
                (39, Continue),
                (53, Break),
                (61, While),
                (67, Bool(true)),
                (72, Empty),
            ]
        );
    }

    #[test]
    fn switch_counts_shared_cases_and_keeps_field_targets() {
        let src = "function f(){switch(x){case 1:case 2: this.x=-x; break;default:return;} }";
        assert_eq!(
            steps(src),
            [
                (12, Block(1)),
                (13, Switch(3)),
                (20, Name("x".into(), 21)),
                (
                    23,
                    Case {
                        test: true,
                        count: 0
                    }
                ),
                (28, Number(1.0f64.to_bits())),
                (
                    30,
                    Case {
                        test: true,
                        count: 2
                    }
                ),
                (35, Number(2.0f64.to_bits())),
                (38, Eval),
                (38, Binary("=".into())),
                (38, Member("x".into(), false)),
                (38, This),
                (45, Prefix("-".into())),
                (46, Name("x".into(), 47)),
                (49, Break),
                (
                    55,
                    Case {
                        test: false,
                        count: 1
                    }
                ),
                (63, Return(false)),
            ]
        );
    }

    #[test]
    fn templates_keep_all_cooked_utf16_chunks() {
        let src = r#"const f=()=>[`\uD800`,`\n${'🦀'}${null}`,'\uDC00']"#;
        let ops: Vec<_> = steps(src).into_iter().map(|(_, op)| op).collect();
        assert_eq!(
            ops,
            [
                Array(3),
                Template(vec![vec![0xd800]]),
                Template(vec![vec![10], vec![], vec![]]),
                string("🦀"),
                Null,
                String(vec![0xdc00]),
            ]
        );
    }

    #[test]
    fn calls_preserve_callees_arguments_and_callback_bindings() {
        assert_eq!(
            steps("const f=()=>forall(0, n, (k:number)=>xs[k]! > 0)"),
            [
                (12, Call(3)),
                (12, Name("forall".into(), 18)),
                (19, Number(0)),
                (22, Name("n".into(), 23)),
                (25, Arrow),
                (26, Name("k".into(), 27)),
                (37, Binary(">".into())),
                (37, NonNull),
                (37, Index),
                (37, Name("xs".into(), 39)),
                (40, Name("k".into(), 41)),
                (46, Number(0)),
            ]
        );
        let src = r#"const f=()=>new Array<number>(2).fill(typeof x === "string" ? true : false)"#;
        assert_eq!(
            steps(src),
            [
                (12, Call(1)),
                (12, Member("fill".into(), false)),
                (12, New(1)),
                (16, Name("Array".into(), 21)),
                (30, Number(2.0f64.to_bits())),
                (38, Conditional),
                (38, Binary("===".into())),
                (38, Prefix("typeof".into())),
                (45, Name("x".into(), 46)),
                (51, string("string")),
                (62, Bool(true)),
                (69, Bool(false)),
            ]
        );
    }

    #[test]
    fn unrepresentable_children_reject_the_entire_body() {
        for code in [
            "var x = 1;",
            "let [x] = xs;",
            "return [1,,2];",
            "return [...xs];",
            "return {...x};",
            "return { [x]: 1 };",
            "return { get x() {return 1;} };",
            "return x as string;",
            "return call(...xs);",
            "return x?.[0];",
            "return f?.();",
            "return (x,y);",
            "return x => {return x;};",
            "return async x => x;",
            "return (x = 1) => x;",
            "for(const x of xs) {}",
            "throw 1;",
        ] {
            assert_eq!(
                parse(&format!("function f(){{; {code} }}")),
                Body::Unsupported,
                "{code}"
            );
        }
        assert_eq!(parse("declare function f():void;"), Body::Unsupported);
    }

    #[test]
    fn count_depth_in_runtime_nodes() {
        let src = |n| format!("const f=()=>{}true", "!".repeat(n));
        assert_eq!(steps(&src(127)).len(), 128);
        assert_eq!(parse(&src(128)), Body::Unsupported);
    }
}
