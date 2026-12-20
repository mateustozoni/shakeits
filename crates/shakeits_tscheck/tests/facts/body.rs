use super::{Project, Value};
use shakeits_body::{Body, Op, Step};

fn parsed(signature: &Value) -> Vec<Step> {
    match serde_json::from_value(signature["body"].clone()).unwrap() {
        Body::Parsed(steps) => steps,
        Body::Unsupported => panic!("missing runtime projection for {signature}"),
    }
}

fn ops(signature: &Value) -> Vec<Op> {
    parsed(signature).into_iter().map(|s| s.op).collect()
}

#[test]
fn token_positions_skip_trivia_and_preserve_utf8_bytes_and_cooked_utf16() {
    let p = Project::new("body-text");
    let src = concat!(
        "\u{feff}/* 🌐 */\r\nexport function cook(ação: number) /* 🍎 */ {\r\n",
        r#"  const /* name */ n\u006fme: number = (ação);"#,
        "\r\n  /* result */ return ",
        r#"{nome, label: `\uD800${nome}🦀${ação}\n`, mark: `\uDC00`, raw: "\uD800\n"};"#,
        "\r\n}",
    );
    let answer = p.query(&["--stdin", "cook.sts.ts"], src, 0);
    let steps = parsed(&answer["files"][0]["functions"][0]);
    let pos = |s: &str| src.find(s).unwrap() as u32;
    let at = |s, op| Step { at: pos(s), op };
    let name = |s, n: &str| at(s, Op::Name(n.into(), pos(s) + n.len() as u32));
    assert_eq!(
        steps,
        [
            at("{\r\n", Op::Block(2)),
            at(
                "const",
                Op::Vars {
                    constant: true,
                    count: 1
                }
            ),
            at(
                r"n\u006fme",
                Op::Binding {
                    name: "nome".into(),
                    end: pos(": number ="),
                    init: true
                }
            ),
            at("(ação);", Op::Paren),
            name("ação);", "ação"),
            at("return", Op::Return(true)),
            at("{nome,", Op::Object(4)),
            at("nome,", Op::Property("nome".into())),
            name("nome,", "nome"),
            at("label:", Op::Property("label".into())),
            at(
                r"`\uD800",
                Op::Template(vec![vec![0xd800], vec![0xd83e, 0xdd80], vec![10]])
            ),
            name("nome}", "nome"),
            name("ação}", "ação"),
            at("mark:", Op::Property("mark".into())),
            at(r"`\uDC00", Op::Template(vec![vec![0xdc00]])),
            at("raw:", Op::Property("raw".into())),
            at(r#""\uD800"#, Op::String(vec![0xd800, 10])),
        ]
    );
}

#[test]
fn literals_use_javascript_bits_and_keep_unary_minus_separate() {
    let p = Project::new("body-numbers");
    let src = "const numbers = () => [0b10,0o20,0x1_0,1_000,0.1,1e-5,-0,9007199254740993,1e400];";
    let answer = p.query(&["--stdin", "numbers.ts"], src, 0);
    let number = |n: f64| Op::Number(n.to_bits());
    assert_eq!(
        ops(&answer["files"][0]["functions"][0]),
        [
            Op::Array(9),
            number(2.),
            number(16.),
            number(16.),
            number(1000.),
            number(0.1),
            number(1e-5),
            Op::Prefix("-".into()),
            number(0.),
            number(9_007_199_254_740_992.),
            number(f64::INFINITY),
        ]
    );
}

#[test]
fn class_bodies_keep_statement_order_call_receivers_and_targets() {
    use Op::*;
    let p = Project::new("body-statements");
    let src = r#"class Box {
        value: number;
        constructor(x: number) { this.value = x; }
        total(x: number) {
            const ys = new Array<number>(x).fill(0);
            for (let i = 0; i < x; ++i) {
                if (i % 2 === 0) continue;
                (ys)[i] += i;
            }
            while (x > 0) (x)--;
            switch (x) {
                case 1: break;
                default: return ys[0]!;
            }
            return (this.value);
        }
    }"#;
    let answer = p.query(&["--stdin", "box.ts"], src, 0);
    let methods = &answer["files"][0]["classes"][0]["methods"];
    assert!(matches!(ops(&methods[0]).as_slice(),
        [Block(1), Eval, Binary(eq), Member(field,false), This, Name(n,_)]
        if eq == "=" && field == "value" && n == "x"));
    let steps = parsed(&methods[1]);
    // Check the complete order, including the update before the loop body.
    let mut actual = Vec::new();
    for Step { at, mut op } in steps {
        if let Name(name, end) | Binding { name, end, .. } = &mut op {
            assert_eq!(&src[at as usize..*end as usize], name);
            *end = 0;
        }
        actual.push(op);
    }
    let id = |s: &str| Name(s.into(), 0);
    let binding = |s: &str| Binding {
        name: s.into(),
        end: 0,
        init: true,
    };
    let num = |n: f64| Number(n.to_bits());
    assert_eq!(
        actual,
        [
            Block(5),
            Vars {
                constant: true,
                count: 1
            },
            binding("ys"),
            Call(1),
            Member("fill".into(), false),
            New(1),
            id("Array"),
            id("x"),
            num(0.),
            For {
                init: true,
                test: true,
                update: true
            },
            Vars {
                constant: false,
                count: 1
            },
            binding("i"),
            num(0.),
            Binary("<".into()),
            id("i"),
            id("x"),
            Prefix("++".into()),
            id("i"),
            Block(2),
            If(false),
            Binary("===".into()),
            Binary("%".into()),
            id("i"),
            num(2.),
            num(0.),
            Continue,
            Eval,
            Binary("+=".into()),
            Index,
            Paren,
            id("ys"),
            id("i"),
            id("i"),
            While,
            Binary(">".into()),
            id("x"),
            num(0.),
            Eval,
            Postfix("--".into()),
            id("x"),
            Switch(2),
            id("x"),
            Case {
                test: true,
                count: 1
            },
            num(1.),
            Break,
            Case {
                test: false,
                count: 1
            },
            Return(true),
            NonNull,
            Index,
            id("ys"),
            num(0.),
            Return(true),
            Paren,
            Member("value".into(), false),
            This,
        ]
    );
}

#[test]
fn javascript_keeps_directives_optional_members_and_callback_parameters() {
    use Op::*;
    let p = Project::new("body-js");
    let src = r#"/** @param {{child:{value:number}} | null} p */
        export function some(p) {
            "use strict";
            if (p === null) return false;
            else return [p?.child.value].some(k => typeof k === "number" ? true : !k);
        }"#;
    let answer = p.query(&["--stdin", "some.mjs"], src, 0);
    let actual = ops(&answer["files"][0]["functions"][0]);
    assert!(matches!(actual.as_slice(), [
        Block(2), Eval, String(directive), If(true), Binary(_), Name(_, _), Null, Return(true),
        Bool(false), Return(true), Call(1), Member(_, false), Array(1),
        Member(value,false), Member(child,true), Name(_, _), Arrow, Name(param, _),
        Conditional, Binary(_), Prefix(typeof_), Name(_, _), String(_), Bool(true),
        Prefix(not), Name(_, _)
    ] if directive == &"use strict".encode_utf16().collect::<Vec<_>>() && value == "value"
        && child == "child" && param == "k" && typeof_ == "typeof" && not == "!"));
}

#[test]
fn unsupported_or_excessively_nested_bodies_never_return_a_partial_tree() {
    let p = Project::new("body-exclusions");
    let mut src = r#"
        function casts(x: number) { return x as number; }
        function spread(xs: number[]) { return [...xs]; }
        function holes() { return [1,,2]; }
        function keys(x: string) { return {[x]: true}; }
        function optional(xs?: number[]) { return xs?.[0]; }
        function call(f?: () => number) { return f?.(); }
        function branch(n: number) { if (n) return n; throw n; }
        function indirect() { var x = 0; return x; }
        function callback() { return [1].map(async x => x); }
    "#
    .to_owned();
    for count in [128, 127] {
        src.push_str(&format!(
            "const f{count} = () => {}0{};",
            "(".repeat(count),
            ")".repeat(count)
        ));
    }
    let answer = p.query(&["--stdin", "exclude.ts"], &src, 0);
    let functions = answer["files"][0]["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 11);
    for f in &functions[..10] {
        assert_eq!(f["body"], "Unsupported", "{f}");
    }
    assert_eq!(parsed(&functions[10]).len(), 128);
}
