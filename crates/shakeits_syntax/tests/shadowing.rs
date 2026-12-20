//! A user binding with a familiar name must not obtain built-in axioms.

use shakeits_syntax::{Lang, parse_module, parse_module_as};

fn rejected(src: &str, name: &str, line: u32) {
    let m = parse_module(src);
    let errors: Vec<_> = m
        .errors
        .iter()
        .chain(
            m.functions
                .iter()
                .filter(|f| f.verify)
                .filter_map(|f| f.body.as_ref().err()),
        )
        .collect();
    assert!(
        errors.iter().any(|e| e.line == line
            && e.message.contains(&format!("`{name}`"))
            && (e.message.contains("shadows") || e.message.contains("reserved"))),
        "{src}\n{errors:?}"
    );
}

#[test]
fn structural_length_is_not_an_array_length() {
    for (decl, ty) in [
        (
            "export type Array<T> = {length:number, x?:T};",
            "Array<number>",
        ),
        (
            "interface ReadonlyArray<T> { length:number }",
            "ReadonlyArray<number>",
        ),
        (
            "import type {Fake as ReadonlyArray} from './defs';",
            "ReadonlyArray<number>",
        ),
        (
            "import {type Fake as Array} from './defs';",
            "Array<number>",
        ),
        ("type Readonly<T> = {length:number};", "Readonly<number[]>"),
        ("import Readonly from './defs';", "Readonly<number[]>"),
    ] {
        let src = format!(
            "{decl}\n@ensures result >= 0\nexport function size(xs:{ty}):number {{return xs.length;}}"
        );
        rejected(&src, ty.split('<').next().unwrap(), 3);
    }

    rejected(
        "type Array<T> = {length:number};\ntype Items = Array<number>;\n@verify\nconst size = (xs:Items): number => xs.length;",
        "Array",
        4,
    );
    rejected(
        "import {Fake as Array} from './defs';\n/** @param {Array<number>} xs\n * @returns {number}\n * @ensures result >= 0 */\nexport function size(xs) {return xs.length;}",
        "Array",
        5,
    );
}

#[test]
fn a_generic_parameter_hides_an_outer_array_alias() {
    rejected(
        "type Items = number[];\n@ensures result >= 0\nexport function size<Items extends {length:number}>(xs:Items):number {return xs.length;}",
        "Items",
        3,
    );
    rejected(
        "type Items = number[];\n@ensures result >= 0\nconst size = <Items extends {length:number}>(xs:Items):number => xs.length;",
        "Items",
        3,
    );
}

#[test]
fn declarations_imports_and_local_bindings_win_over_builtins() {
    for decl in [
        "const Math = {abs: (x:number) => x};",
        "import * as Math from './math';",
        "import {m as Math} from './math';",
        "const {m:Math} = env;",
        "class Math {static abs(x:number){return x;}}",
        "namespace Math {export const abs = (n:number) => n;}",
    ] {
        rejected(
            &format!(
                "{decl}\n/** @ensures result >= 0 */\nexport function prop(x:number):number {{return Math.abs(x);}}"
            ),
            "Math",
            3,
        );
    }
    rejected(
        "@verify\nconst f = (x:number):string => String(x);\nfunction String(n:number):string { return 'bad'; }",
        "String",
        2,
    );
    rejected(
        "const String = (x:number) => 'bad';\n@verify\nconst f = (x:number):string => String(x);",
        "String",
        3,
    );
    rejected(
        "import Array = require('./fake');\n@verify\nfunction f():number[] {return new Array(1).fill(0);}",
        "Array",
        3,
    );
    rejected(
        "const console = debug;\n@verify\nfunction f():void {console.assert(true);}",
        "console",
        3,
    );
    rejected(
        "@verify\nfunction f():number {const Infinity = 0; return Infinity;}",
        "Infinity",
        2,
    );
    rejected(
        "@verify\nfunction f(NaN:number):number {return NaN;}",
        "NaN",
        2,
    );
    rejected(
        "@verify\nconst f = (undefined:number):number => undefined;",
        "undefined",
        2,
    );
    rejected(
        "@verify\nfunction f(x:number, undefined:number):boolean { return x == undefined; }",
        "undefined",
        2,
    );
    rejected(
        "@verify\nfunction f():number { if (false) {var Math = 0;} return Math.abs(1); }",
        "Math",
        2,
    );
}

#[test]
fn clauses_use_the_original_lexical_scope_and_line() {
    rejected(
        "\n@requires Number.isInteger(x)\nfunction f(x:number, Number:number):number {return x;}",
        "Number",
        2,
    );
    rejected(
        "\n@ensures result === Math.abs(x)\nconst f = (x:number, Math:number):number => x;",
        "Math",
        2,
    );
    rejected(
        "@verify\nfunction f(i:number):number {\n const Number = 1;\n @invariant Number.isInteger(i)\n while (i > 0) { i--; }\n return i;\n}",
        "Number",
        4,
    );
    rejected(
        "const Number = flags;\n@invariant Number.isInteger(this.n)\nclass C {n:number; constructor(n:number) {this.n=n;}}",
        "Number",
        2,
    );

    for (name, args) in [
        ("forall", "0,2,k=>true"),
        ("exists", "0,2,k=>false"),
        ("isAscii", "'a'"),
        ("implies", "true,false"),
    ] {
        rejected(
            &format!(
                "import {name} from './pred';\n@ensures {name}({args})\nconst f = ():number => 1;"
            ),
            name,
            2,
        );
    }
}

#[test]
fn quantifiers_cannot_capture_reserved_names() {
    rejected(
        "@ensures forall(0,2,result => result === 0)\nconst q=():number=>0;",
        "result",
        1,
    );
    rejected(
        "\n@ensures exists(0,2,Infinity => Infinity > 1)\nconst q=():number=>0;",
        "Infinity",
        2,
    );
}

#[test]
fn unrelated_bindings_and_properties_are_harmless() {
    let src = r#"type Math = number;
const Array = 0;
import {Number as Other, type String} from './defs';
function unrelated(Math:number, Number:number): number {return Math + Number;}
@requires Number.isInteger(x)
@ensures result >= 0
const good = (x:number, xs:Array<number>): number => {
    if (x < 0) { const Math = x; return -Math; }
    return Math.abs(x) + xs.length;
};
@verify
function stringify(o:{Math:number}):string {return String(o.Math);}"#;
    let m = parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    let verified: Vec<_> = m.functions.iter().filter(|f| f.verify).collect();
    assert_eq!(verified.len(), 2);
    for f in verified {
        assert!(f.body.is_ok(), "{:?}", f.body);
    }
    let plain = parse_module_as(
        "const Math = other; function f() { return Math.abs(-2); }",
        Lang::JavaScript,
    );
    assert!(plain.errors.is_empty());
}
