//! Exercise the distributed program boundary. The port supports one compilation
//! per process, so tests never call its global program APIs in the test runner.

use serde_json::{Value, json};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

#[path = "facts/body.rs"]
mod body;

struct Project(PathBuf);

impl Project {
    fn new(name: &str) -> Self {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("facts-{name}-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn invoke(&self, args: &[&str], input: &str, code: i32) -> Output {
        self.invoke_bytes(args, input.as_bytes(), code)
    }

    fn invoke_bytes(&self, args: &[&str], input: &[u8], code: i32) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_shakeits-tsc"))
            .current_dir(&self.0)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        out
    }

    fn query(&self, args: &[&str], input: &str, code: i32) -> Value {
        let args = [&["--shakeits-facts"][..], args].concat();
        let out = self.invoke(&args, input, code);
        let answer: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(answer["version"], 2);
        if code == 0 {
            assert_eq!(answer["diagnostics"], json!([]));
        } else {
            assert_eq!(answer["files"], json!([]));
            assert!(!answer["diagnostics"].as_array().unwrap().is_empty());
        }
        answer
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn virtual_source_resolves_imports_and_preserves_utf8_offsets() {
    let p = Project::new("imports");
    p.write("tsconfig.json", "invalid"); // explicit files ignore a nearby config
    p.write(
        "alias.ts",
        "export type Id = number; export type Ids = readonly Id[];",
    );
    let src = "\u{feff}import type {Id, Ids} from './alias';\r\n/* 🌍 */ export function nomeação(x: Id, ys: Ids) { return x + ys.length; }";
    let answer = p.query(&["--stdin", "virtual.sts.ts"], src, 0);
    let path = p.0.join("virtual.sts.ts");
    assert!(!path.exists());
    let files = answer["files"].as_array().unwrap();
    assert_eq!(files.len(), 2);
    assert!(
        files
            .iter()
            .all(|f| f.get("root").is_none() && f.get("isModule").is_none())
    );
    let file = files
        .iter()
        .find(|f| Path::new(f["path"].as_str().unwrap()) == path)
        .unwrap();
    assert_eq!(file["byteLength"], src.len());
    let hash = src.bytes().fold(0xcbf29ce484222325u64, |h, b| {
        (h ^ b as u64).wrapping_mul(1099511628211)
    });
    assert_eq!(file["fnv1a64"], format!("{hash:016x}"));
    let f = &file["functions"][0];
    for ident in [f, &f["parameters"][0], &f["parameters"][1]] {
        let start = ident["start"].as_u64().unwrap() as usize;
        let end = ident["end"].as_u64().unwrap() as usize;
        assert_eq!(&src[start..end], ident["name"].as_str().unwrap());
    }
    assert_eq!(f["parameters"][0]["ty"], "number");
    assert_eq!(f["parameters"][1]["ty"], "readonly number[]");
    assert_eq!(f["returnType"], "number");
}

#[test]
fn const_arrows_join_at_binding_names_and_use_their_own_signatures() {
    let p = Project::new("arrow");
    p.write(
        "types.ts",
        "export type Count = number; export type Items = readonly Count[];",
    );
    let src = r#"import type {Count, Items} from "./types";
/** @ensures result === n + 1 */
export const echo = (n: Count) => n;
const size = ((xs: Items) => { return xs.length; });
const ok: (n: Count) => boolean = n => n > 0;
function ordinary(x: string) {return x;}
const expression = function(x: number) {return x;};
let mutable = (x: number) => x;
const first = () => 1, second = () => 2;
const { nested } = { nested: () => 1 };
declare const ambient: (x: Count) => Count;
"#;
    let answer = p.query(&["--stdin", "arrows.ts"], src, 0);
    let file = answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["path"].as_str().unwrap().ends_with("/arrows.ts"))
        .unwrap();
    let functions = file["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 4, "{functions:?}");
    for (f, (name, param, result)) in functions.iter().zip([
        ("echo", "number", "number"),
        ("size", "readonly number[]", "number"),
        ("ok", "number", "boolean"),
        ("ordinary", "string", "string"),
    ]) {
        let start = src.find(name).unwrap();
        assert_eq!(f["name"], name);
        assert_eq!(f["start"], start);
        assert_eq!(f["end"], start + name.len());
        assert_eq!(f["parameters"][0]["ty"], param);
        assert_eq!(f["returnType"], result);
    }
}

#[test]
fn unparenthesized_js_arrow_gets_its_type_from_jsdoc() {
    let p = Project::new("js-arrow");
    let src = "/** @param {string} word */\r\nexport const size = word => word.length;";
    let answer = p.query(&["--stdin", "index.js"], src, 0);
    let f = &answer["files"][0]["functions"][0];
    assert_eq!(f["name"], "size");
    assert_eq!(f["start"], src.find("size").unwrap());
    assert_eq!(f["parameters"][0]["start"], src.find("word =>").unwrap());
    assert_eq!(f["parameters"][0]["ty"], "string");
    assert_eq!(f["returnType"], "number");
}

#[test]
fn project_uses_its_own_paths_and_only_top_level_implementations() {
    let p = Project::new("paths");
    p.write("tsconfig.json", r#"{"compilerOptions":{"strict":true,"paths":{"@types-demo":["./data.ts"]}},"files":["index.ts"]}"#);
    p.write("data.ts", "export type Flag = boolean;");
    p.write(
        "index.ts",
        "import type {Flag} from '@types-demo';
        declare function ambient(x: number): number;
        export default function flip(x: Flag) {
            function nested() { return 3; }
            return !x;
        }",
    );
    let answer = p.query(&["--project", "tsconfig.json"], "", 0);
    assert_eq!(file(&answer, "/index.ts")["root"], true);
    assert_eq!(file(&answer, "/data.ts")["root"], false);
    assert_eq!(file(&answer, "/data.ts")["isModule"], true);
    let functions: Vec<_> = answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|f| f["functions"].as_array().unwrap())
        .collect();
    assert_eq!(functions.len(), 1);
    assert_eq!(functions[0]["name"], "flip");
    assert_eq!(functions[0]["parameters"][0]["ty"], "boolean");
    assert_eq!(functions[0]["returnType"], "boolean");
    assert!(!p.0.join("index.js").exists());
}

#[test]
fn unsupported_types_are_null_even_if_the_names_look_supported() {
    let p = Project::new("unsupported");
    let input = "type Branded = number & { readonly id: unique symbol };
        function f(a: any, b: unknown, c: 2, d: Branded, e: number | string,
            f: [number], g?: boolean, ...h: number[]): void {}
        function g(s: string[], xs: ReadonlyArray<boolean>, n = 2) {return s;}
        function h({x}: {x: number}) {return x;}";
    let answer = p.query(&["--stdin", "shapes.cts"], input, 0);
    let functions = answer["files"][0]["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 2);
    let unsupported = functions[0]["parameters"].as_array().unwrap();
    assert_eq!(unsupported.len(), 8);
    assert!(
        unsupported
            .iter()
            .all(|p| p.get("ty") == Some(&Value::Null))
    );
    assert_eq!(functions[0]["returnType"], "void");
    assert_eq!(functions[1]["parameters"][0]["ty"], "string[]");
    assert_eq!(functions[1]["parameters"][1]["ty"], "readonly boolean[]");
    assert_eq!(functions[1]["parameters"][2]["ty"], "number");
    assert_eq!(functions[1]["returnType"], "string[]");
}

fn functions(answer: &Value) -> Vec<&Value> {
    answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|f| f["functions"].as_array().unwrap())
        .collect()
}

#[test]
fn imported_shapes_preserve_field_order_optional_bits_and_array_qualifiers() {
    let p = Project::new("record-shapes");
    p.write(
        "types.ts",
        r#"
        export type Point = { readonly x: number; y: number };
        export interface Packet { at: Point; labels: readonly string[]; note?: string; }
    "#,
    );
    let source = r#"import type {Point, Packet} from "./types";
        export function unpack(p: Packet) { return p.at; }
        export const echo = (xs: readonly Point[]) => xs;
        export function positions(xs: Point[]) { return xs; }
        export function origin(x: number) { return {x, y: 0}; }
    "#;
    let answer = p.query(&["--stdin", "index.ts"], source, 0);
    let fs = functions(&answer);
    let point = json!({"object": [
        {"name":"x", "ty":"number", "optional":false},
        {"name":"y", "ty":"number", "optional":false}
    ]});
    let packet = json!({"object": [
        {"name":"at", "ty": point, "optional":false},
        {"name":"labels", "ty":"readonly string[]", "optional":false},
        {"name":"note", "ty":"string", "optional":true}
    ]});
    assert_eq!(fs[0]["parameters"][0]["shape"], packet, "{answer}");
    assert_eq!(fs[0]["returnShape"], point);
    assert_eq!(fs[3]["returnShape"], point);
    for (f, readonly) in [(fs[1], true), (fs[2], false)] {
        let array = json!({"array": point, "readonly":readonly});
        assert_eq!(f["parameters"][0]["shape"], array);
        assert_eq!(f["returnShape"], array);
    }
    for f in &fs[..3] {
        assert_eq!(f["parameters"][0]["ty"], Value::Null);
        assert_eq!(f["returnType"], Value::Null);
    }

    let js = r#"/** @param {import("./types").Packet} p */
        export function unpack(p) { return p.at; }"#;
    let answer = p.query(&["--stdin", "mod.mjs"], js, 0);
    let f = functions(&answer)[0];
    assert_eq!(f["parameters"][0]["shape"], packet);
    assert_eq!(f["returnShape"], point);
}

#[test]
fn literal_discriminants_and_js_string_units_are_exact() {
    let p = Project::new("literal-shapes");
    p.write(
        "types.ts",
        r#"
        export type Result = {kind: "ok"; value: number} | {kind: "bad"; code: -1 | 2};
    "#,
    );
    let source = r#"import type {Result} from "./types";
        function identity(r: Result) { return r; }
        function units(x: "\ud800😀\ufdd0", n: -9, xs: "a" | "b") { return x; }
    "#;
    let answer = p.query(&["--stdin", "literal.ts"], source, 0);
    let fs = functions(&answer);
    let shape = &fs[0]["parameters"][0]["shape"];
    assert_eq!(&fs[0]["returnShape"], shape);
    let variants = shape["union"].as_array().expect("checked union");
    assert_eq!(variants.len(), 2);
    let tags: Vec<_> = variants
        .iter()
        .map(|v| v["object"][0]["ty"]["string"].clone())
        .collect();
    assert!(tags.contains(&json!([111, 107])));
    assert!(tags.contains(&json!([98, 97, 100])));
    let code = variants
        .iter()
        .find(|v| v["object"][1]["name"] == "code")
        .unwrap();
    let values = code["object"][1]["ty"]["union"].as_array().unwrap();
    assert!(values.contains(&json!({"integer":-1})) && values.contains(&json!({"integer":2})));
    let args = &fs[1]["parameters"];
    assert_eq!(
        args[0]["shape"],
        json!({"string":[55296,55357,56832,64976]})
    );
    assert_eq!(args[1]["shape"], json!({"integer":-9}));
    assert_eq!(args[2]["shape"]["union"].as_array().unwrap().len(), 2);
}

#[test]
fn optional_properties_keep_one_kind_of_absence_in_both_compiler_modes() {
    let p = Project::new("optional-shapes");
    let src = r#"
        function f(x: {n?: number; ok?: boolean; label: string | null}, b?: boolean) {return b;}
        function g(x: {n?: number | null}, y: number | null | undefined, z?: number | null) {}
    "#;
    for exact in [true, false] {
        p.write(
            "tsconfig.json",
            &json!({
                "compilerOptions": {"strict":true,"exactOptionalPropertyTypes":exact},
                "files": ["optional.ts"]
            })
            .to_string(),
        );
        let answer = p.query(
            &["--project", "tsconfig.json", "--stdin", "optional.ts"],
            src,
            0,
        );
        let fs = functions(&answer);
        let args = &fs[0]["parameters"];
        assert_eq!(
            args[0]["shape"],
            json!({"object":[
                {"name":"n", "ty":"number", "optional":true},
                {"name":"ok", "ty":"boolean", "optional":true},
                {"name":"label", "ty":{"union":["string","null"]}, "optional":false}
            ]}),
            "{answer}"
        );
        assert_eq!(args[1]["ty"], Value::Null);
        assert_eq!(args[1]["shape"], json!({"union":["boolean","undefined"]}));
        assert_eq!(fs[0]["returnShape"], args[1]["shape"]);
        for param in fs[1]["parameters"].as_array().unwrap() {
            assert!(
                param["ty"].is_null() && param.get("shape").is_none(),
                "{param}"
            );
        }
    }
}

#[test]
fn incomplete_unsafe_or_recursive_records_never_become_partial_facts() {
    let p = Project::new("unsafe-shapes");
    let source = r#"
        class C { value = 0 }
        interface Getter { get value(): number; }
        type Recursive = {next?: Recursive};
        interface Box<T> { readonly value: T; }
        type Wrapper<T> = { x: T };
        enum E { A, B }
        function bad<T>(a: Recursive, b: C, c: Getter, d: Box<number>, e: Wrapper<string>,
          f: {x: number; y:any}, g: {x: unknown}, h: {x: number; fn():void}, i: [number, string],
          j: { [key:string]:number }, k: Date, l: { x: T }, m: E, n: E.A, o: string | number,
          p: {x:"a"} | {x:"a"; y:number}, q: {x:1} | {x:"a"}, r: {x?:number}[], s: number[][],
          t: {x:number[]}[], u: {x:number} & {y:string}, v: true, w: 1.5, z: 9000000000000000,
          aa: Record<string,number>, bb: readonly [1,2], cc: { (x:number):number; n:number },
          dd: {new(): C; n:number}, ee: { ["x"]: number }, ff: { "x": number }, gg: {}) {return a;}
    "#;
    let answer = p.query(&["--stdin", "bad.ts"], source, 0);
    let f = functions(&answer)[0];
    for param in f["parameters"].as_array().unwrap() {
        assert!(
            param["ty"].is_null() && param.get("shape").is_none(),
            "{param}"
        );
    }
    assert!(f["returnType"].is_null() && f.get("returnShape").is_none());
}

#[test]
fn finite_standard_record_keys_have_checked_field_types() {
    let p = Project::new("finite-record");
    let src = r#"
        type Pair = Record<"right" | "left", number>;
        function f(x: Pair, y: Record<"name", string>, a: Record<1, string>,
            b: Record<"not valid", number>, c: Record<"x", any>) { return x; }
    "#;
    let answer = p.query(&["--stdin", "record.ts"], src, 0);
    let f = functions(&answer)[0];
    let args = &f["parameters"];
    let fields = args[0]["shape"]["object"]
        .as_array()
        .expect("finite Record");
    assert_eq!(fields.len(), 2);
    for name in ["left", "right"] {
        assert!(fields.contains(&json!({"name":name, "ty":"number", "optional":false})));
    }
    assert_eq!(f["returnShape"], args[0]["shape"]);
    assert_eq!(
        args[1]["shape"],
        json!({"object":[{"name":"name","ty":"string","optional":false}]})
    );
    for i in 2..=4 {
        assert!(args[i].get("shape").is_none());
    }
}

#[test]
fn shape_walk_bounds_depth_width_and_repeated_expansion_per_type() {
    let p = Project::new("limits");
    let mut src = String::from("type A0 = {x:number}; type D0 = {x:number};\n");
    for n in 1..=17 {
        let prev = n - 1;
        src += &format!("type A{n} = {{x:A{prev}; y:A{prev}}}; type D{n} = {{next:D{prev}}};\n");
    }
    src += "type Wide = {";
    for n in 0..65 {
        src += &format!("field{n}:string;");
    }
    src += "}; function f(a: D17, b: A9, c: Wide, good: A2) {return good;}";
    let answer = p.query(&["--stdin", "limit.ts"], &src, 0);
    let f = functions(&answer)[0];
    for i in 0..3 {
        assert!(f["parameters"][i].get("shape").is_none());
    }
    assert!(f["parameters"][3]["shape"]["object"].is_array());
    assert_eq!(f["parameters"][3]["shape"], f["returnShape"]);
}

fn assert_identifier_span(src: &str, fact: &Value) {
    let start = fact["start"].as_u64().unwrap() as usize;
    let end = fact["end"].as_u64().unwrap() as usize;
    assert_eq!(&src[start..end], fact["name"].as_str().unwrap(), "{fact}");
}

fn references<'a>(file: &'a Value, names: &[&str]) -> &'a [Value] {
    let uses = file["references"].as_array().unwrap();
    assert_eq!(
        uses.iter()
            .map(|r| r["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        names,
        "{uses:?}"
    );
    uses
}

#[test]
fn references_bind_each_read_and_write_to_its_own_lexical_scope() {
    let p = Project::new("binding-scope");
    let src = "\u{feff}/* 🌍 */ const fee = 3;\r\n\
        export function charge(premium: boolean) {\n\
            let subtotal = 0;\n\
            if (premium) { const fee = 7; subtotal += fee; } else { return 0; }\n\
            return subtotal + fee;\n\
        }";
    let answer = p.query(&["--stdin", "billing.ts"], src, 0);
    let file = &answer["files"][0];
    let uses = references(file, &["premium", "subtotal", "fee", "subtotal", "fee"]);
    for item in uses {
        assert_identifier_span(src, item);
        assert_identifier_span(src, &item["declaration"]);
    }
    assert_eq!(
        uses[0]["declaration"]["start"],
        file["functions"][0]["parameters"][0]["start"]
    );
    assert_eq!(uses[1]["declaration"]["start"], file["locals"][0]["start"]);
    assert_eq!(uses[2]["declaration"]["start"], file["locals"][1]["start"]);
    assert_eq!(uses[3]["declaration"], uses[1]["declaration"]);
    assert_eq!(uses[4]["declaration"]["start"], src.find("fee").unwrap());
    assert!(uses[..4].iter().all(|r| r.get("constant").is_none()));
    assert_eq!(uses[4]["constant"], json!({"number":3}));
}

#[test]
fn references_skip_labels_keys_and_types_and_keep_shorthand_values() {
    let p = Project::new("binding-values");
    let src = r#"
        type P = { x: number };
        export function count(p: P, k: keyof P) {
            let x: typeof p.x = p.x;
            outer: for (let i = 0; i < x; i++) {
                x = p[k]; if (x === 1) break outer;
            }
            const nested = (x: number) => ({x});
            return { x, y: p.x, z: nested(x) };
        }
    "#;
    let answer = p.query(&["--stdin", "values.ts"], src, 0);
    let uses = references(
        &answer["files"][0],
        &[
            "p", "i", "x", "i", "x", "p", "k", "x", "x", "x", "p", "nested", "x",
        ],
    );
    for item in uses {
        assert_identifier_span(src, item);
        assert_identifier_span(src, &item["declaration"]);
        assert!(item.get("constant").is_none());
    }
    assert_eq!(uses[1]["declaration"], uses[3]["declaration"]);
    assert_eq!(uses[2]["declaration"], uses[4]["declaration"]);
    assert_eq!(
        uses[8]["declaration"]["start"],
        src.rfind("x: number").unwrap()
    );
    assert_eq!(uses[9]["declaration"], uses[2]["declaration"]);
    assert_ne!(uses[9]["declaration"], uses[8]["declaration"]);
}

#[test]
fn references_keep_escaped_token_spans_and_skip_jsdoc() {
    let p = Project::new("binding-jsdoc");
    let src = r#"
        const t\u0061x = 2;
        const cast = /** @type {number} */ (3);
        /** @param {number[]} xs See {@link tax}. */
        export function add(xs) {
            xs[0] += tax;
            return xs[0] + cast;
        }
    "#;
    let answer = p.query(&["--stdin", "add.mjs"], src, 0);
    let uses = references(&answer["files"][0], &["xs", "tax", "xs", "cast"]);
    assert_eq!(uses[0]["declaration"], uses[2]["declaration"]);
    let token = r"t\u0061x";
    let start = src.find(token).unwrap();
    assert_eq!(
        uses[1]["declaration"],
        json!({"name":"tax","start":start,"end":start+token.len()})
    );
    assert_eq!(uses[1]["constant"], json!({"number":2}));
    assert!(uses[3].get("constant").is_none());
}

#[test]
fn module_literals_cover_arrows_methods_and_utf16_without_type_inference() {
    let p = Project::new("binding-literals");
    let src = r#"
        export const fee: number = 0x1_0;
        const enabled = true, disabled = false, key = "🦀\uD800\n";
        const max = 9_007_199_254_740_991;
        export const fees = (n: number) => ({fee, enabled, disabled, key, max, n});
        class Bill {
            total: number;
            constructor(n: number) { this.total = fee + n; }
            charge(n: number) { return this.total + fee + n; }
        }
    "#;
    let answer = p.query(&["--stdin", "literals.ts"], src, 0);
    let uses = references(
        &answer["files"][0],
        &[
            "fee", "enabled", "disabled", "key", "max", "n", "fee", "n", "fee", "n",
        ],
    );
    for i in [0, 6, 8] {
        assert_eq!(uses[i]["constant"], json!({"number":16}));
        assert_eq!(uses[i]["declaration"]["start"], src.find("fee").unwrap());
    }
    assert_eq!(uses[1]["constant"], json!({"boolean":true}));
    assert_eq!(uses[2]["constant"], json!({"boolean":false}));
    assert_eq!(
        uses[3]["constant"],
        json!({"string":[0xd83e, 0xdd80, 0xd800, 10]})
    );
    assert_eq!(
        uses[4]["constant"],
        json!({"number":9_007_199_254_740_991_u64})
    );
    assert_ne!(uses[5]["declaration"], uses[7]["declaration"]);
    assert_ne!(uses[7]["declaration"], uses[9]["declaration"]);
}

#[test]
fn references_do_not_promote_imports_declarations_aliases_or_indirect_values() {
    let p = Project::new("binding-unsupported");
    p.write("values.ts", "export const price = 3;");
    let src = r#"
        import { price as amount } from "./values";
        declare const declared: 3;
        const alias = amount, cast = 3 as const, sum = 1 + 2;
        let mutable = 3;
        const neg = -1, zero = -0, huge = 9_007_199_254_740_992, frac = 0.5;
        function fee() { return 2; }
        export function read() {
            const local = 3;
            return [amount, declared, alias, cast, sum, mutable, neg, zero, huge, frac,
                    local, later, fee(), Math.PI, undefined];
        }
        const later = 3;
    "#;
    let answer = p.query(&["--stdin", "read.ts"], src, 0);
    let uses = references(
        file(&answer, "read.ts"),
        &[
            "amount",
            "amount",
            "declared",
            "alias",
            "cast",
            "sum",
            "mutable",
            "neg",
            "zero",
            "huge",
            "frac",
            "local",
            "later",
            "fee",
            "Math",
            "undefined",
        ],
    );
    for (index, item) in uses.iter().enumerate() {
        assert_identifier_span(src, item);
        assert!(item.get("constant").is_none(), "{item}");
        if (2..=12).contains(&index) {
            assert_identifier_span(src, &item["declaration"]);
        } else {
            assert_eq!(item.get("declaration"), Some(&Value::Null), "{item}");
        }
    }
    references(file(&answer, "values.ts"), &[]);
}

#[test]
fn references_in_scripts_keep_cross_file_globals_unbound() {
    let p = Project::new("binding-scripts");
    p.write(
        "tsconfig.json",
        r#"{"compilerOptions":{"strict":true,"skipLibCheck":true},"files":["a.ts","b.ts"]}"#,
    );
    p.write("a.ts", "const first = 3;");
    p.write(
        "b.ts",
        "const other = 1; function read() { return first + other; }",
    );
    let answer = p.query(&["--project", "tsconfig.json"], "", 0);
    let file = file(&answer, "b.ts");
    assert_eq!(file["isModule"], false);
    let uses = references(file, &["first", "other"]);
    assert_eq!(uses[0]["declaration"], Value::Null);
    assert_eq!(uses[1]["declaration"]["start"], 6);
    assert!(uses.iter().all(|r| r.get("constant").is_none()));
}

#[test]
fn class_facts_keep_utf8_spans_and_types_from_the_checked_module() {
    let p = Project::new("class-facts");
    p.write(
        "types.ts",
        "export type Count = number; export type Point = { x: number };",
    );
    let src = "\u{feff}/* 🏷 \u{fdd0} */\r\n".to_owned()
        + r#"
        import type { Count, Point } from "./types";
        export default class Medição {
            static category = "sample";
            readonly valores: readonly Count[];
            origem: Point;
            nota?: string;
            public /* constructor 🧪 */ constructor(lista: readonly Count[], início: Point) {
                this.valores = lista;
                this.origem = início;
            }
            contar(extra: Count) { return this.valores.length + extra; }
            static posição(p: Point) { return p; }
        }
        export function independent(x: Count) { return x; }
    "#;
    let answer = p.query(&["--stdin", "class.ts"], &src, 0);
    let file = answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["path"].as_str().unwrap().ends_with("/class.ts"))
        .unwrap();
    assert_eq!(file["functions"].as_array().unwrap().len(), 1);
    assert_eq!(file["functions"][0]["name"], "independent");
    assert_eq!(file["functions"][0]["returnType"], "number");
    let classes = file["classes"].as_array().unwrap();
    assert_eq!(classes.len(), 1);
    let class = &classes[0];
    assert_eq!(class["name"], "Medição");
    let fields = class["fields"].as_array().unwrap();
    let methods = class["methods"].as_array().unwrap();
    for node in std::iter::once(class).chain(fields).chain(methods) {
        assert_identifier_span(&src, node);
    }
    for method in methods {
        for param in method["parameters"].as_array().unwrap() {
            assert_identifier_span(&src, param);
        }
    }
    let point = json!({"object":[{"name":"x", "ty":"number", "optional":false}]});
    assert_eq!(fields.len(), 3);
    assert_eq!(fields[0]["name"], "valores");
    assert_eq!(fields[0]["ty"], "readonly number[]");
    assert_eq!(fields[1]["name"], "origem");
    assert_eq!(fields[1]["ty"], Value::Null);
    assert_eq!(fields[1]["shape"], point);
    assert_eq!(fields[2]["shape"], json!({"union":["string","undefined"]}));
    assert_eq!(methods.len(), 3);
    let ctor = &methods[0];
    assert_eq!(ctor["name"], "constructor");
    assert_eq!(ctor["start"], src.find("constructor(lista").unwrap());
    assert_eq!(ctor["static"], false);
    assert_eq!(ctor.get("returnType"), Some(&Value::Null));
    assert!(ctor.get("returnShape").is_none());
    assert_eq!(ctor["parameters"][0]["ty"], "readonly number[]");
    assert_eq!(ctor["parameters"][1]["shape"], point);
    assert_eq!(methods[1]["name"], "contar");
    assert_eq!(methods[1]["static"], false);
    assert_eq!(methods[1]["parameters"][0]["ty"], "number");
    assert_eq!(methods[1]["returnType"], "number");
    assert_eq!(methods[2]["name"], "posição");
    assert_eq!(methods[2]["static"], true);
    assert_eq!(methods[2]["parameters"][0]["shape"], point);
    assert_eq!(methods[2]["returnShape"], point);
}

#[test]
fn jsdoc_fields_and_methods_use_their_imported_and_inferred_types() {
    let p = Project::new("class-js");
    p.write("types.ts", "export type Entry = { label: string };");
    let src = r#"export class Box {
        /** @type {import("./types").Entry} */
        item;
        /** @type {number} */
        count = 0;
        /** @param {import("./types").Entry} e */
        constructor(e) {this.item = e;}
        size() {return this.item.label.length + this.count;}
        /** @param {string} label */
        static make(label) {return {label};}
    }"#;
    let answer = p.query(&["--stdin", "box.mjs"], src, 0);
    let class = answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|f| f["classes"].as_array().unwrap().first())
        .unwrap();
    let entry = json!({"object":[{"name":"label", "ty":"string", "optional":false}]});
    assert_eq!(class["fields"][0]["shape"], entry);
    assert_eq!(class["fields"][1]["ty"], "number");
    let methods = &class["methods"];
    assert_identifier_span(src, &methods[0]);
    assert_eq!(methods[0]["start"], src.find("constructor(e)").unwrap());
    assert_eq!(methods[0]["parameters"][0]["shape"], entry);
    assert_eq!(methods[1]["returnType"], "number");
    assert_eq!(methods[2]["static"], true);
    assert_eq!(methods[2]["parameters"][0]["ty"], "string");
    assert_eq!(methods[2]["returnShape"], entry);
}

#[test]
fn class_facts_only_include_named_ordinary_implementations() {
    let p = Project::new("class-filter");
    let src = r#"
        declare class Ambient { run(): void; }
        class Generic<T> { value?: T; }
        class Example {
            #private = 0;
            static value = true;
            ["computed"] = 42;
            get prop() {return this.#private;}
            set prop(n: number) {this.#private = n;}
            ["computedMethod"]() {return 1;}
            generic<T>(x:T) {return x;}
            run(x: number): number;
            run(x: number) {return x;}
        }
        class Derived extends Example {}
        const local = class Anonymous { run() {return 1;} };
        function outer() { class Nested {} }
        export default class {}
    "#;
    let answer = p.query(&["--stdin", "filter.ts"], src, 0);
    let classes = answer["files"][0]["classes"].as_array().unwrap();
    assert_eq!(classes.len(), 1, "{classes:?}");
    assert_eq!(classes[0]["name"], "Example");
    assert_eq!(classes[0]["fields"], json!([]));
    let methods = classes[0]["methods"].as_array().unwrap();
    assert_eq!(methods.len(), 1, "{methods:?}");
    assert_eq!(methods[0]["name"], "run");
    assert_eq!(methods[0]["start"], src.find("run(x: number) {").unwrap());
    assert_eq!(methods[0]["returnType"], "number");
}

#[test]
fn locals_use_checked_declaration_types_not_the_initial_branch_or_empty_array() {
    let p = Project::new("locals-imports");
    p.write(
        "types.ts",
        r#"
        export type Reading = { value: number };
        export type Result = {kind:"ok", reading:Reading} | {kind:"error", reason:string};
        export type Mode = 1 | 2;
        export type Maybe = Reading | undefined;
    "#,
    );
    let src = "\u{feff}/* 🧪 \u{fdd0} */\r\n".to_owned()
        + r#"
        import type {Reading, Result, Mode, Maybe} from "./types";
        export function make(r: Reading) {
            const medições: Reading[] = [];
            const result: Result = {kind: "ok", reading:r};
            let mode: Mode = 1;
            let current: Maybe = r;
            let pending: Maybe;
            const copy = r;
            const zero = 0;
            let count = 0;
            const unsafe: unknown = 1;
            const evolving = [];
            return medições;
        }
    "#;
    let answer = p.query(&["--stdin", "observations.ts"], &src, 0);
    let file = answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["path"].as_str().unwrap().ends_with("/observations.ts"))
        .unwrap();
    let locals = file["locals"].as_array().unwrap();
    assert_eq!(locals.len(), 10);
    for local in locals {
        assert_identifier_span(&src, local);
    }
    let reading = json!({"object":[{"name":"value", "ty":"number", "optional":false}]});
    assert_eq!(locals[0]["name"], "medições");
    assert_eq!(
        locals[0]["shape"],
        json!({"array":reading, "readonly":false})
    );
    assert_eq!(locals[0]["shape"], file["functions"][0]["returnShape"]);
    assert_eq!(locals[1]["shape"]["union"].as_array().unwrap().len(), 2);
    let modes = locals[2]["shape"]["union"].as_array().unwrap();
    assert!(modes.contains(&json!({"integer":1})) && modes.contains(&json!({"integer":2})));
    assert_eq!(locals[3]["shape"], json!({"union":[reading,"undefined"]}));
    assert_eq!(locals[4]["shape"], locals[3]["shape"]);
    assert!(
        locals[..5]
            .iter()
            .all(|l| l["annotated"] == true && l["ty"].is_null())
    );
    assert_eq!(locals[5]["shape"], reading);
    assert_eq!(locals[6]["shape"], json!({"integer":0}));
    assert_eq!(locals[7]["ty"], "number");
    assert!(locals[5..8].iter().all(|l| l["annotated"] == false));
    assert_eq!(locals[8]["annotated"], true);
    assert_eq!(locals[9]["annotated"], false);
    for local in &locals[8..] {
        assert!(local["ty"].is_null() && local.get("shape").is_none());
    }
}

#[test]
fn locals_follow_source_order_inside_supported_bodies_only() {
    let p = Project::new("locals-scopes");
    let src = r#"
        const global = 0;
        { let alsoGlobal = 1; }
        function f(xs: number[]) {
            var ignored = 0;
            const [destructured] = xs;
            function nested() { const hidden = 0; }
            class Nested { static run() { let hidden = 1; } }
            const closure = () => { const inside = 2; };
            for (let i = 0, j = 1; i < xs.length; i++) {
                if (xs[i] > 0) { let same = xs[i]; } else { let same = "no"; }
            }
            for (const x of xs) { const twice = 2 * x; }
            switch (xs.length) { case 0: const empty = true; break; default: let other = 2; }
            try { const attempt = 1; } catch (e) { let failed = 0; }
        }
        class C {
            static { const ignored = 3; }
            field = (() => {const hidden = 0; return hidden;})();
            constructor() { const ctor = 1; }
            read() { const method = this.field; return method; }
            static two() { const stat = 2; return stat; }
            get size() { const hidden = 2; return hidden; }
        }
        export const arrow = (x: number) => { let y = x; while (y) { const old = y; y--; } return y; };
    "#;
    let answer = p.query(&["--stdin", "bodies.ts"], src, 0);
    let locals = answer["files"][0]["locals"].as_array().unwrap();
    let names: Vec<_> = locals.iter().map(|l| l["name"].as_str().unwrap()).collect();
    assert_eq!(
        names,
        [
            "closure", "i", "j", "same", "same", "x", "twice", "empty", "other", "attempt",
            "failed", "ctor", "method", "stat", "y", "old"
        ]
    );
    let mut previous = 0;
    for local in locals {
        assert_identifier_span(src, local);
        assert!(local["start"].as_u64().unwrap() > previous);
        previous = local["end"].as_u64().unwrap();
    }
    assert_eq!(locals[3]["ty"], "number");
    assert_eq!(locals[4]["ty"], "string");
    assert_eq!(locals[5]["ty"], "number");
}

#[test]
fn locals_jsdoc_marks_the_declaration_instead_of_casts_and_satisfies() {
    let p = Project::new("locals-jsdoc");
    p.write("types.ts", "export type Reading = { label: string };");
    let src = r#"export function entries() {
        /** @type {import("./types").Reading[]} */
        const xs = [];
        /** @type {"a" | "b"} */
        let tag = "a";
        const cast = /** @type {number} */ (1);
        /** @satisfies {number} */
        const checked = 2;
        /** @type {number} */ let first = 3, second = 4;
        return xs;
    }"#;
    let answer = p.query(&["--stdin", "entries.mjs"], src, 0);
    let locals = answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["path"].as_str().unwrap().ends_with("/entries.mjs"))
        .unwrap()["locals"]
        .as_array()
        .unwrap();
    for local in locals {
        assert_identifier_span(src, local);
    }
    let annotated: Vec<_> = locals
        .iter()
        .map(|l| l["annotated"].as_bool().unwrap())
        .collect();
    assert_eq!(annotated, [true, true, false, false, true, false]);
    assert_eq!(
        locals[0]["shape"],
        json!({"array":{"object":[
        {"name":"label", "ty":"string", "optional":false}
    ]}, "readonly":false})
    );
    assert_eq!(locals[1]["shape"]["union"].as_array().unwrap().len(), 2);
    assert_eq!(locals[2]["ty"], "number");
}

#[test]
fn locals_respect_shape_limits_without_losing_later_bindings() {
    let p = Project::new("locals-bounds");
    let mut src = String::from("type Wide = {");
    for n in 0..65 {
        src += &format!("f{n}:number;");
    }
    src += "}; function first(input:Wide) { const wide:Wide=input; let next=0; }";
    let answer = p.query(&["--stdin", "bounded.ts"], &src, 0);
    let locals = answer["files"][0]["locals"].as_array().unwrap();
    assert_eq!(locals.len(), 2);
    assert_eq!(locals[0]["annotated"], true);
    assert!(locals[0]["ty"].is_null() && locals[0].get("shape").is_none());
    assert_eq!(locals[1]["name"], "next");
    assert_eq!(locals[1]["ty"], "number");
}

#[test]
fn diagnostics_are_bytes_and_overlay_does_not_mutate_an_existing_file() {
    let p = Project::new("diagnostics");
    let source = "\u{feff}/* 🧪 */\r\nexport function wrong(x: string): number { return x; }";
    p.write("file.mts", source);
    let answer = p.query(&["file.mts"], "", 1);
    let diag = &answer["diagnostics"][0];
    assert_eq!(diag["code"], 2322);
    assert_eq!(diag["start"], source.find("return").unwrap());
    assert_eq!(diag["end"], source.find("return").unwrap() + 6);
    assert_eq!(diag["line"], 2);
    assert_eq!(diag["column"], 44);
    let overlay = "export function fixed(x: string) {return x;}";
    let answer = p.query(&["--stdin", "file.mts"], overlay, 0);
    assert_eq!(answer["files"][0]["functions"][0]["returnType"], "string");
    assert_eq!(fs::read_to_string(p.0.join("file.mts")).unwrap(), source);
}

#[test]
fn project_overlay_uses_include_paths_and_unused_checks_without_emitting() {
    let p = Project::new("project-virtual");
    let config = r#"{
      "compilerOptions": {
        "strict":true, "noUnusedLocals":true, "noUnusedParameters":true,
        "paths":{"@units":["./units.ts"]}, "outDir":"out"
      },
      "include":["**/*.sts.ts"]
    }"#;
    p.write("tsconfig.json", config);
    p.write("units.ts", "export type Count = number;");
    let input = "import type {Count} from '@units';\nexport const echo = (n: Count) => n;";
    let args = ["--project", "tsconfig.json", "--stdin", "virtual.sts.ts"];
    let result = p.query(&args, input, 0);
    let file = result["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["path"].as_str().unwrap().ends_with("/virtual.sts.ts"))
        .unwrap();
    assert_eq!(file["root"], true);
    assert_eq!(file["isModule"], true);
    assert_eq!(file["byteLength"], input.len());
    let f = &file["functions"][0];
    assert_eq!(f["parameters"][0]["ty"], "number");
    assert_eq!(f["returnType"], "number");

    let unused = "const local = 1; export const echo = (n: number) => 0;";
    let result = p.query(&args, unused, 1);
    let errors = result["diagnostics"].as_array().unwrap();
    for name in ["local", "n"] {
        assert!(
            errors.iter().any(|e| e["code"] == 6133
                && e["message"]
                    .as_str()
                    .unwrap()
                    .contains(&format!("'{name}'"))),
            "{result}"
        );
    }
    assert!(!p.0.join("virtual.sts.ts").exists());
    assert!(!p.0.join("out").exists());
    assert_eq!(
        fs::read_to_string(p.0.join("tsconfig.json")).unwrap(),
        config
    );
}

const BUFFERS: &[&str] = &["--project", "tsconfig.json", "--buffers"];

fn file<'a>(answer: &'a Value, suffix: &str) -> &'a Value {
    answer["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["path"].as_str().unwrap().ends_with(suffix))
        .unwrap_or_else(|| panic!("missing {suffix}: {answer}"))
}

#[test]
fn project_buffers_share_one_program_and_discover_virtual_directories() {
    let p = Project::new("buffers");
    let config = r#"{
      "compilerOptions":{"strict":true,"outDir":"out"},
      "include":["src/**/*.sts.ts"]
    }"#;
    p.write("tsconfig.json", config);
    fs::create_dir_all(p.0.join("src/left")).unwrap();
    let stale = "export const value: number = false;";
    p.write("src/left/item.sts.ts", stale);
    p.write("src/shared.ts", "export type Count = number;");
    let left = "\u{feff}/* 🌍 */\r\nimport type {Count} from '../right/deep/item.sts';\r\nexport function taille(n: Count) {return n;}";
    let right = "import type {Count as Id} from '../../shared';\nexport type Count = Id;\nexport function read(n: Count) {return n;}";
    let input = json!([
        {"path":"src/left/item.sts.ts", "source":left},
        {"path":"src/right/deep/item.sts.ts", "source":right},
    ]);
    let result = p.query(BUFFERS, &input.to_string(), 0);
    assert_eq!(result["files"].as_array().unwrap().len(), 3, "{result}");
    let a = file(&result, "/left/item.sts.ts");
    let b = file(&result, "/right/deep/item.sts.ts");
    assert_eq!(a["root"], true);
    assert_eq!(b["root"], true);
    assert_eq!(a["isModule"], true);
    assert_eq!(b["isModule"], true);
    assert_eq!(file(&result, "/shared.ts")["root"], false);
    assert_eq!(a["byteLength"], left.len());
    assert_eq!(a["functions"][0]["start"], left.find("taille").unwrap());
    assert_eq!(a["functions"][0]["parameters"][0]["ty"], "number");
    assert_eq!(b["byteLength"], right.len());
    assert_eq!(b["functions"][0]["returnType"], "number");
    assert_eq!(
        fs::read_to_string(p.0.join("src/left/item.sts.ts")).unwrap(),
        stale
    );
    assert!(!p.0.join("src/right").exists());
    assert!(!p.0.join("out").exists());
    assert_eq!(
        fs::read_to_string(p.0.join("tsconfig.json")).unwrap(),
        config
    );
}

#[test]
fn project_module_status_uses_the_compiler_and_its_detection_setting() {
    let p = Project::new("buffers-modules");
    let source = json!([
        {"path":"script.ts","source":"function local() {return 1;}"},
        {"path":"module.ts","source":"export function exposed() {return 2;}"},
    ]);
    for (mode, is_module) in [("legacy", false), ("force", true)] {
        let config = json!({
            "compilerOptions": {"strict":true, "moduleDetection":mode},
            "files":["script.ts","module.ts"],
        });
        p.write("tsconfig.json", &config.to_string());
        let answer = p.query(BUFFERS, &source.to_string(), 0);
        assert_eq!(file(&answer, "/module.ts")["isModule"], true);
        assert_eq!(file(&answer, "/script.ts")["isModule"], is_module);
    }
}

#[test]
fn project_buffers_report_errors_from_the_second_source_without_partial_facts() {
    let p = Project::new("buffers-diagnostics");
    p.write("tsconfig.json", r#"{"files":["a.ts","b.ts"]}"#);
    let b = "\u{feff}import {value} from './a';\r\n/* 🧪 */ export const wrong: string = value;";
    let input = json!([
        {"path":"a.ts","source":"export const value = 42;"},
        {"path":"b.ts","source":b},
    ]);
    let answer = p.query(BUFFERS, &input.to_string(), 1);
    let d = &answer["diagnostics"][0];
    assert_eq!(d["code"], 2322, "{answer}");
    assert!(d["path"].as_str().unwrap().ends_with("/b.ts"));
    let start = b.find("wrong").unwrap();
    assert_eq!(d["start"], start);
    assert_eq!(d["line"], 2);
    assert_eq!(
        d["column"],
        b[..start]
            .rsplit_once('\n')
            .unwrap()
            .1
            .encode_utf16()
            .count()
            + 1
    );
    assert!(!p.0.join("a.ts").exists() && !p.0.join("b.ts").exists());
}

#[test]
fn project_buffers_must_all_be_selected_checked_implementations() {
    let p = Project::new("buffers-checks");
    let query = |name, source| {
        let input = json!([
            {"path":"a.ts","source":"import './b'; export const ok = true;"},
            {"path":name,"source":source},
        ]);
        let answer = p.query(BUFFERS, &input.to_string(), 1);
        let d = &answer["diagnostics"][0];
        assert_eq!(d["code"], 0, "{answer}");
        assert!(d["path"].as_str().unwrap().ends_with(name), "{answer}");
        d["message"].as_str().unwrap().to_string()
    };
    p.write("tsconfig.json", r#"{"files":["a.ts"]}"#);
    assert!(query("b.ts", "export const value = 1;").contains("root files"));
    p.write("tsconfig.json", r#"{"files":["a.ts","b.ts"]}"#);
    assert!(query("b.ts", "// @ts-nocheck\nexport const value = 1;").contains("checked sources"));
    p.write("tsconfig.json", r#"{"files":["a.ts","b.d.ts"]}"#);
    assert!(
        query("b.d.ts", "export declare const value: number;")
            .contains("checked source implementation")
    );
    p.write(
        "tsconfig.json",
        r#"{"compilerOptions":{"allowJs":true,"checkJs":false},"files":["a.ts","b.js"]}"#,
    );
    assert!(query("b.js", "export const value = 1;").contains("checked sources"));
}

#[test]
fn malformed_project_buffers_do_not_start_a_compilation() {
    let p = Project::new("buffers-invalid");
    p.write("tsconfig.json", r#"{"include":["*.ts"]}"#);
    let args = [&["--shakeits-facts"][..], BUFFERS].concat();
    for input in [
        "",
        "[",
        "{}",
        "[]",
        "[null]",
        r#"[{"path":"a.ts"}]"#,
        r#"[{"path":"a.ts","source":1}]"#,
        r#"[{"path":"a.ts","source":"","extra":""}]"#,
        r#"[{"path":"","source":""}]"#,
        r#"[{"path":"a.ts","source":""},{"path":"b.sts","source":""}]"#,
        r#"[{"path":"a.ts","source":""},{"path":"folder/../a.ts","source":""}]"#,
        r#"[{"path":"src/a.ts","source":""},{"path":"src\\a.ts","source":""}]"#,
        r#"[{"path":"a.ts","source":""},{"path":"a.ts/b.ts","source":""}]"#,
        r#"[{"path":"a.ts/b.ts","source":""},{"path":"a.ts","source":""}]"#,
    ] {
        let out = p.invoke(&args, input, 2);
        assert!(out.stdout.is_empty() && !out.stderr.is_empty(), "{out:?}");
    }
    let duplicate = json!([
        {"path":"a.ts","source":"export const value = 1;"},
        {"path":p.0.join("a.ts"),"source":"export const value = 2;"},
    ]);
    let out = p.invoke(&args, &duplicate.to_string(), 2);
    assert!(String::from_utf8_lossy(&out.stderr).contains("duplicate source buffer path"));
    if cfg!(any(windows, target_os = "macos")) {
        let case_only = r#"[{"path":"a.ts","source":""},{"path":"A.ts","source":""}]"#;
        assert!(p.invoke(&args, case_only, 2).stdout.is_empty());
    }
    let bad_utf8 = p.invoke_bytes(&args, b"[{\"path\":\"a.ts\",\"source\":\"\xff\"}]", 2);
    assert!(bad_utf8.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad_utf8.stderr).contains("UTF-8"));
    for flags in [
        &["--shakeits-facts", "--buffers"][..],
        &[
            "--shakeits-facts",
            "--project",
            "tsconfig.json",
            "--buffers",
            "a.ts",
        ],
        &[
            "--shakeits-facts",
            "--project",
            "tsconfig.json",
            "--buffers",
            "--watch",
        ],
    ] {
        assert!(p.invoke(flags, "", 2).stdout.is_empty());
    }
}

#[test]
fn project_errors_locate_the_original_import_in_utf16_and_bytes() {
    let p = Project::new("project-diagnostics");
    p.write("tsconfig.json", r#"{"files":["root.ts"]}"#);
    p.write("root.ts", "export const saved = 1;");
    let imported = "export const ok = 1;\r\n/* 🧪 */ export const wrong: number = true;";
    p.write("other.ts", imported);
    let answer = p.query(
        &["--project", "tsconfig.json", "--stdin", "root.ts"],
        "import './other'; export const input = 0;",
        1,
    );
    let d = &answer["diagnostics"][0];
    assert_eq!(d["code"], 2322);
    assert!(d["path"].as_str().unwrap().ends_with("/other.ts"));
    let start = imported.find("wrong").unwrap();
    assert_eq!(d["start"], start);
    assert_eq!(d["end"], start + "wrong".len());
    assert_eq!(d["line"], 2);
    let prefix = imported[..start].rsplit_once('\n').unwrap().1;
    assert_eq!(d["column"], prefix.encode_utf16().count() + 1);
    assert_eq!(
        fs::read_to_string(p.0.join("root.ts")).unwrap(),
        "export const saved = 1;"
    );
}

#[test]
fn project_overlay_requires_a_selected_checked_source() {
    let p = Project::new("selection");
    let input = "export function f() {return 1;}";
    p.write("root.ts", "import './excluded';");
    p.write(
        "tsconfig.json",
        r#"{"include":["*.ts"],"exclude":["excluded.ts"]}"#,
    );
    let query = |file| p.query(&["--project", "tsconfig.json", "--stdin", file], input, 1);
    // Imports can still pull an excluded file into the compiler program.
    // The overlay must independently satisfy the requested root selection.
    let result = query("excluded.ts");
    assert_eq!(result["diagnostics"][0]["code"], 0);
    assert!(
        result["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("root files")
    );
    p.write("tsconfig.json", r#"{"files":["root.ts"]}"#);
    query("missing.ts");
    p.write(
        "tsconfig.json",
        r#"{"compilerOptions":{"allowJs":true,"checkJs":false},"files":["input.js"]}"#,
    );
    let result = query("input.js");
    assert_eq!(result["diagnostics"][0]["code"], 0);
    p.write(
        "tsconfig.json",
        r#"{"files":["root.ts"],"references":[{"path":"./elsewhere"}]}"#,
    );
    query("root.ts");
    let out = p.invoke(
        &[
            "--shakeits-facts",
            "--project",
            "tsconfig.json",
            "--stdin",
            "root.ts",
            "--watch",
        ],
        "",
        2,
    );
    assert!(out.stdout.is_empty());
}

#[test]
fn explicit_project_paths_are_data_and_config_errors_have_locations() {
    let p = Project::new("named project");
    let args = ["--project", "@project.json", "--stdin", "--watch.ts"];
    p.write("@project.json", r#"{"files":["--watch.ts"]}"#);
    let answer = p.query(&args, "export const ok = () => true;", 0);
    assert_eq!(answer["files"][0]["functions"][0]["returnType"], "boolean");
    p.write("@project.json", "{\n\"files\": [}");
    let diagnostics = p.query(&args, "", 1);
    assert!(
        diagnostics["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == 1137 && d["line"] == 2 && d["column"] == 11),
        "{diagnostics}"
    );
}

#[test]
fn jsdoc_and_old_plain_text_mode() {
    let p = Project::new("javascript");
    let source = "/** @param {boolean} flag */ function invert(flag) { return !flag; }";
    let answer = p.query(&["--stdin", "file.mjs"], source, 0);
    let f = &answer["files"][0]["functions"][0];
    assert_eq!(f["parameters"][0]["ty"], "boolean");
    assert_eq!(f["returnType"], "boolean");
    p.write("bad.ts", "const bad: number = true;");
    // Normal tsc uses its own exit status for a type error.
    let out = p.invoke(&["bad.ts", "--ignoreConfig"], "", 2);
    assert!(
        String::from_utf8(out.stdout)
            .unwrap()
            .contains("error TS2322:")
    );
}

#[test]
fn unresolved_import_and_global_diagnostics_do_not_leak_recovery_types() {
    let p = Project::new("missing");
    let src = "import type {N} from './missing'; function f(n: N) { return n; }";
    let result = p.query(&["--stdin", "missing-import.ts"], src, 1);
    assert_eq!(result["diagnostics"][0]["code"], 2307);
    let result = p.query(&["--project", "nonexistent.json"], "", 1);
    let d = &result["diagnostics"][0];
    assert_eq!(d["code"], 5058);
    assert!(d["path"].is_null() && d["start"].is_null() && d["end"].is_null());
}

#[test]
fn refuses_weakened_settings_suppressions_and_arbitrary_flags() {
    let p = Project::new("strict");
    p.write("main.ts", "function f() { return 1; }");
    for settings in [
        r#""strictNullChecks":false"#,
        r#""noCheck":true"#,
        r#""plugins":[{"name":"unsupported"}]"#,
        r#""incremental":true"#,
    ] {
        p.write(
            "tsconfig.json",
            &format!(r#"{{"compilerOptions":{{{settings}}},"files":["main.ts"]}}"#),
        );
        p.query(&["--project", "tsconfig.json"], "", 1);
    }
    for directive in ["@ts-nocheck", "@ts-ignore"] {
        p.query(
            &["--stdin", "a.ts"],
            &format!("// {directive}\nconst a: string = 1;"),
            1,
        );
    }
    let out = p.invoke(&["--shakeits-facts", "main.ts", "--watch"], "", 2);
    assert!(out.stdout.is_empty());
}
