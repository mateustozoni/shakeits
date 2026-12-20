//! Exercise the distributed program boundary. The port supports one compilation
//! per process, so tests never call its global program APIs in the test runner.

use serde_json::{Value, json};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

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
        let mut child = Command::new(env!("CARGO_BIN_EXE_shakeits-tsc"))
            .current_dir(&self.0)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        out
    }

    fn query(&self, args: &[&str], input: &str, code: i32) -> Value {
        let args = [&["--shakeits-facts"][..], args].concat();
        let out = self.invoke(&args, input, code);
        let answer: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(answer["version"], 1);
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
