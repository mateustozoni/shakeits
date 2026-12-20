//! The command must not report success or replace a proof without Lean.

use std::fs;
use std::process::Command;

use serde_json::Value;
use shakeits_verify::{plan, theorem_name, to_lean, write_theorem};

#[test]
fn case_distinct_exports_survive_reordering_and_check_back() {
    let dir = std::env::temp_dir().join(format!("shakeits-case-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let upper = "@ensures result === 1\nfunction Label(): number { return 1; }\n";
    let lower = "@ensures result === 2\nfunction label(): number { return 2; }\n";
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_shakeits"))
            .current_dir(&dir)
            .env("PATH", &dir)
            .args(args)
            .output()
            .unwrap();
        serde_json::from_slice::<Value>(&out.stdout).expect("JSON output")
    };
    for src in [format!("{upper}{lower}"), format!("{lower}{upper}")] {
        fs::write(dir.join("case.sts"), src).unwrap();
        // Export every obligation, even without Z3 or Lake on PATH.
        run(&[
            "check",
            "--json",
            "--lean-all",
            "--emit-lean",
            "proofs",
            "--emit-smt",
            "smt",
            "case.sts",
        ]);
        for (sub, ext) in [("proofs/Obligations", "lean"), ("smt", "smt2")] {
            let folder = dir.join(sub);
            assert_eq!(fs::read_dir(&folder).unwrap().count(), 2);
            for stem in ["Label_1", "label_1_2"] {
                assert!(folder.join(format!("{stem}.{ext}")).is_file());
            }
        }
        let r = run(&["lean", "check", "--json", "proofs", "case.sts"]);
        assert_eq!(r["summary"]["sorry"], 2, "{r}");
        assert_eq!(r["summary"]["rejected"], 0, "{r}");
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn lean_prove_without_lake_leaves_all_exports_untouched() {
    let src = include_str!("../../../examples/lean.sts");
    let dir = std::env::temp_dir().join(format!("shakeits-lean-cli-{}", std::process::id()));
    let project = dir.join("proofs");
    let mut originals = Vec::new();
    for f in plan(&shakeits_syntax::parse_module(src)) {
        for (i, ob) in f.obligations.unwrap().iter().enumerate() {
            let name = theorem_name(&f.name, i + 1);
            let export = to_lean(
                ob,
                &name,
                "Z3 proved this obligation; exported for completeness.",
            )
            .unwrap();
            write_theorem(&project, &name, &export).unwrap();
            originals.push((project.join(format!("Obligations/{name}.lean")), export));
        }
    }
    assert_eq!(originals.len(), 3);
    fs::write(dir.join("input.sts"), src).unwrap();
    let run = |action: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_shakeits"))
            .current_dir(&dir)
            .env("PATH", &dir)
            .args(["lean", action, "--json", "proofs", "input.sts"])
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.status.success(), json["ok"].as_bool().unwrap());
        json
    };
    let r = run("prove");
    assert_eq!(r["ok"], false);
    assert_eq!(r["lean_available"], false);
    assert_eq!(r["summary"]["generated"], 0);
    assert_eq!(r["summary"]["proved"], 0);
    assert_eq!(r["summary"]["unchecked"], 3);
    let r = run("check");
    assert_eq!(r["ok"], true);
    assert_eq!(r["summary"]["sorry"], 3);
    for (path, text) in originals {
        assert_eq!(fs::read_to_string(&path).unwrap(), text);
        fs::remove_file(path).unwrap();
    }
    fs::remove_file(dir.join("input.sts")).unwrap();
    fs::remove_dir(project.join("Obligations")).unwrap();
    fs::remove_dir(project).unwrap();
    fs::remove_dir(dir).unwrap();
}
