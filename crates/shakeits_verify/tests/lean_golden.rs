//! Golden test: obligation 8 of `max` in examples/loops.sts as Lean.
//! Regenerate with `UPDATE_GOLDEN=1 cargo test -p shakeits_verify --test lean_golden`.

use shakeits_syntax::{Lang, parse_module_as};
use shakeits_verify::{plan, theorem_name, to_lean};

const GOLDEN: &str = "tests/golden/max_8.lean";

#[test]
fn max_obligation_8_matches_golden() {
    let src = include_str!("../../../examples/loops.sts");
    let module = parse_module_as(src, Lang::ShakeTs);
    let f = plan(&module)
        .into_iter()
        .find(|f| f.name == "max")
        .expect("max is verified");
    let obs = f.obligations.expect("max lowers");
    let ob = &obs[7];
    let text = to_lean(
        ob,
        &theorem_name("max", 8),
        "Z3 could not decide this obligation.",
    )
    .expect("translates");
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN);
    if std::env::var_os("UPDATE_GOLDEN").is_some() {
        std::fs::write(&path, &text).unwrap();
    }
    assert_eq!(text, std::fs::read_to_string(&path).unwrap());
}

#[test]
fn every_example_obligation_translates() {
    for src in [
        include_str!("../../../examples/loops.sts"),
        include_str!("../../../examples/safe_index.sts"),
        include_str!("../../../examples/abs_clamp.sts"),
        include_str!("../../../examples/bugs.sts"),
        include_str!("../../../examples/objects.sts"),
        include_str!("../../../examples/strings2.sts"),
    ] {
        let module = parse_module_as(src, Lang::ShakeTs);
        for f in plan(&module) {
            for (i, ob) in f.obligations.into_iter().flatten().enumerate() {
                // Strings have no Lean translation yet (DESIGN A19): the
                // export must refuse them with an error, not a bad theorem.
                if ob.script.contains(" String)") {
                    let err = to_lean(&ob, &theorem_name(&f.name, i + 1), "").unwrap_err();
                    assert!(err.to_string().contains("String"), "{err}");
                    continue;
                }
                let t = to_lean(&ob, &theorem_name(&f.name, i + 1), "").unwrap_or_else(|e| {
                    panic!("{} #{}: {e}\n{}", f.name, i + 1, ob.script);
                });
                assert!(t.ends_with(":= by\n  sorry\n"));
            }
        }
    }
}
