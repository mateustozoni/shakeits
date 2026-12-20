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
        include_str!("../../../examples/strings.sts"),
        include_str!("../../../examples/strings2.sts"),
        include_str!("../../../examples/lean_strings.sts"),
    ] {
        let module = parse_module_as(src, Lang::ShakeTs);
        for f in plan(&module) {
            for (i, ob) in f.obligations.into_iter().flatten().enumerate() {
                // Require an explicit error on the remaining A27 operations,
                // even when they only occur in a hypothesis.
                if ["str.replace", "str.from_int", "re.union", "re.++"]
                    .iter()
                    .any(|op| ob.script.contains(op))
                {
                    let err = to_lean(&ob, &theorem_name(&f.name, i + 1), "").unwrap_err();
                    assert!(err.contains("unsupported") && err.contains("str."), "{err}");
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

#[test]
fn lean_keeps_utf16_literal_type_distinct_from_the_replacement_character() {
    for (lang, src) in [
        (
            Lang::ShakeTs,
            r#"@ensures result === "\uFFFD"
const typed = (x: "\uD800"): string => x;"#,
        ),
        (
            Lang::JavaScript,
            r#"/**
 * @param {"\uD800"} x
 * @returns {string}
 * @ensures result === "\uFFFD"
 */
function typed(x) { return x; }"#,
        ),
    ] {
        let module = parse_module_as(src, lang);
        assert!(module.errors.is_empty(), "{:?}", module.errors);
        let obs = plan(&module).remove(0).obligations.unwrap();
        assert_eq!(obs.len(), 1);
        let lean = to_lean(&obs[0], "typed_1", "").unwrap();
        assert!(lean.contains("(h1 : (p_x = ([55296] : List ℕ)))"), "{lean}");
        assert!(
            lean.contains(": (p_x = ([65533] : List ℕ)) := by"),
            "{lean}"
        );
    }
}

#[test]
fn lean_string_smoke_covers_utf16_and_search() {
    let src = include_str!("../../../examples/lean_strings.sts");
    let module = parse_module_as(src, Lang::ShakeTs);
    assert!(module.errors.is_empty(), "{:?}", module.errors);
    let mut files = Vec::new();
    for f in plan(&module) {
        for (i, ob) in f.obligations.unwrap().iter().enumerate() {
            let name = theorem_name(&f.name, i + 1);
            let file = to_lean(ob, &name, "").unwrap();
            let statement = shakeits_verify::statement_of(&file, &name).unwrap();
            assert!(statement.ends_with(')'), "{statement}");
            files.push((name, statement));
        }
    }
    assert_eq!(files.len(), 6);
    let theorem = |name: &str| &files.iter().find(|(n, _)| n == name).unwrap().1;
    assert!(theorem("emojiWidth_1").contains("List.length ([55357, 56832] : List ℕ)"));
    assert!(theorem("leadingUnit_2").ends_with("= ([55357] : List ℕ))"));
    assert!(theorem("exclaim_1").contains("p_s ++ ([33] : List ℕ)"));
    assert!(theorem("firstMatch_1").contains("List.find?"));
    let split = theorem("fieldCount_1");
    assert!(split.contains("ℤ → List ℕ") && split.contains("ℤ → ℤ"));
}
