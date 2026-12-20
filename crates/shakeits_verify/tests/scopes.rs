//! Block-local names must not escape into the symbolic continuation.
use shakeits_verify::{Options, Verdict, check, plan_with};
use std::path::Path;

fn reject_escaped(name: &str, src: &str) {
    let module = shakeits_syntax::parse_module(src);
    assert!(module.errors.is_empty(), "{src}: {:?}", module.errors);
    for float in [false, true] {
        let err = plan_with(&module, Options { float })
            .remove(0)
            .obligations
            .unwrap_err();
        assert!(err.message.contains(name), "{src}\n{err:?}");
    }
}

#[test]
fn outer_names_cannot_capture_locals_on_fallthrough() {
    reject_escaped(
        "fee",
        r#"const fee = 3;
/** @ensures result === (premium ? 14 : 0) */
export function charge(premium: boolean): number {
  let subtotal = 0;
  if (premium) { const fee = 7; subtotal += fee; } else { return 0; }
  return subtotal + fee;
}"#,
    );
    for stmt in [
        "{ const fee = 7; }",
        "if (true) { const fee = 7; } else { return 0; }",
        "if (false) { return 0; } else { const fee = 7; }",
        "switch (1) { case 1: { const fee = 7; break; } default: return 0; }",
        "switch (1) { default: const fee = 7; }",
        "{ const a = [7]; const fee = a.pop(); }",
        "for (let fee = 7; false; fee++) {}",
        "for (let fee = 7; true; fee++) { break; }",
    ] {
        let src = format!(
            "const fee = 3;\n@ensures result === 7\nfunction f():number {{ {stmt} return fee; }}"
        );
        reject_escaped("fee", &src);
    }
}

#[test]
fn loop_update_and_writes_cannot_see_body_locals() {
    for stmt in [
        "{ let fee = 7; } fee++;",
        "for (let i = 0; i < 1; i += fee) { const fee = 1; continue; }",
        "for (let i = 0; i < 1; i += fee) { const fee = 1; }",
        "{ const xs = [1]; } xs.push(3);",
    ] {
        let src = format!(
            "let fee = 3; const xs = [1];\n@verify\nfunction f():number {{ {stmt} return 1; }}"
        );
        reject_escaped(if stmt.contains("xs") { "xs" } else { "fee" }, &src);
    }
}

#[test]
fn outer_mutations_survive_and_sibling_blocks_can_reuse_names() {
    let src = r#"@ensures result === 10
function total(): number {
    let subtotal = 0;
    { const fee = 7; subtotal += fee; }
    { const fee = 3; subtotal += fee; }
    return subtotal;
}
@ensures result === 7
function last(): number {
    const ys = [3];
    { const xs = [7]; ys.push(xs[0]); }
    { const xs = [2]; xs.push(4); }
    return ys[1];
}
@ensures result === 9
function loop(): number {
    for (let i = 0; false; i++) {}
    let i = 9;
    return i;
}"#;
    let m = shakeits_syntax::parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    let plans = plan_with(&m, Options { float: false });
    assert_eq!(plans.len(), 3);
    for f in plans {
        let obs = f.obligations.unwrap();
        assert!(!obs.is_empty());
        for ob in obs {
            match check(&ob, Path::new("z3"), 10) {
                Verdict::Proved => {}
                Verdict::Unknown(d) if d.contains("could not run") => {}
                v => panic!("{}: {v:?}", ob.script),
            }
        }
    }
}
