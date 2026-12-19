//! Native contracts must mean the same thing to check, build, strict mode,
//! type checking, and context tooling.
use shakeits_syntax::{
    Lang, build, contracts::strip_native, parse_for_context, parse_module, sites::contract_sites,
    strict::strict_findings, try_build,
};

#[test]
fn only_real_tokens_can_start_a_clause() {
    let prefix = r#"// /* not a comment opener
const url = "https://example.org/*";
const pattern = /[/*`'"]/;
const ratio = 9 / 3 / 2;
const text = 'first\
@pre ignored\
@context ignored\
last';
const nested = `first
@requires ignored
${(() => { return `inner
@context fake
@verify
@end
${/[}`]/.test("}") ? "}" : "{"}`; })()}
@invariant ignored
@ensures ignored`;
/* not a contract
@context no closing marker
@requires ignored */
"#;
    let src = format!(
        "{prefix}@pre x > 0\n@post result === x\nexport function id(x: number): number {{ return x; }}\n"
    );
    let ts = try_build(&src).unwrap();
    assert!(ts.starts_with(prefix), "{ts}");
    let m = parse_module(&src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(m.docs.len(), 1);
    assert!(m.docs[0].context.is_none());
    assert_eq!(m.docs[0].requires, ["x > 0"]);
    assert_eq!(m.docs[0].ensures, ["result === x"]);
    let sites = contract_sites(&src, Lang::ShakeTs);
    assert_eq!(sites.ts_source, ts);
    assert_eq!(sites.sites.len(), 1);
    assert_eq!(
        sites.sites[0].requires,
        vec![("x > 0".into(), prefix.lines().count() as u32 + 1)]
    );
    assert!(strict_findings(&src, Lang::ShakeTs).is_empty());
}

#[test]
fn multiline_boundaries_follow_the_expression() {
    let src = r#"@requires s !== "a[(" && // unmatched ),
  /* ( */ s !== "'"
  && s !== "/*"
/* ordinary comment */
@ensures result === `left
@requires text
right`
// another ordinary comment
export function f(s: string): string { return s; }
"#;
    let m = parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(
        m.docs[0].requires[0],
        "s !== \"a[(\" && // unmatched ),\n  /* ( */ s !== \"'\"\n  && s !== \"/*\""
    );
    assert_eq!(
        m.docs[0].ensures,
        ["result === `left\n@requires text\nright`"]
    );
    let ts = try_build(src).unwrap();
    assert!(ts.contains("/* ordinary comment */"));
    assert!(ts.contains("// another ordinary comment"));
    assert!(!ts.contains('@'));
    assert_eq!(ts.len(), src.len());
}

#[test]
fn a_measure_alone_opts_in_only_when_attached_to_a_function() {
    for tag in ["@decreases n", "/** @decreases n */"] {
        let src = format!("{tag}\nfunction recurse(n: number): number {{ return recurse(n); }}");
        let m = parse_module(&src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert!(m.functions[0].verify);
        assert!(m.functions[0].decreases.is_some());
    }
    for tag in ["@decreases n", "// @decreases n"] {
        let src = format!("function unverified(n: number): void {{\n{tag}\nwhile (false) {{}}\n}}");
        let m = parse_module(&src);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert!(!m.functions[0].verify);
        assert!(m.functions[0].decreases.is_none());
    }
}

#[test]
fn annotations_do_not_change_the_owner_of_else() {
    let src = "@verify\nfunction f(x: boolean): void {\n  if (x)\n    @invariant true\n    while (false) {}\n  else {}\n}";
    let ts = try_build(src).unwrap();
    assert_eq!(
        ts,
        src.replace("@verify", "       ")
            .replace("@invariant true", &" ".repeat("@invariant true".len()))
    );
    let m = parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert!(m.functions[0].body.is_ok());
    let invalid = src.replace("if (x)", "");
    assert!(try_build(&invalid).is_err());
    assert!(parse_for_context(&invalid, Lang::ShakeTs).is_err());
}

#[test]
fn crlf_bom_and_unicode_keep_byte_offsets() {
    let src = "\u{feff}@requires s !== \"🌎\"\r\n\t@ensures result ===\r\n  s\r\nexport function id(s: string): string { return s; }";
    let stripped = strip_native(src);
    assert!(stripped.errors.is_empty(), "{:?}", stripped.errors);
    let decl = src.find("export").unwrap();
    assert_eq!(stripped.contracts[&(decl as u32)].ensures[0].1, 2);
    for ts in [&stripped.source, &stripped.built] {
        assert_eq!(ts.len(), src.len());
        assert_eq!(ts.matches("\r\n").count(), 3);
        assert!(ts.starts_with('\u{feff}'));
        assert_eq!(&ts[decl..], &src[decl..]);
    }
    assert_eq!(parse_module(src).docs[0].line, 4);
}

#[test]
fn decorators_and_non_verifiable_types_survive_build() {
    let prefix = "@component\nexport class App {\n  @verify()\n  method() {}\n}\n@requires('a')\nclass Config {}\n@verify\nclass Client {}\n";
    let body = "export function id<T>(x: T): T { return x; }";
    let src = format!("{prefix}@ensures result === x\n{body}");
    let ts = try_build(&src).unwrap();
    assert!(ts.starts_with(prefix));
    assert!(ts.ends_with(body));
    assert!(parse_module(&src).functions.is_empty());
    assert_eq!(
        parse_for_context(&src, Lang::ShakeTs).unwrap().docs[0].name,
        "id"
    );
}

#[test]
fn default_export_and_stacked_decorators() {
    let prefix = "@verify\n@other\nexport class App {\n @requires(opts)\n f() {}\n}\n@requires (rule)\nclass C {}\n";
    let src = format!("{prefix}@verify\nexport default function f(): number {{ return 1; }}");
    let ts = try_build(&src).unwrap();
    assert!(ts.starts_with(prefix));
    let m = parse_module(&src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(m.functions.len(), 1);
    assert!(m.functions[0].verify);
}

#[test]
fn class_invariants_constructors_and_methods_have_distinct_targets() {
    let src = r#"@invariant (this.n >= 0)
export class Count {
  n: number;
  @requires (n >= 0)
  constructor(n: number) { this.n = n; }
  @ensures result ===
    this.n
  read(): number { return this.n; }
  @verify
  static zero(): number { return 0; }
}"#;
    let m = parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    let names: Vec<_> = m.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["Count.constructor", "Count.read", "Count.zero"]);
    assert!(m.functions.iter().all(|f| f.verify));
    assert_eq!(m.functions[0].requires[0].line, 4);
    assert_eq!(m.functions[1].ensures.len(), 2);
    let ts = try_build(src).unwrap();
    assert_eq!(ts.len(), src.len());
    assert!(!ts.contains('@'));
    assert!(ts.contains("static zero(): number"));
}

#[test]
fn malformed_or_misplaced_annotations_fail_without_rewriting_source() {
    let f = "function f(): number { return 1; }";
    for src in [
        "@verify".to_owned(),
        "@requires true\n// EOF".to_owned(),
        "@context never closed".to_owned(),
        "@end".to_owned(),
        "class C {\n@requires true\nx: number;\n}".to_owned(),
        "class C {\n@decreases n\nf(n: number): number { return n; }\n}".to_owned(),
        "class C {\n@ensures true &&\nstatic f(): number { return 1; }\n}".to_owned(),
        format!("@context\nfirst\n{f}\n@context\nsecond\n@end\nfunction g() {{}}"),
        "@context\nTest\n@end".to_owned(),
        format!("@verify extra\n{f}"),
        format!("@ensures (result === 1\n{f}"),
        format!("@ensures true &&\n@requires true\n{f}"),
        format!("@requires\n{f}\nfunction g() {{}}"),
        format!("@requires x +\n{f}\nfunction g() {{}}"),
        format!("@invariant true\n{f}"),
        format!("@decreases 1\n@decreases 2\n{f}"),
        format!("@requires true\nconst x = 1;\n{f}"),
        "@verify\nfunction f(): void {\n @ensures true\n while (true) {}\n}".to_owned(),
    ] {
        let m = parse_module(&src);
        assert!(!m.errors.is_empty(), "{src}");
        assert!(try_build(&src).is_err(), "{src}");
        assert!(parse_for_context(&src, Lang::ShakeTs).is_err(), "{src}");
        assert_eq!(build(&src), src);
    }
}

#[test]
fn jsdoc_preserves_line_comments_and_intervening_blank_lines() {
    let src = "/**\n * @requires x > 0 && // whole numbers only\n *\n *   Number.isInteger(x)\n */\nfunction id(x: number): number { return x; }";
    let m = parse_module(src);
    assert!(m.errors.is_empty(), "{:?}", m.errors);
    assert_eq!(
        m.docs[0].requires[0],
        "x > 0 && // whole numbers only\n\nNumber.isInteger(x)"
    );
}
