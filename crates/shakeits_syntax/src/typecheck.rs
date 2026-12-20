//! Check contracts with an ordinary TypeScript checker. In a temporary copy,
//! inject uncalled, boolean-returning arrows where the parameters, generics,
//! this and loop variables already have their real types. Nothing is emitted
//! or executed. Only errors inside a clause are diagnostics for the user.

use crate::sites::{ContractSite, InvariantSite, Position, contract_sites};
use crate::{Lang, LineIndex};
use std::collections::HashMap;
use std::ops::Range;

const PROBE_PREFIX: &str = "(0).";
const PROBE: &str = "__shakeits_typecheck_probe";
const MISSING_PROBE: &str = "no type-check probe diagnostic (check the checker and @ts-nocheck)";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractDiagnostic {
    /// 1-based line and UTF-16 column in the original file.
    pub line: u32,
    pub column: u32,
    pub clause_kind: &'static str,
    pub clause: String,
    pub function: String,
    pub code: u32,
    pub message: String,
}

#[derive(Clone, Debug)]
struct Region {
    lines: Range<u32>,
    orig_line: u32,
    /// Padding before each clause line (indentation, JSDoc stars, tag).
    offsets: Vec<u32>,
    kind: &'static str,
    clause: String,
    function: String,
}

#[derive(Clone, Debug, Default)]
pub struct Synthetic {
    pub source: String,
    regions: Vec<Region>,
    generated: Vec<Range<u32>>,
    line: u32,
}

impl Synthetic {
    pub fn is_empty(&self) -> bool {
        self.regions.is_empty()
    }

    fn push(&mut self, text: &str) {
        self.line += text.matches('\n').count() as u32;
        self.source.push_str(text);
    }

    fn predicate(
        &mut self,
        original: &[&str],
        js: bool,
        name: &str,
        kind: &'static str,
        (text, line): &(String, u32),
        result: Option<&str>,
    ) {
        let prefix = match (kind, js, result) {
            ("requires", _, _) => "__shakeits_requires((\n".to_owned(),
            (_, false, None) => "void ((): boolean => (\n".to_owned(),
            (_, false, Some(ty)) => format!("void ((result: {ty}): boolean => (\n"),
            (_, true, None) => "void (/** @returns {boolean} */ () => (\n".to_owned(),
            (_, true, Some(ty)) => {
                format!("void (/** @param {{{ty}}} result @returns {{boolean}} */ (result) => (\n")
            }
        };
        self.push(&prefix);
        let first = self.line;
        let rows = original
            .get(line.saturating_sub(1) as usize..)
            .unwrap_or_default();
        let source_text = clause_text(text, rows);
        let offsets = source_text
            .split('\n')
            .enumerate()
            .map(|(i, row)| {
                let raw = rows.get(i).copied().unwrap_or("");
                let start = raw.rfind(row.trim_end_matches('\r')).unwrap_or(0);
                raw[..start].encode_utf16().count() as u32
            })
            .collect();
        self.push(&source_text);
        self.regions.push(Region {
            lines: first..self.line + 1,
            orig_line: *line,
            offsets,
            kind,
            clause: text.clone(),
            function: name.to_owned(),
        });
        // Always end a line comment in the last row of the clause.
        self.push("\n))");
    }

    /// A positive control. A successful no-op command, a file suppressed by
    /// @ts-nocheck or a checker skipping semantic analysis cannot certify a file.
    pub fn checker_input(&self) -> String {
        format!("{}{PROBE_PREFIX}{PROBE};\n", self.source)
    }

    /// Map compiler errors for this file's in-memory [Self::checker_input].
    /// The caller checks paths and handles errors in dependencies. Each entry
    /// carries a zero-based UTF-8 byte offset, TypeScript code and message.
    /// The typed pass checks the unmodified program first. Only the probe
    /// and unused synthetic declarations are expected outside a clause.
    pub fn checked_overlay(
        &self,
        diagnostics: &[(usize, u32, String)],
    ) -> Result<Vec<ContractDiagnostic>, String> {
        let index = LineIndex::new(&self.source);
        let mut mapped = Vec::new();
        let mut probe = false;
        for (start, code, message) in diagnostics {
            if *start == self.source.len() + PROBE_PREFIX.len()
                && *code == 2339
                && message.contains(PROBE)
            {
                if probe {
                    return Err("duplicate type-check probe diagnostic".into());
                }
                probe = true;
                continue;
            }
            if *start >= self.source.len() || !self.source.is_char_boundary(*start) {
                return Err(format!(
                    "invalid contract checker offset {start} for TS{code}: {message}"
                ));
            }
            let line =
                index.line(u32::try_from(*start).map_err(|_| "contract checker offset overflow")?);
            let first = index.starts[line as usize - 1] as usize;
            let column = self.source[first..*start].encode_utf16().count() as u32 + 1;
            let diagnostic = Diagnostic {
                path: "",
                line,
                column,
                code: *code,
                message,
            };
            if let Some(d) = self.map(&diagnostic) {
                mapped.push(d);
            } else if *code == 6133 && self.generated.iter().any(|r| r.contains(&line)) {
                // A predicate need not mention `result`. Its wrapper and the
                // helper declarations have no callers in the user program.
                // Keep all TS6133 errors in real source and in predicates.
                continue;
            } else {
                return Err(format!(
                    "unexpected diagnostic outside a contract at byte {start}: TS{code}: {message}"
                ));
            }
        }
        if !probe {
            return Err(MISSING_PROBE.into());
        }
        Ok(mapped)
    }

    /// Validate the complete plain-text checker response, including the
    /// deliberate TS2339 at the very end of the temporary file.
    pub fn checked_diagnostics(
        &self,
        filename: &str,
        output: &str,
    ) -> Result<Vec<ContractDiagnostic>, String> {
        let mut probe = false;
        let mut diagnostics = Vec::new();
        let mut generated_error = None;
        for row in output.lines() {
            let Some(d) = parse_line(row.trim_start()) else {
                if row.trim().is_empty()
                    || (row.starts_with(char::is_whitespace)
                        && !row.trim_start().starts_with("error TS"))
                {
                    continue; // Indented continuation of a diagnostic.
                }
                return Err(row.to_owned());
            };
            if d.path.rsplit(['/', '\\']).next() != Some(filename) {
                return Err(row.to_owned());
            }
            if d.line == self.line && d.code == 2339 && d.message.contains(PROBE) {
                probe = true;
            } else if let Some(mapped) = self.map(&d) {
                diagnostics.push(mapped);
            } else if self.generated.iter().any(|r| r.contains(&d.line)) || d.line >= self.line {
                // Report an unresolved original import first even if a
                // generated return annotation also failed to type-check.
                generated_error.get_or_insert(row);
            } else if matches!(
                d.code,
                1192 | 2305
                    | 2306
                    | 2307
                    | 2459
                    | 2614
                    | 2688
                    | 2724
                    | 2792
                    | 2834
                    | 2835
                    | 6053
                    | 7016
            ) {
                // An unresolved import can make a clause involving that
                // type silently pass through TypeScript's error type.
                return Err(format!(
                    "isolated --typecheck-contracts cannot resolve this import. Use --typed or --project tsconfig.json. {row}"
                ));
            }
            // Other errors are in the original program. Leave them to tsc.
        }
        if let Some(row) = generated_error {
            return Err(format!("error in generated contract checks: {row}"));
        }
        if !probe {
            return Err(MISSING_PROBE.into());
        }
        Ok(diagnostics)
    }

    fn map(&self, d: &Diagnostic<'_>) -> Option<ContractDiagnostic> {
        let r = self.regions.iter().find(|r| r.lines.contains(&d.line))?;
        let i = d.line - r.lines.start;
        Some(ContractDiagnostic {
            line: r.orig_line + i,
            column: r.offsets[i as usize].saturating_add(d.column),
            clause_kind: r.kind,
            clause: r.clause.clone(),
            function: r.function.clone(),
            code: d.code,
            message: d.message.to_owned(),
        })
    }
}

// Some tag parsers join continuation lines with spaces. Reconstruct the
// boundaries only if every source fragment matches the parsed text exactly.
fn clause_text<'a>(text: &'a str, rows: &[&str]) -> std::borrow::Cow<'a, str> {
    if text.contains('\n') || rows.first().is_none_or(|row| row.contains(text)) {
        return text.into();
    }
    let mut rest = text.trim_start();
    let mut parts = Vec::new();
    for (i, raw) in rows.iter().enumerate() {
        let row = raw.trim().trim_end_matches("*/").trim_end();
        let fragment = if i == 0 {
            row.split_once('@')
                .and_then(|(_, tag)| tag.split_once(char::is_whitespace))
                .map_or("", |(_, expr)| expr.trim())
        } else if rest.starts_with(row) {
            row
        } else {
            row.trim_start_matches('*').trim_start()
        };
        let Some(tail) = rest.strip_prefix(fragment) else {
            break;
        };
        parts.push(fragment);
        rest = tail.trim_start();
        if rest.is_empty() {
            return parts.join("\n").into();
        }
    }
    text.into()
}

const TYPESCRIPT: &str = "declare function __shakeits_requires(p: boolean): asserts p;
declare function isAscii(s: string): boolean;
declare function forall(lo: number, hi: number, p: (k: number) => boolean): boolean;
declare function exists(lo: number, hi: number, p: (k: number) => boolean): boolean;
declare function implies(a: boolean, b: boolean): boolean;
";

const JAVASCRIPT: &str = "/** @param {boolean} p @returns {asserts p} */
function __shakeits_requires(p) {}
/** @param {string} s */
function isAscii(s) { return true; }
/** @param {number} lo @param {number} hi @param {(k: number) => boolean} p */
function forall(lo, hi, p) { return true; }
/** @param {number} lo @param {number} hi @param {(k: number) => boolean} p */
function exists(lo, hi, p) { return true; }
/** @param {boolean} a @param {boolean} b */
function implies(a, b) { return true; }
";

enum Site<'a> {
    Function(&'a ContractSite),
    Invariant(&'a InvariantSite),
}

pub fn synthesize(source: &str, lang: Lang) -> Synthetic {
    synthesize_with_returns(source, lang, &HashMap::new())
}

// Only a restricted set of compiler-derived names can be inserted as
// TypeScript or JSDoc source. Keep the normal ReturnType fallback otherwise.
fn simple_return(ty: &str) -> bool {
    matches!(ty, "number" | "boolean" | "string" | "void")
        || matches!(
            ty.strip_prefix("readonly ").unwrap_or(ty),
            "number[]" | "boolean[]" | "string[]"
        )
}

// Resolve a top-level function where it is declared. Inside the predicate
// `typeof result` would refer to our own parameter, and `typeof f` in
// `function f(f: Point)` would refer to the argument. Keep generic
// instantiation at the contract site, where its type parameters are in scope.
fn inferred_return(f: &ContractSite, alias: &str, js: bool, declarations: &mut String) -> String {
    let target = match f.name.split_once('.') {
        Some((_, "constructor")) => return "this".into(),
        Some((_, method)) => format!("this.{method}"),
        None => {
            let name = &f.name;
            if js {
                declarations.push_str(&format!("/** @type {{typeof {name}}} */\nvar {alias};\n"));
            } else {
                declarations.push_str(&format!("declare const {alias}: typeof {name};\n"));
            }
            alias.to_owned()
        }
    };
    format!("globalThis.ReturnType<typeof {target}{}>", f.type_args)
}

/// Use primitive and array return types from the compiler's original-file
/// query when the source omits a return annotation. A direct type avoids
/// resolving the function name inside a scope where it may be shadowed.
/// Keys are function names or qualified class member names.
pub fn synthesize_with_returns(
    source: &str,
    lang: Lang,
    returns: &HashMap<String, String>,
) -> Synthetic {
    let sites = contract_sites(source, lang);
    let src = &sites.ts_source;
    let original: Vec<_> = source.lines().collect();
    let js = lang == Lang::JavaScript;
    let mut aliases = String::new();
    let mut out = Synthetic {
        line: 1,
        ..Default::default()
    };
    let mut edits = Vec::new();
    let offset = |pos: Position| match pos {
        Position::Block(at) | Position::Class(at) => at,
        Position::Expression(span) => span.start,
        Position::Ambient => src.len() as u32,
    };
    for f in &sites.sites {
        edits.push((offset(f.position), f.position, Site::Function(f)));
    }
    for inv in &sites.invariants {
        edits.push((offset(inv.position), inv.position, Site::Invariant(inv)));
    }
    edits.sort_by_key(|(start, ..)| *start);
    let mut cursor = 0;
    for (index, (start, pos, site)) in edits.into_iter().enumerate() {
        out.push(&src[cursor..start as usize]);
        cursor = start as usize;
        if matches!(pos, Position::Expression(_)) {
            out.push("(");
        }
        out.push("\n");
        let first = out.line;
        let separator = if matches!(pos, Position::Expression(_)) {
            ",\n"
        } else {
            ";\n"
        };
        match site {
            Site::Function(f) => {
                if matches!(pos, Position::Ambient) {
                    out.push(&format!(
                        "function __shakeits_{index}{}({}) {{\n",
                        f.type_params, f.params
                    ));
                }
                // Narrow later clauses with earlier preconditions, without
                // altering flow analysis in the implementation itself.
                out.push("void (() => {\n");
                for clause in &f.requires {
                    out.predicate(&original, js, &f.name, "requires", clause, None);
                    out.push(";\n");
                }
                if !f.ensures.is_empty() {
                    let ty = f.ret.as_ref().or_else(|| returns.get(&f.name));
                    let direct =
                        ty.filter(|ty| !f.name.ends_with(".constructor") && simple_return(ty));
                    let ret = direct.cloned().unwrap_or_else(|| {
                        let mut alias = format!("__shakeits_fn_{index}");
                        while sites.reserved_aliases.contains(&alias) {
                            alias.push('_');
                        }
                        // A binding can be wider than the arrow's explicit
                        // return, and an overload has its own annotation.
                        // Resolve it before introducing the result parameter.
                        if let Some(ty) = &f.ret
                            && (f.arrow || matches!(pos, Position::Ambient))
                        {
                            out.push(&format!("type {alias} = {ty};\n"));
                            return alias;
                        }
                        inferred_return(f, &alias, js, &mut aliases)
                    });
                    for clause in &f.ensures {
                        out.predicate(&original, js, &f.name, "ensures", clause, Some(&ret));
                        out.push(";\n");
                    }
                }
                out.push("})");
                out.push(separator);
                if matches!(pos, Position::Ambient) {
                    out.push("}\n");
                }
            }
            Site::Invariant(inv) => {
                // Check a class invariant once, in a fresh instance scope so
                // constructor parameters and method locals cannot leak in.
                if matches!(pos, Position::Class(_)) {
                    out.push(&format!("#__shakeits_invariant_{index}() {{\n"));
                }
                for clause in &inv.invariants {
                    out.predicate(&original, js, &inv.name, "invariant", clause, None);
                    out.push(separator);
                }
                if matches!(pos, Position::Class(_)) {
                    out.push("}\n");
                }
            }
        }
        out.generated.push(first..out.line);
        if let Position::Expression(span) = pos {
            out.push(&src[cursor..span.end as usize]);
            out.push(")");
            cursor = span.end as usize;
        }
    }
    out.push(&src[cursor..]);
    out.push("\n");
    let first = out.line;
    out.push(&aliases);
    out.push(if js { JAVASCRIPT } else { TYPESCRIPT });
    out.generated.push(first..out.line);
    out
}

struct Diagnostic<'a> {
    path: &'a str,
    line: u32,
    column: u32,
    code: u32,
    message: &'a str,
}

fn parse_line(row: &str) -> Option<Diagnostic<'_>> {
    let (prefix, rest) = row.split_once("): error TS")?;
    let (path, pos) = prefix.rsplit_once('(')?;
    let (line, col) = pos.split_once(',')?;
    let (code, message) = rest.split_once(": ")?;
    let line = line.parse().ok()?;
    let column = col.parse().ok()?;
    if line == 0 || column == 0 {
        return None;
    }
    Some(Diagnostic {
        path,
        line,
        column,
        code: code.parse().ok()?,
        message,
    })
}

/// Map diagnostics from a direct check of Synthetic::source (without probe).
pub fn map_diagnostics(synthetic: &Synthetic, tsc_output: &str) -> Vec<ContractDiagnostic> {
    tsc_output
        .lines()
        .filter_map(parse_line)
        .filter_map(|d| synthetic.map(&d))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_errors_only_inside_contracts_in_utf16_even_after_multiline_signatures() {
        let src = "/** @requires xs.length > 0\n * @ensures result === '😀' && xs.lenght > 0 */\nexport function f(\n xs: string[]\n): string { return xs[0]; }";
        let s = synthesize(src, Lang::TypeScript);
        let line = s
            .source
            .lines()
            .position(|l| l.contains("xs.lenght") && !l.contains("@ensures"))
            .unwrap()
            + 1;
        let output = format!(
            "C:\\test (1)\\contracts.ts({line},23): error TS2551: typo\ncontracts.ts(1,1): error TS1: unrelated"
        );
        let d = map_diagnostics(&s, &output);
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, 2551);
        assert_eq!(d[0].line, 2);
        assert_eq!(d[0].column, 35);
        assert_eq!(d[0].function, "f");
    }

    #[test]
    fn maps_each_line_of_a_clause_independently() {
        for (src, lang, column) in [
            (
                "/** @ensures result &&\r\n *    xs.lenght */\r\nfunction g(xs) { return true; }",
                Lang::JavaScript,
                10,
            ),
            (
                "@ensures result &&\n    xs.lenght\nfunction g(xs:number[]):boolean { return true; }",
                Lang::ShakeTs,
                8,
            ),
        ] {
            let s = synthesize(src, lang);
            let row = s.regions[0].lines.start + 1;
            let col = s
                .source
                .lines()
                .nth(row as usize - 1)
                .unwrap()
                .find("lenght")
                .unwrap()
                + 1;
            let d = map_diagnostics(
                &s,
                &format!("contracts.ts({row},{col}): error TS2551: typo"),
            );
            assert_eq!((d[0].line, d[0].column), (2, column));
        }
    }

    #[test]
    fn checks_the_response_even_if_original_code_has_errors() {
        let s = synthesize("@requires x > 0\nfunction f(x: number) {}", Lang::ShakeTs);
        let probe = format!(
            "contracts.ts({},5): error TS2339: Property '__shakeits_typecheck_probe' does not exist on type '0'.",
            s.line
        );
        let unrelated = "contracts.ts(2,2): error TS1234: in user code";
        assert!(
            s.checked_diagnostics("contracts.ts", &format!("{unrelated}\n{probe}"))
                .unwrap()
                .is_empty()
        );
        for output in [
            String::new(),
            unrelated.to_owned(),
            format!("error TS6044: bad argument\n{probe}"),
            format!("contracts.ts(0,1): error TS1234: invalid position\n{probe}"),
            format!("other.ts(1,2): error TS1234: other file\n{probe}"),
            format!(
                "contracts.ts({},1): error TS2304: broken helper\n{probe}",
                s.generated[0].start
            ),
        ] {
            assert!(
                s.checked_diagnostics("contracts.ts", &output).is_err(),
                "{output}"
            );
        }
    }

    #[test]
    fn isolated_check_rejects_import_failures_even_with_a_valid_probe() {
        let src = "import type { Box } from './types';\n/** @ensures result.n > 0 */\nconst f = (x: Box) => x;";
        let s = synthesize(src, Lang::TypeScript);
        for code in [2307, 2792, 7016] {
            let out = format!(
                "contracts.ts(1,26): error TS{code}: Cannot find module './types'.\ncontracts.ts({},5): error TS2339: Property '{PROBE}' does not exist.",
                s.line
            );
            let error = s.checked_diagnostics("contracts.ts", &out).unwrap_err();
            assert!(
                error.contains("--typed") && error.contains("./types"),
                "{error}"
            );
        }

        let js = "/** @ensures result > 0 */\nfunction result(x) { return x; }\n/** @param {import('./types').Box} x\n * @ensures result.n > 0 */\nfunction f(x) { return x; }";
        let s = synthesize(js, Lang::JavaScript);
        let import_line = s.source[..s.source.find("import(").unwrap()]
            .lines()
            .count();
        let out = format!(
            "contracts.js({},1): error TS2502: Self reference.\ncontracts.js({import_line},20): error TS2307: Cannot find module './types'.\ncontracts.js({},5): error TS2339: Property '{PROBE}' does not exist.",
            s.generated[0].start, s.line
        );
        let error = s.checked_diagnostics("contracts.js", &out).unwrap_err();
        assert!(
            error.contains("--typed") && error.contains("./types"),
            "{error}"
        );
    }

    fn marker(s: &Synthetic) -> (usize, u32, String) {
        (
            s.checker_input().rfind(PROBE).unwrap(),
            2339,
            format!("Property '{PROBE}' does not exist."),
        )
    }

    #[test]
    fn overlay_maps_multiple_byte_offsets_to_original_utf16_columns() {
        let src = "// café 😀\r\n/** @requires x.lenght > 0\r\n * @ensures result &&\r\n *    '😀' !== x && x.unk !== 0 */\r\nfunction f(x: string) { return true; }";
        let s = synthesize(src, Lang::TypeScript);
        let diagnostics = [
            (s.source.rfind("lenght").unwrap(), 2551, "typo".into()),
            marker(&s),
            (s.source.rfind("unk").unwrap(), 2339, "missing".into()),
        ];
        let mapped = s.checked_overlay(&diagnostics).unwrap();
        assert_eq!(mapped.len(), 2);
        assert_eq!((mapped[0].line, mapped[0].column), (2, 17));
        assert_eq!(mapped[0].clause_kind, "requires");
        assert_eq!((mapped[1].line, mapped[1].column), (4, 23));
        assert_eq!(mapped[1].clause_kind, "ensures");
        assert_eq!(mapped[1].message, "missing");
    }

    #[test]
    fn overlay_requires_exactly_one_probe_and_valid_positions() {
        let s = synthesize(
            "@requires x !== '😀'\nfunction f(x: string) {}",
            Lang::ShakeTs,
        );
        let probe = marker(&s);
        assert!(
            s.checked_overlay(std::slice::from_ref(&probe))
                .unwrap()
                .is_empty()
        );
        assert!(s.checked_overlay(&[]).is_err());
        for invalid in [
            0,
            s.source.find('😀').unwrap() + 1,
            s.source.len(),
            usize::MAX,
        ] {
            assert!(
                s.checked_overlay(&[probe.clone(), (invalid, 2339, "bad".into())])
                    .is_err()
            );
        }
        for invalid in [
            vec![probe.clone(), probe.clone()],
            vec![(probe.0 + 1, probe.1, probe.2.clone())],
            vec![(probe.0, 2551, probe.2.clone())],
            vec![(probe.0, probe.1, "different".into())],
            vec![
                probe.clone(),
                (s.source.find("declare").unwrap(), 2304, "broken".into()),
            ],
        ] {
            assert!(s.checked_overlay(&invalid).is_err(), "{invalid:?}");
        }
    }

    #[test]
    fn typed_returns_avoid_shadowed_names_and_keep_annotations() {
        let src = "/** @ensures result > 0 */\nfunction result(n: number) { return n; }\n/** @ensures result.length >= 0 */\nfunction shadow(shadow: string[]) { return shadow; }\n/** @ensures result */\nfunction exact(): boolean { return true; }";
        let returns = HashMap::from([
            ("result".into(), "number".into()),
            ("shadow".into(), "readonly string[]".into()),
            ("exact".into(), "string".into()),
        ]);
        let s = synthesize_with_returns(src, Lang::TypeScript, &returns);
        assert!(s.source.contains("(result: number)"));
        assert!(s.source.contains("(result: readonly string[])"));
        assert!(s.source.contains("(result: boolean)"));
        assert!(!s.source.contains("ReturnType"));

        let js =
            "/** @param {number} x\n * @ensures result > 0 */\nfunction result(x) { return x; }";
        let s = synthesize_with_returns(js, Lang::JavaScript, &returns);
        assert!(s.source.contains("@param {number} result"));
        for ty in ["any", "unknown", "*/evil", "number) => true"] {
            let invalid = HashMap::from([("result".into(), ty.to_owned())]);
            let s = synthesize_with_returns(js, Lang::JavaScript, &invalid);
            assert!(s.source.contains("@type {typeof result}"));
            assert!(
                s.source
                    .contains("@param {globalThis.ReturnType<typeof __shakeits_fn_0>} result")
            );
        }
    }

    #[test]
    fn checks_in_scope_instead_of_copying_the_parameters() {
        let src = r#"
/** @ensures result.x > 0 */
export const id = <T extends { x: number }>(x:T) => x;
class C {
    /** @requires x > this.limit */
    method(x:number) { return x; }
    /** @ensures result > 0 */
    field = (x:number) => { return x; };
}
/** @ensures result === 0 */
export default function zero(result: string): number {
  // @invariant i >= 0
  for (let i=0; i<1; i++) {}
  return 0;
}
"#;
        let s = synthesize(src, Lang::TypeScript);
        assert!(
            s.source
                .contains("declare const __shakeits_fn_0: typeof id;")
        );
        assert!(
            s.source
                .contains("globalThis.ReturnType<typeof __shakeits_fn_0<T>>")
        );
        assert!(
            s.source
                .contains("globalThis.ReturnType<typeof this.field>")
        );
        assert!(!s.source.contains("typeof this.method"));
        assert!(s.source.contains("(result: number): boolean"));
        assert_eq!(
            s.regions
                .iter()
                .map(|r| r.function.as_str())
                .collect::<Vec<_>>(),
            ["id", "C.method", "C.field", "zero", "zero"]
        );
        assert_eq!(s.regions.last().unwrap().kind, "invariant");
    }

    #[test]
    fn keeps_class_invariants_separate_from_method_and_constructor_contracts() {
        let src = r#"@invariant this.count >= 0
export class Counter {
    count: number;
    @requires n >= 0
    @ensures this.count === n && result.count === n
    constructor(n: number) { this.count = n; }
    @ensures result === this.count
    read(): number { return this.count; }
    @requires n >= 0
    static twice(n: number): number { return n + n; }
}"#;
        let s = synthesize(src, Lang::ShakeTs);
        assert_eq!(
            s.regions
                .iter()
                .map(|r| (r.function.as_str(), r.kind))
                .collect::<Vec<_>>(),
            [
                ("Counter", "invariant"),
                ("Counter.constructor", "requires"),
                ("Counter.constructor", "ensures"),
                ("Counter.read", "ensures"),
                ("Counter.twice", "requires")
            ]
        );
        assert!(s.source.contains("(result: this): boolean"));
        assert!(
            crate::parse_module_as(&s.source, Lang::TypeScript)
                .errors
                .is_empty()
        );
    }

    #[test]
    fn preserves_templates_and_comments_and_skips_invalid_syntax() {
        let src = "// @requires ignored\n@ensures result === `hello ${name}` // text\nfunction greet(name: string): string { return `hello ${name}`; }";
        let s = synthesize(src, Lang::ShakeTs);
        assert_eq!(s.regions.len(), 1);
        assert_eq!(s.source.matches("`hello ${name}`").count(), 2);
        assert!(
            crate::parse_module_as(&s.source, Lang::TypeScript)
                .errors
                .is_empty()
        );

        let malformed = "/** @requires x */\nconst broken = (x: number) =>";
        assert!(
            !crate::parse_module_as(malformed, Lang::TypeScript)
                .errors
                .is_empty()
        );
        assert!(synthesize(malformed, Lang::TypeScript).is_empty());
    }

    #[test]
    fn javascript_keeps_jsdoc_and_emits_no_ts_syntax() {
        let src = "/** @param {number} x\n * @returns {number}\n * @ensures result > x */\nfunction next(x) { return x + 1; }";
        let s = synthesize(src, Lang::JavaScript);
        assert!(s.source.contains(
            "@param {globalThis.ReturnType<typeof __shakeits_fn_0>} result @returns {boolean}"
        ));
        assert!(
            s.source
                .contains("/** @type {typeof next} */\nvar __shakeits_fn_0;")
        );
        assert!(!s.source.contains("declare function"));
        assert!(
            crate::parse_module_as(&s.source, Lang::JavaScript)
                .errors
                .is_empty()
        );
    }
}
