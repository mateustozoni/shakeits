//! Type-checking contracts as TypeScript expressions.
//!
//! [`synthesize`] appends one throwaway function per `@requires` / `@ensures`
//! clause to the file, whose parameters are the contracted function's
//! parameters (and, for `@ensures`, a `result` of its return type):
//!
//! ```text
//! function __shakeits_requires_0_0(xs: number[]) { void (
//! xs.lenght > 0
//! ); }
//! ```
//!
//! Any TypeScript checker can then check the whole file (tsc, tsgo, tsc-rs,
//! see `docs/tsc-rs.md`). [`map_diagnostics`] keeps only the errors that land
//! inside the appended code and maps them back to the clause. Errors in the
//! user's own code are left to their own `tsc`.

use crate::Lang;
use crate::sites::contract_sites;

/// A type error inside a contract clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractDiagnostic {
    /// 1-based line in the original file.
    pub line: u32,
    /// `requires` or `ensures`.
    pub clause_kind: &'static str,
    pub clause: String,
    pub function: String,
    /// TypeScript error code, e.g. 2551.
    pub code: u32,
    pub message: String,
}

#[derive(Clone, Debug)]
struct Region {
    /// 1-based lines of the clause expression in the synthetic file.
    first_line: u32,
    last_line: u32,
    orig_line: u32,
    kind: &'static str,
    clause: String,
    function: String,
}

/// The TypeScript file to type-check, and where each clause sits in it.
#[derive(Clone, Debug)]
pub struct Synthetic {
    pub source: String,
    regions: Vec<Region>,
}

impl Synthetic {
    pub fn is_empty(&self) -> bool {
        self.regions.is_empty()
    }
}

/// The contract-only functions as ambient
/// declarations, so that clauses using them type-check.
const PRELUDE: &str =
    "declare function forall(lo: number, hi: number, p: (k: number) => boolean): boolean;
declare function exists(lo: number, hi: number, p: (k: number) => boolean): boolean;
declare function implies(a: boolean, b: boolean): boolean;
declare function isAscii(s: string): boolean;
";

pub fn synthesize(source: &str, lang: Lang) -> Synthetic {
    let sites = contract_sites(source, lang);
    let mut out = sites.ts_source;
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(PRELUDE);
    let mut line = out.matches('\n').count() as u32 + 1;
    let mut regions = Vec::new();
    for (n, s) in sites.sites.iter().enumerate() {
        let ret = s
            .ret
            .clone()
            .unwrap_or_else(|| format!("ReturnType<typeof {}>", s.name));
        let clauses = s
            .requires
            .iter()
            .map(|c| ("requires", c))
            .chain(s.ensures.iter().map(|c| ("ensures", c)));
        for (k, (kind, (text, orig_line))) in clauses.enumerate() {
            let result = if kind == "ensures" {
                format!(" const result = undefined as unknown as ({ret}); void result;")
            } else {
                String::new()
            };
            out.push_str(&format!(
                "function __shakeits_{kind}_{n}_{k}{}({}) {{{result} void (\n",
                s.type_params, s.params
            ));
            let first_line = line + 1;
            out.push_str(text);
            out.push('\n');
            let last_line = first_line + text.matches('\n').count() as u32;
            out.push_str("); }\n");
            line = last_line + 2;
            regions.push(Region {
                first_line,
                last_line,
                orig_line: *orig_line,
                kind,
                clause: text.clone(),
                function: s.name.clone(),
            });
        }
    }
    Synthetic {
        source: out,
        regions,
    }
}

/// `file(12,5): error TS2551: message` -> (line, code, message)
fn parse_line(l: &str) -> Option<(u32, u32, String)> {
    let rest = l.split_once('(')?.1;
    let (pos, rest) = rest.split_once("): error TS")?;
    let line = pos.split(',').next()?.parse().ok()?;
    let (code, msg) = rest.split_once(": ")?;
    Some((line, code.parse().ok()?, msg.to_string()))
}

/// Keep the plain-text `tsc` diagnostics (`file(line,col): error TSnnnn: ...`)
/// that fall inside a contract clause.
pub fn map_diagnostics(synthetic: &Synthetic, tsc_output: &str) -> Vec<ContractDiagnostic> {
    let mut diags = Vec::new();
    for l in tsc_output.lines() {
        let Some((line, code, message)) = parse_line(l) else {
            continue;
        };
        let Some(r) = synthetic
            .regions
            .iter()
            .find(|r| (r.first_line..=r.last_line).contains(&line))
        else {
            continue;
        };
        diags.push(ContractDiagnostic {
            line: r.orig_line + (line - r.first_line),
            clause_kind: r.kind,
            clause: r.clause.clone(),
            function: r.function.clone(),
            code,
            message,
        });
    }
    diags
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_errors_back_to_the_clause() {
        let src = "/**\n * @requires xs.length > 0\n * @ensures result >= 0 &&\n *   xs.lenght > 0\n */\nfunction f(xs: number[]): number { return 1; }\n";
        let s = synthesize(src, Lang::TypeScript);
        assert!(
            s.source
                .contains("function __shakeits_requires_0_0(xs: number[])")
        );
        assert!(
            s.source
                .contains("const result = undefined as unknown as (number)")
        );
        // Pretend tsc reported the typo in the ensures clause (joined onto one line).
        let ens = s.regions.iter().find(|r| r.kind == "ensures").unwrap();
        let out = format!(
            "c.ts({},9): error TS2551: Property 'lenght' does not exist.\nc.ts(1,1): error TS1: user code\n",
            ens.first_line
        );
        let d = map_diagnostics(&s, &out);
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, 2551);
        assert_eq!(d[0].line, ens.orig_line);
    }
}
