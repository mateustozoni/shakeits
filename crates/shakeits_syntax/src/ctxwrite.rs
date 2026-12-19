//! Writing `@context` blocks back into source files (`shakeits context --fill`).
//!
//! The text is placed the way a person would: as a native `@context ... @end`
//! block above the function in `.sts`, inside the function's `/** */` comment
//! in `.ts` and `.js`. The block is stamped with the current fingerprint.

use crate::Lang;
use crate::contracts::CONTEXT_END;
use crate::ir::{FunctionDoc, Module};

/// Longest context text accepted, in lines. Anything longer is almost surely
/// not a context (the prompt asks for under 10).
const MAX_LINES: usize = 60;

/// Turn the raw answer of a model into context text, or say why it cannot be
/// used. A stray `@context` line, a trailing `@end` and a surrounding code
/// fence are tolerated; text that would break the comment is refused.
pub fn clean_context_text(raw: &str) -> Result<String, String> {
    let mut lines: Vec<String> = raw.lines().map(|l| l.trim().to_string()).collect();
    trim_blank(&mut lines);
    if lines.len() >= 2 && lines[0].starts_with("```") && lines.last().is_some_and(|l| l == "```") {
        lines.remove(0);
        lines.pop();
        trim_blank(&mut lines);
    }
    if let Some(first) = lines.first_mut()
        && let Some(rest) = first.strip_prefix("@context")
    {
        let rest = rest.trim_start();
        *first = match rest.strip_prefix('#') {
            Some(r) => r.split_once(char::is_whitespace).map_or("", |x| x.1),
            None => rest,
        }
        .trim()
        .to_string();
    }
    if lines
        .last()
        .is_some_and(|l| CONTEXT_END.contains(&l.as_str()))
    {
        lines.pop();
    }
    trim_blank(&mut lines);
    if lines.is_empty() {
        return Err("the command printed no context text".into());
    }
    if lines.len() > MAX_LINES {
        return Err(format!(
            "the command printed {} lines (more than {MAX_LINES}); a context should be a few lines",
            lines.len()
        ));
    }
    for l in &lines {
        if l.contains("*/") {
            return Err("the text contains `*/`, which would close the comment".into());
        }
        if CONTEXT_END.contains(&l.as_str()) {
            return Err("the text contains an `@end` line, which would end the block early".into());
        }
        if l.starts_with('@') {
            return Err(format!(
                "the text has a line starting with `@` (`{l}`), which would be read as a tag"
            ));
        }
    }
    Ok(lines.join("\n"))
}

fn trim_blank(lines: &mut Vec<String>) {
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    while lines.first().is_some_and(|l| l.is_empty()) {
        lines.remove(0);
    }
}

/// Put `texts` (keyed by the function's line, text already cleaned) into the
/// source as stamped `@context` blocks, replacing an existing block or
/// creating one. Returns the new source and the functions that could not be
/// written, with the reason.
pub fn write_contexts(
    source: &str,
    lang: Lang,
    module: &Module,
    texts: &[(u32, String)],
) -> (String, Vec<(u32, String)>) {
    let nl = if source.contains("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let mut lines: Vec<String> = source.split_inclusive('\n').map(str::to_string).collect();
    let mut edits: Vec<(usize, usize, Vec<String>)> = Vec::new();
    let mut failed = Vec::new();
    for (line, text) in texts {
        let Some(doc) = module.docs.iter().find(|d| d.line == *line) else {
            failed.push((*line, "function not found".to_string()));
            continue;
        };
        match plan_edit(&lines, lang, doc, text) {
            Ok(e) => edits.push(e),
            Err(why) => failed.push((*line, why)),
        }
    }
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    for (start, end, new) in edits {
        let new = new.into_iter().map(|l| format!("{l}{nl}"));
        lines.splice(start..end, new);
    }
    (lines.concat(), failed)
}

fn indent_of(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

fn native_block(indent: &str, stamp: &str, text: &str) -> Vec<String> {
    let mut out = vec![format!("{indent}@context #{stamp}")];
    out.extend(text.lines().map(|l| format!("{indent}{l}")));
    out.push(format!("{indent}@end"));
    out
}

/// Block lines inside a doc comment; `ws` is the whitespace before the `*`.
fn jsdoc_block(ws: &str, stamp: &str, text: &str) -> Vec<String> {
    let star = |l: &str| {
        if l.is_empty() {
            format!("{ws}*")
        } else {
            format!("{ws}* {l}")
        }
    };
    let mut out = vec![star(&format!("@context #{stamp}"))];
    out.extend(text.lines().map(star));
    out.push(star("@end"));
    out
}

type Edit = (usize, usize, Vec<String>);

fn plan_edit(lines: &[String], lang: Lang, doc: &FunctionDoc, text: &str) -> Result<Edit, String> {
    let fp = doc.fingerprint.as_str();
    let fn_idx = (doc.line as usize).saturating_sub(1);
    if fn_idx >= lines.len() {
        return Err("function line out of range".into());
    }
    if let Some(ctx) = &doc.context {
        return replace_plan(lines, ctx.line as usize - 1, fp, text);
    }
    let indent = indent_of(&lines[fn_idx]).to_string();
    if lang == Lang::ShakeTs {
        let at = native_insert_at(lines, fn_idx);
        return Ok((at, at, native_block(&indent, fp, text)));
    }
    // .ts / .js: inside the doc comment right above the function, if any.
    if fn_idx > 0 {
        let above = lines[fn_idx - 1].trim();
        if above.ends_with("*/") {
            if above.starts_with("/**") {
                let inner = above["/**".len()..above.len() - 2].trim();
                let mut new = vec![format!("{indent}/**")];
                if !inner.is_empty() {
                    new.push(format!("{indent} * {inner}"));
                }
                new.extend(jsdoc_block(&format!("{indent} "), fp, text));
                new.push(format!("{indent} */"));
                return Ok((fn_idx - 1, fn_idx, new));
            }
            let mut s = fn_idx - 1;
            while s > 0 && !lines[s].trim_start().starts_with("/*") {
                s -= 1;
            }
            if lines[s].trim_start().starts_with("/**") {
                if above != "*/" {
                    return Err(
                        "the doc comment ends on a line with text; add the @context by hand".into(),
                    );
                }
                let ws = indent_of(&lines[fn_idx - 1]).to_string();
                return Ok((fn_idx - 1, fn_idx - 1, jsdoc_block(&ws, fp, text)));
            }
        }
    }
    let mut new = vec![format!("{indent}/**")];
    new.extend(jsdoc_block(&format!("{indent} "), fp, text));
    new.push(format!("{indent} */"));
    Ok((fn_idx, fn_idx, new))
}

fn replace_plan(lines: &[String], start: usize, fp: &str, text: &str) -> Result<Edit, String> {
    let first = lines.get(start).ok_or("context line out of range")?;
    let t = first.trim();
    let indent = indent_of(first).to_string();
    if t.starts_with("@context") {
        let end = lines[start + 1..]
            .iter()
            .position(|l| CONTEXT_END.contains(&l.trim()))
            .ok_or("the existing @context has no @end line")?;
        return Ok((start, start + 1 + end + 1, native_block(&indent, fp, text)));
    }
    let opens_comment = t.starts_with("/**");
    if t.contains("*/") {
        let before = t.split("@context").next().unwrap_or("").trim();
        if opens_comment && before == "/**" && t.ends_with("*/") {
            let mut new = vec![format!("{indent}/**")];
            new.extend(jsdoc_block(&format!("{indent} "), fp, text));
            new.push(format!("{indent} */"));
            return Ok((start, start + 1, new));
        }
        return Err("the existing @context shares a line with other text; edit it by hand".into());
    }
    let mut end = None;
    for (i, l) in lines.iter().enumerate().skip(start + 1) {
        let s = l.trim();
        if s.contains("*/") {
            if !s.starts_with("*/") {
                return Err(
                    "the existing @context ends on a line with text; edit it by hand".into(),
                );
            }
            end = Some(i);
            break;
        }
        let c = s.trim_start_matches('*').trim();
        if CONTEXT_END.contains(&c) {
            end = Some(i + 1);
            break;
        }
        if c.starts_with('@') {
            end = Some(i);
            break;
        }
    }
    let end = end.ok_or("could not find where the existing @context ends")?;
    let ws = if opens_comment {
        format!("{indent} ")
    } else {
        indent
    };
    let mut new = Vec::new();
    if opens_comment {
        new.push(format!("{}/**", &ws[..ws.len() - 1]));
    }
    new.extend(jsdoc_block(&ws, fp, text));
    Ok((start, end, new))
}

fn is_native_tag(t: &str) -> bool {
    ["@requires", "@ensures", "@pre ", "@post "]
        .iter()
        .any(|p| t.starts_with(p))
}

/// Where a new native block goes: above the function's native contract lines
/// (and their continuation lines), or right above the function.
fn native_insert_at(lines: &[String], fn_idx: usize) -> usize {
    let mut top = fn_idx;
    let mut i = fn_idx;
    while i > 0 {
        let t = lines[i - 1].trim();
        if is_native_tag(t) {
            i -= 1;
            top = i;
            continue;
        }
        let code_like = t.is_empty()
            || t.ends_with([';', '{', '}'])
            || t.starts_with("//")
            || t.starts_with("/*")
            || t.starts_with('*');
        if code_like {
            break;
        }
        i -= 1;
    }
    top
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::ContextStatus;
    use crate::parse_module_as;

    fn fill(src: &str, lang: Lang) -> String {
        let m = parse_module_as(src, lang);
        let texts: Vec<(u32, String)> = m
            .docs
            .iter()
            .map(|d| (d.line, "Why it exists.\nSecond line.".to_string()))
            .collect();
        let (out, failed) = write_contexts(src, lang, &m, &texts);
        assert!(failed.is_empty(), "{failed:?}");
        let m2 = parse_module_as(&out, lang);
        for d in &m2.docs {
            assert_eq!(d.context_status(), ContextStatus::Fresh, "{out}");
            assert_eq!(
                d.context.as_ref().unwrap().text,
                "Why it exists.\nSecond line.",
                "{out}"
            );
        }
        out
    }

    #[test]
    fn sts_create_above_contracts() {
        let src = "const x = 1;\n@requires a > 0\n@ensures result > 0\nexport function f(a: number): number {\n  return a;\n}\n";
        let out = fill(src, Lang::ShakeTs);
        assert!(out.starts_with("const x = 1;\n@context #"), "{out}");
        assert!(out.contains("@end\n@requires a > 0\n"), "{out}");
    }

    #[test]
    fn sts_replace_stale() {
        let src = "@context #deadbeef old text\nmore old\n@end\n@requires a > 0\nfunction f(a: number): number { return a; }\n";
        let out = fill(src, Lang::ShakeTs);
        assert!(!out.contains("old"), "{out}");
        assert_eq!(out.matches("@end").count(), 1);
    }

    #[test]
    fn ts_create_variants() {
        let plain = "function f(a: number): number { return a; }\n";
        let out = fill(plain, Lang::TypeScript);
        assert!(out.starts_with("/**\n * @context #"), "{out}");
        let multi =
            "/**\n * Adds.\n * @requires a > 0\n */\nfunction f(a: number): number { return a; }\n";
        let out = fill(multi, Lang::TypeScript);
        assert!(out.contains(" * @end\n */\nfunction"), "{out}");
        let single = "/** Adds. */\nfunction f(a: number): number { return a; }\n";
        let out = fill(single, Lang::TypeScript);
        assert!(out.starts_with("/**\n * Adds.\n * @context #"), "{out}");
        let line = "// note\nfunction f(a) { return a; }\n";
        fill(line, Lang::JavaScript);
    }

    #[test]
    fn ts_replace_stale() {
        let src = "/**\n * @context #deadbeef old\n *   old 2\n * @requires a > 0\n */\nfunction f(a: number): number { return a; }\n";
        let out = fill(src, Lang::TypeScript);
        assert!(!out.contains("old"), "{out}");
        assert!(out.contains(" * @requires a > 0\n */"), "{out}");
        let first = "/** @context #deadbeef old\n * @end\n */\nfunction f(a: number): number { return a; }\n";
        let out = fill(first, Lang::TypeScript);
        assert!(out.starts_with("/**\n * @context #"), "{out}");
        let one = "/** @context #deadbeef old */\nfunction f(a: number): number { return a; }\n";
        fill(one, Lang::TypeScript);
    }

    #[test]
    fn two_functions_one_file() {
        let src = "function f(a: number): number { return a; }\nfunction g(a: number): number { return a + 1; }\n";
        let out = fill(src, Lang::TypeScript);
        assert_eq!(out.matches("@context").count(), 2);
    }

    #[test]
    fn cleaning() {
        assert_eq!(clean_context_text("  hi\nthere \n").unwrap(), "hi\nthere");
        assert_eq!(
            clean_context_text("```\n@context #abc hi\nmore\n@end\n```").unwrap(),
            "hi\nmore"
        );
        assert!(clean_context_text("  \n").is_err());
        assert!(clean_context_text("a */ b").is_err());
        assert!(clean_context_text("a\n@end\nb").is_err());
        assert!(clean_context_text("a\n@param x").is_err());
    }
}
