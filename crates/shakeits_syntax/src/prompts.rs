//! Prompts for LLMs (or people) that maintain `@context` blocks.

use crate::Lang;
use crate::ir::FunctionDoc;

/// A self-contained prompt an LLM (or a person) can answer with a new
/// `@context` block for one function.
pub fn context_prompt(file: &str, lang: Lang, doc: &FunctionDoc) -> String {
    prompt(file, lang, doc, false)
}

/// Like [`context_prompt`], but asks for the plain text only, so a program
/// (`shakeits context --fill`) can place it itself.
pub fn context_fill_prompt(file: &str, lang: Lang, doc: &FunctionDoc) -> String {
    prompt(file, lang, doc, true)
}

fn prompt(file: &str, lang: Lang, doc: &FunctionDoc, plain: bool) -> String {
    let form = match lang {
        Lang::ShakeTs => {
            "ShakeITS syntax, directly above the function (above any @requires/@ensures lines):\n\n@context\n<your text>\n@end"
        }
        Lang::TypeScript | Lang::JavaScript => {
            "a tag inside the function's /** */ doc comment:\n\n * @context\n * <your text>\n * @end"
        }
    };
    let mut p = format!("=== {file}:{} `{}` ===\n", doc.line, doc.name);
    p.push_str(
        "Write the @context block for the function below. It is read by the next person or model that \
         changes this code, so explain what the code cannot say by itself: why the function exists, who \
         calls it and for what, the assumptions and facts it relies on, and what must stay true when it \
         changes. Do not restate the code or the contracts. Keep it under 10 lines.\n\n",
    );
    if let Some(old) = &doc.context {
        p.push_str("The current context was written for an older version of the code. Keep what is still true, fix what is not:\n");
        for l in old.text.lines() {
            p.push_str(&format!("> {l}\n"));
        }
        p.push('\n');
    }
    for r in &doc.requires {
        p.push_str(&format!("@requires {r}\n"));
    }
    for e in &doc.ensures {
        p.push_str(&format!("@ensures {e}\n"));
    }
    if plain {
        p.push_str(&format!(
            "```\n{}\n```\n\nAnswer with only the text of the context: plain prose, no @context or @end \
             lines, no code fences, no markdown headings, no line starting with @.\n",
            doc.source.trim()
        ));
        return p;
    }
    p.push_str(&format!(
        "```\n{}\n```\n\nAnswer with only the block, as {form}\n\n",
        doc.source.trim()
    ));
    p
}
