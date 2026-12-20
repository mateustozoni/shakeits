//! Keep the inputs and their order identical for checking and Lean replay.

use shakeits_syntax::{
    Lang,
    compiler::{self, Analysis},
    parse_module_as,
};
use std::path::Path;

pub struct File {
    pub path: String,
    pub source: String,
    pub analysis: Result<Analysis, String>,
}

/// Named files stay independent unless a project was selected. A project
/// needs all of its buffers at once so imports see the same in-memory files.
pub fn load<'a>(
    files: &'a [String],
    typed: bool,
    project: Option<&'a Path>,
) -> impl Iterator<Item = Result<File, String>> + 'a {
    let mut batch = Vec::new();
    let mut single = files;
    // Even a single root can have diagnostics in a different project file.
    if let Some(config) = project {
        single = &[];
        match compiler::analyze_project(config, files) {
            Ok(sources) => batch.extend(sources.into_iter().map(|s| File {
                path: s.path,
                source: s.source,
                analysis: Ok(s.analysis),
            })),
            Err(e) => batch.push(File {
                path: match files {
                    [file] => file.clone(),
                    _ => config.display().to_string(),
                },
                source: String::new(),
                analysis: Err(e),
            }),
        }
    }
    batch
        .into_iter()
        .map(Ok)
        .chain(single.iter().map(move |file| {
            let source = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
            let lang = Lang::from_path(file);
            let analysis = if typed {
                compiler::analyze(Path::new(file), &source, lang, None)
            } else {
                Ok(Analysis {
                    module: parse_module_as(&source, lang),
                    issues: vec![],
                })
            };
            Ok(File {
                path: file.clone(),
                source,
                analysis,
            })
        }))
}
