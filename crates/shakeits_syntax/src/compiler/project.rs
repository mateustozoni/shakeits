//! Take types from one checked program, then check the contracts against
//! the same selected buffers. Each module has its own declaration scope.
//! A script shares the global scope and needs a separate predicate pass.

use super::*;
use serde::Serialize;
use std::collections::HashSet;

/// An implementation selected explicitly or by the compiler's project roots.
pub struct CheckedSource {
    pub path: String,
    pub source: String,
    pub analysis: Analysis,
}

#[derive(Serialize)]
struct Buffer<'a> {
    path: &'a Path,
    source: &'a str,
}

fn query_project(helper: &Path, config: &Path, buffers: &[Buffer<'_>]) -> Result<Report, String> {
    let mut cmd = Command::new(helper);
    cmd.arg("--shakeits-facts").arg("--project").arg(config);
    if buffers.is_empty() {
        return invoke(&mut cmd, &[]);
    }
    let payload = serde_json::to_vec(buffers).map_err(|e| e.to_string())?;
    invoke(cmd.arg("--buffers"), &payload)
}

struct Input {
    name: String,
    path: PathBuf,
    source: String,
    stripped: Option<String>,
    native_errors: Vec<Issue>,
    lang: Lang,
}

impl Input {
    fn read(name: &str) -> Result<Self, String> {
        let source = std::fs::read_to_string(name).map_err(|e| format!("{name}: {e}"))?;
        Self::new(name, source, Lang::from_path(name))
    }

    fn new(name: &str, source: String, lang: Lang) -> Result<Self, String> {
        let mut path = compiler_path(Path::new(name))?;
        match path.extension().and_then(|v| v.to_str()) {
            Some("sts" | "ts" | "mts" | "cts" | "js" | "cjs" | "mjs") => (),
            _ => return Err(format!("{name}: unsupported project source extension")),
        }
        let mut native_errors = Vec::new();
        let stripped = if lang == Lang::ShakeTs {
            path.set_extension("sts.ts");
            let stripped = contracts::strip_native(&source);
            native_errors.extend(stripped.errors.into_iter().map(|e| Issue {
                line: e.line,
                column: 1,
                message: e.message,
            }));
            Some(stripped.source)
        } else {
            None
        };
        Ok(Self {
            name: name.to_owned(),
            path,
            source,
            stripped,
            native_errors,
            lang,
        })
    }

    fn original(&self) -> Buffer<'_> {
        Buffer {
            path: &self.path,
            source: self.stripped.as_deref().unwrap_or(&self.source),
        }
    }
}

struct Prepared {
    input: Input,
    signatures: Signatures,
    synthetic: Synthetic,
    is_module: bool,
    issues: Vec<Issue>,
}

impl Prepared {
    fn new(input: Input, facts: SourceFile) -> Result<Self, String> {
        if facts.root != Some(true) {
            return Err(format!("{}: missing checked project root", input.name));
        }
        facts.check_text(input.original().source)?;
        let is_module = facts.is_module.unwrap_or(false);
        let (signatures, returns) = facts.signatures()?;
        let synthetic = synthesize_with_returns(&input.source, input.lang, &returns);
        Ok(Self {
            input,
            signatures,
            synthetic,
            is_module,
            issues: Vec::new(),
        })
    }

    fn finish(self, checked: bool) -> CheckedSource {
        let module = if checked {
            parse_typed(&self.input.source, self.input.lang, &self.signatures)
        } else {
            Module::default()
        };
        CheckedSource {
            path: self.input.name,
            source: self.input.source,
            analysis: Analysis {
                module,
                issues: self.issues,
            },
        }
    }
}

/// An error in any source prevents using recovery types from this program.
/// Preserve editor coordinates and report the physical name of an .sts input.
fn errors(config: &Path, inputs: &[Input], diagnostics: Vec<Diagnostic>) -> Vec<CheckedSource> {
    let mut files = Vec::<CheckedSource>::new();
    let supplied: HashMap<_, _> = inputs.iter().map(|f| (path_key(&f.path), f)).collect();
    let mut indices = HashMap::new();
    for d in diagnostics {
        let path = d.path.as_deref().unwrap_or(config);
        let key = path_key(path);
        let local = supplied.get(&key);
        let index = *indices.entry(key).or_insert_with(|| {
            files.push(CheckedSource {
                path: local.map_or_else(|| path.display().to_string(), |f| f.name.clone()),
                source: local.map_or_else(String::new, |f| f.source.clone()),
                analysis: Analysis {
                    module: Module::default(),
                    issues: vec![],
                },
            });
            files.len() - 1
        });
        let issue = match local {
            Some(f) => d.issue(&f.path, f.original().source),
            None => Issue {
                line: d.line.unwrap_or(1).max(1),
                column: d.column.unwrap_or(1).max(1),
                message: format!("TS{}: {}", d.code, d.message),
            },
        };
        files[index].analysis.issues.push(issue);
    }
    files
}

// Every selected file needs its own diagnostic probe. A diagnostic from a
// different file (including an uninstrumented dependency) cannot be ignored.
fn check_group(
    helper: &Path,
    config: &Path,
    files: &mut [Prepared],
    group: &[usize],
) -> Result<(), String> {
    if group.is_empty() {
        return Ok(());
    }
    let overlays: HashMap<_, _> = group
        .iter()
        .map(|&i| (i, files[i].synthetic.checker_input()))
        .collect();
    let buffers: Vec<_> = files
        .iter()
        .enumerate()
        .map(|(i, f)| match overlays.get(&i) {
            Some(source) => Buffer {
                path: &f.input.path,
                source,
            },
            None => f.input.original(),
        })
        .collect();
    let report = query_project(helper, config, &buffers)?;
    let locations: HashMap<_, _> = group
        .iter()
        .map(|&i| (path_key(&files[i].input.path), i))
        .collect();
    let mut mapped = HashMap::<usize, Vec<_>>::new();
    for d in report.diagnostics {
        let Some(&i) = d.path.as_deref().and_then(|p| locations.get(&path_key(p))) else {
            let label = d.path.as_deref().unwrap_or(config).display();
            return Err(format!(
                "{label}: unexpected project diagnostic TS{}: {}",
                d.code, d.message
            ));
        };
        let offset = d.offset(&files[i].input.path, &overlays[&i])?;
        mapped
            .entry(i)
            .or_default()
            .push((offset, d.code, d.message));
    }
    for &i in group {
        let f = &mut files[i];
        f.issues = contract_issues(&f.synthetic, mapped.get(&i).map_or(&[], Vec::as_slice))
            .map_err(|e| format!("{}: {e}", f.input.name))?;
    }
    Ok(())
}

/// Verify all requested project roots in their shared TypeScript program.
/// With no explicit paths the compiler selects physical root implementations.
/// Imported dependencies contribute types but never implicit contracts.
pub fn analyze_project(config: &Path, names: &[String]) -> Result<Vec<CheckedSource>, String> {
    let inputs = names
        .iter()
        .map(|name| Input::read(name))
        .collect::<Result<Vec<_>, _>>()?;
    analyze_inputs(config, inputs)
}

/// Check a snapshot of unsaved project roots. Source errors return the
/// affected files only. No analyses use recovered or stale signatures.
pub fn analyze_buffers(
    config: &Path,
    buffers: Vec<(String, String, Lang)>,
) -> Result<Vec<CheckedSource>, String> {
    if buffers.is_empty() {
        return Err("at least one project buffer is required".into());
    }
    let inputs = buffers
        .into_iter()
        .map(|(name, source, lang)| Input::new(&name, source, lang))
        .collect::<Result<Vec<_>, _>>()?;
    analyze_inputs(config, inputs)
}

fn analyze_inputs(config: &Path, mut inputs: Vec<Input>) -> Result<Vec<CheckedSource>, String> {
    let mut paths = HashSet::new();
    for f in &inputs {
        if !paths.insert(path_key(&f.path)) {
            return Err(format!("{}: duplicate project input", f.name));
        }
    }
    // Keep each native diagnostic at its source line, including for a single
    // explicit .sts target. An invalid overlay cannot be sent to the compiler.
    if inputs.iter().any(|f| !f.native_errors.is_empty()) {
        return Ok(inputs
            .into_iter()
            .filter(|f| !f.native_errors.is_empty())
            .map(|f| CheckedSource {
                path: f.name,
                source: f.source,
                analysis: Analysis {
                    module: Module::default(),
                    issues: f.native_errors,
                },
            })
            .collect());
    }
    let helper = checker().ok_or(NEED_HELPER)?;
    let report = query_project(
        &helper,
        config,
        &inputs.iter().map(Input::original).collect::<Vec<_>>(),
    )?;
    if !report.diagnostics.is_empty() {
        return Ok(errors(config, &inputs, report.diagnostics));
    }
    let mut by_path = HashMap::new();
    for f in report.files {
        if f.root.is_none() || !f.path.is_absolute() {
            return Err(
                "expected absolute source paths and root information from a matching shakeits-tsc"
                    .into(),
            );
        }
        if by_path.insert(path_key(&f.path), f).is_some() {
            return Err("duplicate project file in compiler response".into());
        }
    }
    if inputs.is_empty() {
        let mut roots = by_path
            .values()
            .filter(|f| f.root == Some(true))
            .map(|f| &f.path)
            .collect::<Vec<_>>();
        roots.sort();
        for path in roots {
            inputs.push(Input::read(
                path.to_str().ok_or("expected a UTF-8 source path")?,
            )?);
        }
        if inputs.is_empty() {
            return Err("the project has no checked source implementations".into());
        }
    }

    let mut files = Vec::with_capacity(inputs.len());
    let mut modules = Vec::new();
    let mut scripts = Vec::new();
    for input in inputs {
        let facts = by_path
            .remove(&path_key(&input.path))
            .ok_or_else(|| format!("{}: missing compiler facts", input.name))?;
        let file = Prepared::new(input, facts)?;
        if !file.synthetic.is_empty() {
            let indices = if file.is_module {
                &mut modules
            } else {
                &mut scripts
            };
            indices.push(files.len());
        }
        files.push(file);
    }
    check_group(&helper, config, &mut files, &modules)?;
    for i in scripts {
        check_group(&helper, config, &mut files, &[i])?;
    }
    let checked = files.iter().all(|f| f.issues.is_empty());
    let mut sources: Vec<_> = files.into_iter().map(|f| f.finish(checked)).collect();
    // Lowering can fail even when TypeScript accepted every predicate.
    // Keep all original diagnostics, but expose no functions for proof or
    // export until the whole selection is valid, regardless of input order.
    if sources.iter().any(|s| !s.analysis.module.errors.is_empty()) {
        for source in &mut sources {
            source.analysis.module.functions.clear();
        }
    }
    Ok(sources)
}
