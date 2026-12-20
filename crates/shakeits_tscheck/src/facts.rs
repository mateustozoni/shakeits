//! Read-only, one-program query mode. All handles belong to this compilation.
//! Only owned JSON values leave a checker thread.

mod body;
mod files;
mod references;
mod shapes;

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::io;
use std::path::Path;
use std::rc::Rc;

use serde_json::{Value, json};
use ts_goport::execute::execute_tsc::{TscCompilationHooks, command_line};
use ts_goport::execute::tsc::{DiagnosticReporter, ExitStatus, System};
use ts_goport::frontend::prelude::{
    Checker, CompilerOptions, Diagnostic, GoOffsets, GoUnit, Node, ParsedCommandLine, SyntaxKind,
    TypeId, get_ecma_line_and_utf16_character_of_position, get_normalized_absolute_path,
    get_token_pos_of_node, go_byte_offset, go_string_bytes, go_string_from_utf8, go_unit_at,
    has_ambient_modifier, has_static_modifier, is_auto_accessor_property_declaration,
    is_check_js_enabled_for_file, is_external_module, is_json_source_file,
    is_statement_but_not_declaration, is_var_const, is_var_let, normalize_path, skip_parentheses,
    source_file_file_name, source_file_info, source_file_is_js, source_file_text, to_path,
};
use ts_goport::frontend::scanner::scanner_ls::get_scanner_for_source_file;
use ts_goport::frontend::tspath::Path as TsPath;
use ts_goport::gostd::context;
use ts_goport::program;

pub struct Request {
    args: Vec<String>,
    targets: Vec<String>,
}

fn absolute(name: &str) -> Result<String, String> {
    // The absolute path is unambiguous even for names starting with '@' or '-'.
    let path = std::path::absolute(name).map_err(|e| e.to_string())?;
    Ok(normalize_path(&go_string_from_utf8(
        path.into_os_string()
            .into_string()
            .map_err(|_| "expected a UTF-8 path")?,
    )))
}

fn source_path(name: &str) -> Result<String, String> {
    if name.contains('\0')
        || name.ends_with(['/', '\\'])
        || !matches!(
            Path::new(name).extension().and_then(|s| s.to_str()),
            Some("ts" | "mts" | "cts" | "js" | "mjs" | "cjs")
        )
    {
        return Err("expected a TypeScript or JavaScript source file".into());
    }
    absolute(name)
}

fn stdin() -> Result<String, String> {
    io::read_to_string(io::stdin().lock()).map_err(|e| format!("expected UTF-8 on stdin: {e}"))
}

fn buffers() -> Result<Vec<(String, String)>, String> {
    let input = stdin()?;
    let entries: Vec<HashMap<String, String>> =
        serde_json::from_str(input.strip_prefix('\u{feff}').unwrap_or(&input))
            .map_err(|e| format!("expected an array of source buffers: {e}"))?;
    if entries.is_empty() {
        return Err("--buffers requires at least one source buffer".into());
    }
    entries
        .into_iter()
        .map(|mut entry| {
            let (2, Some(path), Some(source)) =
                (entry.len(), entry.remove("path"), entry.remove("source"))
            else {
                return Err("each buffer must contain only path and source strings".into());
            };
            Ok((source_path(&path)?, source))
        })
        .collect()
}

/// Only accept paths. In particular, neither response files nor arbitrary
/// compiler flags (watch, build, emit, tracing, ...) may enter this mode.
pub fn prepare(args: &[String]) -> Result<Request, String> {
    let mut flags = vec!["--noEmit", "--pretty", "false"];
    let (project, input) = match args {
        [flag, config, rest @ ..] if flag == "--project" => (Some(absolute(config)?), rest),
        _ => (None, args),
    };
    let mut targets = Vec::new();
    let overlays = match input {
        [] if project.is_some() => Vec::new(),
        [file] if project.is_none() => {
            targets.push(source_path(file)?);
            Vec::new()
        }
        [flag, file] if flag == "--stdin" => vec![(source_path(file)?, stdin()?)],
        [flag] if flag == "--buffers" && project.is_some() => buffers()?,
        _ => return Err("expected --shakeits-facts [--stdin] FILE.ts or --shakeits-facts --project tsconfig.json [--stdin FILE.ts | --buffers]".into()),
    };
    targets.extend(overlays.iter().map(|(name, _)| name.clone()));

    let path = if let Some(config) = project {
        flags.push("--project");
        if targets.iter().any(|name| files::same_path(name, &config)) {
            return Err("the source file and project config must be distinct paths".into());
        }
        config
    } else {
        let name = &targets[0];
        if matches!(name.rsplit('.').next(), Some("js" | "mjs" | "cjs")) {
            flags.extend(["--allowJs", "--checkJs"]);
        }
        flags.extend([
            "--ignoreConfig",
            "--strict",
            "--target",
            "es2022",
            "--lib",
            "es2022,dom",
            "--skipLibCheck",
            "--types",
            "",
        ]);
        name.clone()
    };
    let mut args: Vec<_> = flags.into_iter().map(String::from).collect();
    files::install(overlays)?;
    args.push(path);
    Ok(Request { args, targets })
}

#[derive(Default)]
struct Query {
    diagnostics: Rc<RefCell<Vec<Value>>>,
    created: Cell<bool>,
    targets: Vec<String>,
    roots: RefCell<Option<HashSet<TsPath>>>,
}

impl TscCompilationHooks for Query {
    fn build_mode(&self) -> bool {
        false
    }

    fn write_file(&self) -> Option<ts_goport::emitter::program_emit::WriteFile> {
        None
    }

    fn prepare_compilation(
        &self,
        _sys: &dyn System,
        _command_line_options: &CompilerOptions,
        config_file_name: &str,
        config: &mut ParsedCommandLine,
    ) -> Result<(), ExitStatus> {
        let opt = config.compiler_options();
        // Before creating the compiler host, where content mappers can run
        // external commands. Require one strict, non-incremental program.
        let problem = if !config.content_mappers().is_empty()
            || opt.plugins.as_ref().is_some_and(|v| !v.is_empty())
            || opt.effect.is_some()
        {
            "content mappers and plugins are unsupported in facts mode"
        } else if !config.project_references().is_empty()
            || opt.is_incremental()
            || opt.watch.is_true()
            || !opt.no_emit.is_true()
            || !opt.generate_trace.is_empty()
        {
            "facts mode requires a single project without incremental builds, watch, emit or tracing"
        } else if opt.no_check.is_true()
            || [
                opt.strict,
                opt.strict_null_checks,
                opt.no_implicit_any,
                opt.no_implicit_this,
                opt.strict_function_types,
                opt.strict_bind_call_apply,
                opt.strict_builtin_iterator_return,
                opt.strict_property_initialization,
                opt.use_unknown_in_catch_variables,
                opt.always_strict,
            ]
            .into_iter()
            .any(|setting| !opt.get_strict_option_value(setting))
        {
            "facts mode requires strict checking without individual strict options disabled"
        } else {
            if !config_file_name.is_empty() {
                let roots = config.file_names_by_path();
                // Imports can pull excluded files into the program. Every
                // requested buffer must independently match the real roots.
                if let Some(target) = self.targets.iter().find(|target| {
                    !roots.contains_key(&to_path(
                        target,
                        config.get_current_directory(),
                        config.use_case_sensitive_file_names(),
                    ))
                }) {
                    let mut diagnostics = self.diagnostics.borrow_mut();
                    // A malformed config may itself explain the empty root list.
                    diagnostics.extend(
                        config
                            .get_config_file_parsing_diagnostics()
                            .iter()
                            .map(diagnostic),
                    );
                    diagnostics.push(restriction(
                        Some(target),
                        "the stdin file is outside the project's configured root files",
                    ));
                    return Err(ExitStatus::DiagnosticsPresentOutputsSkipped);
                }
                self.roots.replace(Some(roots.keys().cloned().collect()));
            }
            return Ok(());
        };
        self.diagnostics
            .borrow_mut()
            .push(restriction(None, problem));
        Err(ExitStatus::DiagnosticsPresentOutputsSkipped)
    }

    fn program_created(&self) -> Result<(), ExitStatus> {
        self.created.set(true);
        Ok(())
    }

    fn diagnostic_reporter(&self, _reporter: DiagnosticReporter) -> DiagnosticReporter {
        let diagnostics = Rc::clone(&self.diagnostics);
        Rc::new(move |d| diagnostics.borrow_mut().push(diagnostic(d)))
    }
}

fn restriction(path: Option<&str>, message: &str) -> Value {
    json!({
        "path": path.map(utf8), "start": null, "end": null, "code": 0, "message": message
    })
}

fn diagnostic(d: &Diagnostic) -> Value {
    let mut out = json!({
        "path": null, "start": null, "end": null, "code": d.code,
        "message": utf8(&d.localize(&ts_goport::locale::DEFAULT)),
    });
    if d.file.is_some() {
        out["path"] = json!(utf8(source_file_file_name(d.file)));
        let text = source_file_text(d.file);
        if d.pos >= 0 && d.pos <= d.end && d.end as usize <= text.len() {
            let (line, col) = get_ecma_line_and_utf16_character_of_position(d.file, d.pos);
            out["start"] = json!(go_byte_offset(&text, d.pos));
            out["end"] = json!(go_byte_offset(&text, d.end));
            out["line"] = json!(line + 1);
            out["column"] = json!(col + 1);
        }
    }
    out
}

// tsc-rs escapes its private marker even when it occurs in valid UTF-8.
fn utf8(value: &str) -> String {
    String::from_utf8_lossy(&go_string_bytes(value)).into_owned()
}

// Both literal types and initializers may contain unpaired JS surrogates.
fn string_units(value: &str) -> Option<Vec<u16>> {
    let mut units = Vec::new();
    let mut pos = 0;
    while pos < value.len() {
        let (unit, size) = go_unit_at(value, pos);
        pos += size;
        match unit {
            GoUnit::Char(ch) => units.extend_from_slice(ch.encode_utf16(&mut [0; 2])),
            GoUnit::Surrogate(cp) => units.push(u16::try_from(cp).ok()?),
            GoUnit::InvalidByte(_) => return None,
        }
    }
    Some(units)
}

fn string_literal(value: &str) -> Option<Value> {
    Some(json!({"string": string_units(value)?}))
}

pub fn run(sys: Rc<dyn System>, request: Request) -> Result<(i32, Vec<u8>), String> {
    let query = Query {
        targets: request.targets,
        ..Query::default()
    };
    let result = command_line(&context::background(), sys, &request.args, &query);
    let mut diagnostics = query.diagnostics.take();
    let mut files = Vec::new();
    if result.status.code() == 0 && diagnostics.is_empty() {
        if !query.created.get() {
            return Err("tsc-rs did not create a program".into());
        }
        // Resolve signatures only after ordinary tsc diagnostics have run.
        // Error recovery types (including unresolved imports) are never facts.
        let roots = query.roots.take();
        let mut seen = HashSet::new();
        for file in program::source_files() {
            if source_file_info(file).is_declaration_file
                || program::is_source_file_from_external_library(file)
                || is_json_source_file(file)
            {
                continue;
            }
            if program::skip_type_checking(file, false)
                || (source_file_is_js(file)
                    && !is_check_js_enabled_for_file(file, program::options()))
                || !source_file_info(file).comment_directives.is_empty()
            {
                diagnostics.push(restriction(
                    Some(source_file_file_name(file)),
                    "facts require checked sources without TypeScript suppression directives",
                ));
                break;
            }
            seen.insert(file);
            let mut facts =
                program::with_type_checker_for_file(file, move |checker| file_facts(checker, file));
            if let Some(roots) = &roots {
                let path = to_path(
                    source_file_file_name(file),
                    program::get_current_directory(),
                    program::use_case_sensitive_file_names(),
                );
                facts["root"] = json!(roots.contains(&path));
                facts["isModule"] = json!(is_external_module(file));
            }
            files.push(facts);
        }
        if diagnostics.is_empty()
            && let Some(target) = query
                .targets
                .iter()
                .find(|target| !seen.contains(&program::get_source_file(target)))
        {
            diagnostics.push(restriction(
                Some(target),
                "the requested file is not a checked source implementation",
            ));
        }
    } else if diagnostics.is_empty() {
        return Err(format!(
            "tsc-rs exited without diagnostics ({})",
            result.status.code()
        ));
    }
    let ok = diagnostics.is_empty();
    if !ok {
        files.clear();
    }
    let output = json!({"version": 2, "files": files, "diagnostics": diagnostics});
    let text = serde_json::to_vec(&output).map_err(|e| e.to_string())?;
    Ok((i32::from(!ok), text))
}

fn file_facts(checker: &mut Checker, file: Node) -> Value {
    let path = get_normalized_absolute_path(
        source_file_file_name(file),
        program::get_current_directory(),
    );
    let text = source_file_text(file);
    let offsets = GoOffsets::new(&text);
    let bytes = go_string_bytes(&text);
    let hash = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &byte| {
        (h ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    let mut functions = Vec::new();
    let mut classes = Vec::new();
    let mut locals = Vec::new();
    for statement in file.statements() {
        if let Some((name, decl)) = callable(statement) {
            let id = identifier(file, name, &offsets);
            if let Some(f) = signature(checker, file, decl, id, &offsets, &mut locals) {
                functions.push(f);
            }
        } else if let Some(c) = class(checker, file, statement, &offsets, &mut locals) {
            classes.push(c);
        }
    }
    json!({
        "path": utf8(&path), "byteLength": bytes.len(), "fnv1a64": format!("{hash:016x}"),
        "functions": functions, "classes": classes, "locals": locals,
        "references": references::collect(checker, file, &offsets)
    })
}

fn identifier(file: Node, name: Node, offsets: &GoOffsets) -> Value {
    json!({
        "name": utf8(name.text()),
        "start": offsets.go_offset(get_token_pos_of_node(name, file, false)),
        "end": offsets.go_offset(name.end()),
    })
}

/// The identifier joins facts to the syntax crate. For a single const arrow
/// the variable supplies the identifier and the initializer owns the signature.
fn callable(statement: Node) -> Option<(Node, Node)> {
    match statement.kind() {
        SyntaxKind::FunctionDeclaration
            if statement.name().is_some() && statement.body().is_some() =>
        {
            Some((statement.name(), statement))
        }
        SyntaxKind::VariableStatement => {
            let bindings = statement.declaration_list().declarations().nodes();
            if bindings.len() != 1 {
                return None;
            }
            let binding = bindings.get(0);
            let init = binding.initializer();
            if !is_var_const(binding)
                || binding.name().kind() != SyntaxKind::Identifier
                || init.is_nil()
            {
                return None;
            }
            let arrow = skip_parentheses(init);
            (arrow.kind() == SyntaxKind::ArrowFunction).then(|| (binding.name(), arrow))
        }
        _ => None,
    }
}

/// Visit only statement containers in supported bodies. Never descend into
/// expressions, nested functions/classes, destructuring patterns or globals.
fn collect_locals(
    checker: &mut Checker,
    file: Node,
    body: Node,
    offsets: &GoOffsets,
    locals: &mut Vec<Value>,
) {
    if body.kind() != SyntaxKind::Block {
        return;
    }
    let mut stack = vec![body];
    while let Some(node) = stack.pop() {
        if node.kind() == SyntaxKind::VariableDeclarationList {
            if is_var_let(node) || is_var_const(node) {
                for decl in node.declarations().nodes() {
                    if let Some(local) = binding(checker, file, decl, offsets) {
                        locals.push(local);
                    }
                }
            }
            continue;
        }
        // Reverse just the new children for source-order traversal, without
        // adding a Rust stack frame for every nested block.
        let start = stack.len();
        node.for_each_child(|child| {
            if is_statement_but_not_declaration(child)
                || matches!(
                    child.kind(),
                    SyntaxKind::Block
                        | SyntaxKind::VariableDeclarationList
                        | SyntaxKind::CaseBlock
                        | SyntaxKind::CaseClause
                        | SyntaxKind::DefaultClause
                        | SyntaxKind::CatchClause
                )
            {
                stack.push(child);
            }
            false
        });
        stack[start..].reverse();
    }
}

/// Parameters, locals and fields share the same checked identifier format.
fn binding(checker: &mut Checker, file: Node, decl: Node, offsets: &GoOffsets) -> Option<Value> {
    if decl.name().kind() != SyntaxKind::Identifier {
        return None;
    }
    let mut out = identifier(file, decl.name(), offsets);
    out["ty"] = Value::Null;
    if decl.kind() != SyntaxKind::Parameter || decl.dot_dot_dot_token().is_nil() {
        let ty = if decl.kind() == SyntaxKind::VariableDeclaration {
            // The JS parser attaches an effective JSDoc @type to the same
            // slot as a TS annotation. A cast on the initializer doesn't.
            out["annotated"] = json!(decl.type_().is_some());
            // Read the declaration symbol, never a narrowed use or the
            // initializer, which may have only one variant or be empty.
            let symbol = checker.get_symbol_of_declaration_exported(decl);
            if symbol.is_nil() || checker.sym(symbol).value_declaration != decl {
                return Some(out);
            }
            checker.get_type_of_symbol_exported(symbol)
        } else {
            checker.get_type_at_location(decl.name())
        };
        let optional = decl.question_token().is_some();
        if !optional {
            out["ty"] = json!(wire_type(checker, ty));
        }
        if out["ty"].is_null()
            && let Some(shape) = shapes::describe(checker, ty, optional)
        {
            out["shape"] = shape;
        }
    }
    Some(out)
}

fn signature(
    checker: &mut Checker,
    file: Node,
    decl: Node,
    mut function: Value,
    offsets: &GoOffsets,
    locals: &mut Vec<Value>,
) -> Option<Value> {
    let params = decl
        .parameters()
        .into_iter()
        .map(|p| binding(checker, file, p, offsets))
        .collect::<Option<Vec<_>>>()?;
    function["parameters"] = Value::Array(params);
    function["body"] = json!(body::read(file, decl.body(), offsets));
    collect_locals(checker, file, decl.body(), offsets, locals);
    if decl.kind() == SyntaxKind::Constructor {
        // The verifier reconstructs the instance from the checked fields.
        function["returnType"] = Value::Null;
        return Some(function);
    }
    let sig = checker.get_signature_from_declaration(decl);
    let result = checker.get_return_type_of_signature(sig);
    function["returnType"] = json!(wire_type(checker, result));
    if function["returnType"].is_null()
        && let Some(shape) = shapes::describe(checker, result, false)
    {
        function["returnShape"] = shape;
    }
    Some(function)
}

/// The constructor node has no name. Scan the first token after its modifiers
/// to skip trivia (including comments that mention 'constructor').
fn constructor(file: Node, decl: Node, offsets: &GoOffsets) -> Option<Value> {
    let modifiers = decl.modifiers();
    let pos = if modifiers.is_some() {
        modifiers.end()
    } else {
        decl.pos()
    };
    let text = source_file_text(file);
    let scanner = get_scanner_for_source_file(file, &text, pos);
    if scanner.token() != SyntaxKind::ConstructorKeyword {
        return None;
    }
    Some(json!({
        "name": "constructor",
        "start": offsets.go_offset(scanner.token_start()),
        "end": offsets.go_offset(scanner.token_end()),
    }))
}

fn class(
    checker: &mut Checker,
    file: Node,
    decl: Node,
    offsets: &GoOffsets,
    locals: &mut Vec<Value>,
) -> Option<Value> {
    if decl.kind() != SyntaxKind::ClassDeclaration
        || decl.name().is_nil()
        || decl.name().kind() != SyntaxKind::Identifier
        || !decl.type_parameters().is_empty()
        || decl.heritage_clauses().is_some()
        || has_ambient_modifier(decl)
    {
        return None;
    }
    let mut fields = Vec::new();
    let mut methods = Vec::new();
    for member in decl.members() {
        let is_static = has_static_modifier(member);
        let name = match member.kind() {
            SyntaxKind::PropertyDeclaration
                if !is_static
                    && !is_auto_accessor_property_declaration(member)
                    && !has_ambient_modifier(member) =>
            {
                if let Some(field) = binding(checker, file, member, offsets) {
                    fields.push(field);
                }
                continue;
            }
            SyntaxKind::Constructor if !is_static && member.body().is_some() => {
                constructor(file, member, offsets)
            }
            SyntaxKind::MethodDeclaration
                if member.body().is_some()
                    && member.type_parameters().is_empty()
                    && member.name().kind() == SyntaxKind::Identifier =>
            {
                Some(identifier(file, member.name(), offsets))
            }
            _ => continue,
        };
        if let Some(name) = name
            && let Some(mut method) = signature(checker, file, member, name, offsets, locals)
        {
            method["static"] = json!(is_static);
            methods.push(method);
        }
    }
    let mut out = identifier(file, decl.name(), offsets);
    out["fields"] = Value::Array(fields);
    out["methods"] = Value::Array(methods);
    Some(out)
}

/// Exact checker identities only. Printed names can hide aliases or conflate
/// literals, intersections, tuples, enums and user-defined Array lookalikes.
fn primitive(checker: &Checker, ty: TypeId) -> Option<&'static str> {
    if ty == checker.get_number_type() {
        Some("number")
    } else if ty == checker.get_string_type() {
        Some("string")
    } else if ty == checker.get_boolean_type() {
        Some("boolean")
    } else {
        None
    }
}

fn wire_type(checker: &mut Checker, ty: TypeId) -> Option<String> {
    if ty == checker.get_void_type() {
        return Some("void".into());
    }
    if checker.is_array_type(ty) {
        let element = checker.get_element_type_of_array_type(ty);
        let primitive = primitive(checker, element)?;
        let qualifier = if checker.is_readonly_array_type(ty) {
            "readonly "
        } else {
            ""
        };
        return Some(format!("{qualifier}{primitive}[]"));
    }
    primitive(checker, ty).map(String::from)
}
