//! `shakeits.toml`: a tiny reader for the few settings the CLI has.
//!
//! Only what we need is supported: `[section]` headers, `key = value` lines,
//! quoted strings, integers, booleans and `#` comments. That keeps the binary
//! free of a TOML dependency.

use std::path::{Path, PathBuf};

pub const FILE_NAME: &str = "shakeits.toml";

#[derive(Debug, Default, Clone, PartialEq)]
pub struct Config {
    /// `[z3] path`: solver binary.
    pub z3_path: Option<String>,
    /// `[z3] timeout`: per-obligation timeout in seconds.
    pub timeout: Option<u32>,
    /// `[check] require_context`.
    pub require_context: Option<bool>,
    /// `[check] require_termination`.
    pub require_termination: Option<bool>,
    /// `[check] strict`: report TypeScript holes (see `shakeits check --strict`).
    pub strict: Option<bool>,
    /// `[check] float`: model `number` as an IEEE 754 double (see `shakeits check --float`).
    pub float: Option<bool>,
    /// `[check] typecheck_contracts`: type-check contracts (needs `shakeits-tsc`).
    pub typecheck_contracts: Option<bool>,
    /// Use checked compiler signatures and project-relative contract overlays.
    pub typed: Option<bool>,
    /// Strict tsconfig for typed checks, relative to this shakeits.toml.
    pub project: Option<PathBuf>,
    /// `[context] command`: program that writes `@context` text (see `context --fill`).
    pub context_command: Option<String>,
    /// `[context] timeout`: seconds that command may take per function.
    pub context_timeout: Option<u32>,
}

pub fn parse(text: &str) -> Result<Config, String> {
    let mut cfg = Config::default();
    let mut section = String::new();
    for (n, raw) in text.lines().enumerate() {
        let line = strip_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        let at = |msg: &str| format!("line {}: {msg}", n + 1);
        if let Some(rest) = line.strip_prefix('[') {
            let name = rest
                .strip_suffix(']')
                .ok_or_else(|| at("unterminated section header"))?;
            section = name.trim().to_string();
            continue;
        }
        let (key, value) = line
            .split_once('=')
            .ok_or_else(|| at("expected `key = value`"))?;
        let (key, value) = (key.trim(), value.trim());
        match (section.as_str(), key) {
            ("z3", "path") => {
                cfg.z3_path = Some(string(value).ok_or_else(|| at("expected a string"))?)
            }
            ("z3", "timeout") => {
                cfg.timeout = Some(value.parse().map_err(|_| at("expected a whole number"))?)
            }
            ("check", "require_context") => {
                cfg.require_context =
                    Some(parse_bool(value).ok_or_else(|| at("expected true or false"))?)
            }
            ("check", "require_termination") => {
                cfg.require_termination =
                    Some(parse_bool(value).ok_or_else(|| at("expected true or false"))?)
            }
            ("check", "strict") => {
                cfg.strict = Some(parse_bool(value).ok_or_else(|| at("expected true or false"))?)
            }
            ("check", "float") => {
                cfg.float = Some(parse_bool(value).ok_or_else(|| at("expected true or false"))?)
            }
            ("check", "typecheck_contracts") => {
                cfg.typecheck_contracts =
                    Some(parse_bool(value).ok_or_else(|| at("expected true or false"))?)
            }
            ("check", "typed") => {
                cfg.typed = Some(parse_bool(value).ok_or_else(|| at("expected true or false"))?)
            }
            ("check", "project") => {
                let p = string(value)
                    .filter(|s| !s.trim().is_empty())
                    .ok_or_else(|| at("expected a tsconfig path in quotes"))?;
                cfg.project = Some(PathBuf::from(p));
            }
            ("context", "command") => {
                cfg.context_command = Some(string(value).ok_or_else(|| at("expected a string"))?)
            }
            ("context", "timeout") => {
                cfg.context_timeout =
                    Some(value.parse().map_err(|_| at("expected a whole number"))?)
            }
            // Unknown keys are ignored so newer config files still load.
            _ => {}
        }
    }
    Ok(cfg)
}

fn parse_bool(value: &str) -> Option<bool> {
    match value {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

/// Remove a trailing `# comment`, ignoring `#` inside a quoted string.
fn strip_comment(line: &str) -> &str {
    let mut in_str = false;
    for (i, c) in line.char_indices() {
        match c {
            '"' => in_str = !in_str,
            '#' if !in_str => return &line[..i],
            _ => {}
        }
    }
    line
}

fn string(v: &str) -> Option<String> {
    let inner = v.strip_prefix('"')?.strip_suffix('"')?;
    Some(inner.replace("\\\\", "\\").replace("\\\"", "\""))
}

/// Find `shakeits.toml` in `start` or any parent directory.
pub fn find(start: &Path) -> Option<PathBuf> {
    start
        .ancestors()
        .map(|d| d.join(FILE_NAME))
        .find(|p| p.is_file())
}

/// Load the nearest config from the current directory upward.
/// Returns the path it came from (if any) and the settings.
pub fn load() -> Result<(Option<PathBuf>, Config), String> {
    let Ok(cwd) = std::env::current_dir() else {
        return Ok((None, Config::default()));
    };
    load_from(&cwd)
}

/// Load the nearest config from `dir` upward (what an editor wants: the
/// settings of the file being edited, not of the server's cwd).
pub fn load_from(dir: &Path) -> Result<(Option<PathBuf>, Config), String> {
    match find(dir) {
        None => Ok((None, Config::default())),
        Some(p) => {
            let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            let mut cfg = parse(&text).map_err(|e| format!("{}: {e}", p.display()))?;
            if let (Some(project), Some(dir)) = (&mut cfg.project, p.parent()) {
                *project = dir.join(&*project);
            }
            Ok((Some(p), cfg))
        }
    }
}

/// Pick the solver: `--z3`, `$SHAKEITS_Z3`, config, a `z3` next to the
/// running binary (the release archives bundle one), then `z3` on `PATH`.
pub fn resolve_z3(flag: Option<&str>, cfg: &Config) -> PathBuf {
    if let Some(f) = flag {
        return PathBuf::from(f);
    }
    if let Ok(v) = std::env::var("SHAKEITS_Z3") {
        return PathBuf::from(v);
    }
    if let Some(p) = &cfg.z3_path {
        return PathBuf::from(p);
    }
    if let Some(p) = bundled_z3() {
        return p;
    }
    PathBuf::from("z3")
}

pub fn bundled_z3() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let dir = exe.parent()?;
    let name = if cfg!(windows) { "z3.exe" } else { "z3" };
    [dir.join(name), dir.join("bin").join(name)]
        .into_iter()
        .find(|p| p.is_file())
}

pub const STARTER: &str = "\
# ShakeITS project settings. Every line is optional.

[z3]
# Solver binary. Default: $SHAKEITS_Z3, a z3 next to shakeits, then `z3` on PATH.
# Setting it skips the z3 bundled next to shakeits.
# path = \"z3\"
# Seconds the solver may spend on one obligation.
timeout = 10

[check]
# Fail when a verified function's @context is missing, unstamped or stale.
require_context = false
# Fail when a verified function has a loop without @decreases, or may recurse forever.
require_termination = false
# Also fail on TypeScript holes: any, casts, non-null `!`, @ts-ignore, eval, declare.
strict = false
# Resolve imports and infer function signatures with the optional shakeits-tsc helper.
typed = false
# Optionally select a strict TypeScript project (also enables typed checks).
# project = \"tsconfig.json\"

[context]
# Program `shakeits context --fill` runs to write @context text: it gets one
# function's prompt on stdin and prints the text on stdout. Split on spaces,
# no shell. Also settable with $SHAKEITS_CONTEXT_CMD.
# command = \"claude -p\"
# Seconds that command may take per function.
# timeout = 120
";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_requires_a_boolean() {
        assert_eq!(parse("[check]\ntyped = true\n").unwrap().typed, Some(true));
        assert!(parse("[check]\ntyped = 1\n").is_err());
    }

    #[test]
    fn parses_starter_file() {
        let c = parse(STARTER).unwrap();
        // Left unset so the z3 bundled with the release archives is used.
        assert_eq!(c.z3_path, None);
        assert_eq!(c.timeout, Some(10));
        assert_eq!(c.require_context, Some(false));
        assert_eq!(c.strict, Some(false));
    }

    #[test]
    fn context_section() {
        let c = parse("[context]\ncommand = \"claude -p \\\"a b\\\"\"\ntimeout = 30\n").unwrap();
        assert_eq!(c.context_command.as_deref(), Some("claude -p \"a b\""));
        assert_eq!(c.context_timeout, Some(30));
        assert!(parse("[context]\ntimeout = x\n").is_err());
    }

    #[test]
    fn strict_key() {
        let c = parse("[check]\nstrict = true\n").unwrap();
        assert_eq!(c.strict, Some(true));
        assert!(parse("[check]\nstrict = 1\n").is_err());
    }

    #[test]
    fn float_key() {
        let c = parse("[check]\nfloat = true\n").unwrap();
        assert_eq!(c.float, Some(true));
        assert!(parse("[check]\nfloat = yes\n").is_err());
    }

    #[test]
    fn comments_and_unknown_keys() {
        let c =
            parse("[z3]\npath = \"/opt/z#3\" # trailing\nfuture = 1\n[other]\nx = y\n").unwrap();
        assert_eq!(c.z3_path.as_deref(), Some("/opt/z#3"));
        assert_eq!(c.timeout, None);
    }

    #[test]
    fn errors_name_the_line() {
        assert!(
            parse("[z3]\ntimeout = soon\n")
                .unwrap_err()
                .starts_with("line 2")
        );
        assert!(parse("[z3\n").unwrap_err().starts_with("line 1"));
        assert!(parse("just words\n").is_err());
        assert!(parse("[check]\nrequire_context = yes\n").is_err());
    }

    #[test]
    fn finds_config_in_parent_dirs() {
        let dir = std::env::temp_dir().join(format!("shakeits-cfg-{}", std::process::id()));
        let sub = dir.join("a/b");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(dir.join(FILE_NAME), "[z3]\ntimeout = 3\n").unwrap();
        assert_eq!(find(&sub), Some(dir.join(FILE_NAME)));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
