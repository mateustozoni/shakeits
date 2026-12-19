//! `shakeits init [DIR]`: scaffold a project.

use std::path::Path;
use std::process::ExitCode;

use crate::config;

pub const HELLO: &str = "\
// A first ShakeITS file. Run `shakeits check hello.sts`.
// Try breaking `clamp` (say, return `x` instead of `hi` in the last line)
// and run the check again to see a counterexample.

@context
Keeps a reading inside the sensor's range. Callers pass the range they
configured, so `lo <= hi` always holds on their side.
@end
@requires lo <= hi
@ensures lo <= result && result <= hi
export function clamp(x: number, lo: number, hi: number): number {
  const low = x < lo ? lo : x;
  return low > hi ? hi : low;
}
";

pub const AGENTS_MD: &str = "\
# Agent instructions

This project uses ShakeITS: functions carry `@requires` / `@ensures` contracts
that `shakeits check` proves with Z3. Contracts are the specification; the
proof decides whether the code meets it.

| To write | Read first |
| --- | --- |
| `.sts`, or `.ts` / `.js` with `@requires` / `@ensures` | the `shakeits` skill (`.claude/skills/shakeits/SKILL.md`; copy it from https://github.com/mateustozoni/shakeits/tree/main/skills/shakeits) |

Before you start, run `shakeits doctor` (needs `shakeits` and `z3`). Run
`shakeits check <file>` after every edit and go by its exit status. Never
weaken a contract just to make a proof pass.
";

pub const CLAUDE_MD: &str = "@AGENTS.md\n";

/// What `init` would write, as (relative path, contents).
fn files() -> [(&'static str, &'static str); 4] {
    [
        (config::FILE_NAME, config::STARTER),
        ("hello.sts", HELLO),
        ("AGENTS.md", AGENTS_MD),
        ("CLAUDE.md", CLAUDE_MD),
    ]
}

/// Write the starter files into `dir`, skipping any that exist.
/// Returns (created, skipped) relative names.
pub fn scaffold(dir: &Path) -> std::io::Result<(Vec<&'static str>, Vec<&'static str>)> {
    std::fs::create_dir_all(dir)?;
    let (mut created, mut skipped) = (Vec::new(), Vec::new());
    for (name, body) in files() {
        let path = dir.join(name);
        if path.exists() {
            skipped.push(name);
        } else {
            std::fs::write(&path, body)?;
            created.push(name);
        }
    }
    Ok((created, skipped))
}

/// The agent skill, embedded so `init --skill` works offline.
const SKILL_FILES: [(&str, &str); 4] = [
    (
        "SKILL.md",
        include_str!("../../../skills/shakeits/SKILL.md"),
    ),
    (
        "references/errors.md",
        include_str!("../../../skills/shakeits/references/errors.md"),
    ),
    (
        "references/context.md",
        include_str!("../../../skills/shakeits/references/context.md"),
    ),
    (
        "references/lean.md",
        include_str!("../../../skills/shakeits/references/lean.md"),
    ),
];

/// Write the skill into `<dir>/.claude/skills/shakeits`, replacing older copies.
pub fn install_skill(dir: &Path) -> std::io::Result<Vec<std::path::PathBuf>> {
    let root = dir.join(".claude/skills/shakeits");
    let mut written = Vec::new();
    for (name, body) in SKILL_FILES {
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().expect("has parent"))?;
        std::fs::write(&path, body)?;
        written.push(path);
    }
    Ok(written)
}

pub fn run(args: &[String]) -> ExitCode {
    let skill = args.iter().any(|a| a == "--skill");
    let rest: Vec<&String> = args.iter().filter(|a| *a != "--skill").collect();
    let dir = match rest.as_slice() {
        [] => ".",
        [d] if !d.starts_with('-') => d.as_str(),
        _ => {
            eprintln!("usage: shakeits init [--skill] [DIR]");
            return ExitCode::from(2);
        }
    };
    if skill {
        match install_skill(Path::new(dir)) {
            Ok(files) => files
                .iter()
                .for_each(|p| println!("wrote   {}", p.display())),
            Err(e) => {
                eprintln!("error: {dir}: {e}");
                return ExitCode::from(2);
            }
        }
    }
    match scaffold(Path::new(dir)) {
        Ok((created, skipped)) => {
            for n in &created {
                println!("created {}", Path::new(dir).join(n).display());
            }
            for n in &skipped {
                println!(
                    "kept    {} (already exists)",
                    Path::new(dir).join(n).display()
                );
            }
            let prefix = if dir == "." {
                String::new()
            } else {
                format!("cd {dir} && ")
            };
            println!("\nNext: {prefix}shakeits check hello.sts");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {dir}: {e}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use shakeits_syntax::{Lang, parse_module_as};

    #[test]
    fn scaffold_creates_then_keeps() {
        let dir = std::env::temp_dir().join(format!("shakeits-init-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (created, skipped) = scaffold(&dir).unwrap();
        assert_eq!(created.len(), 4);
        assert!(skipped.is_empty());
        std::fs::write(dir.join("AGENTS.md"), "mine").unwrap();
        let (created, skipped) = scaffold(&dir).unwrap();
        assert!(created.is_empty());
        assert_eq!(skipped.len(), 4);
        assert_eq!(
            std::fs::read_to_string(dir.join("AGENTS.md")).unwrap(),
            "mine"
        );
        let cfg = std::fs::read_to_string(dir.join(config::FILE_NAME)).unwrap();
        assert!(config::parse(&cfg).is_ok());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn skill_installs() {
        let dir = std::env::temp_dir().join(format!("shakeits-skill-{}", std::process::id()));
        let files = install_skill(&dir).unwrap();
        assert_eq!(files.len(), 4);
        let skill = std::fs::read_to_string(dir.join(".claude/skills/shakeits/SKILL.md")).unwrap();
        assert!(skill.starts_with("---\nname: shakeits"));
        for reference in ["errors", "context", "lean"] {
            let relative = format!("references/{reference}.md");
            assert!(skill.contains(&relative));
            assert!(dir.join(".claude/skills/shakeits").join(relative).is_file());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn hello_parses_cleanly() {
        let m = parse_module_as(HELLO, Lang::ShakeTs);
        assert!(m.errors.is_empty(), "{:?}", m.errors);
        assert!(m.functions.iter().any(|f| f.name == "clamp" && f.verify));
    }
}
