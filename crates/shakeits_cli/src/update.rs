//! `shakeits update [--version vX.Y.Z]`: replace this binary with a release.
//!
//! Shells out to `curl` and `tar` so the CLI needs no HTTP or archive crates.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const REPO: &str = "mateustozoni/shakeits";

/// Release target name for this machine (matches the archive names).
pub fn target() -> &'static str {
    target_for(std::env::consts::OS, std::env::consts::ARCH)
}

pub fn target_for(os: &str, arch: &str) -> &'static str {
    match (os, arch) {
        ("linux", "x86_64") => "x86_64-unknown-linux-musl",
        ("linux", "aarch64") => "aarch64-unknown-linux-musl",
        ("macos", "x86_64") => "x86_64-apple-darwin",
        ("macos", "aarch64") => "aarch64-apple-darwin",
        ("windows", "x86_64") => "x86_64-pc-windows-msvc",
        _ => "unsupported",
    }
}

pub fn asset_name(target: &str) -> String {
    asset_name_of("shakeits", target)
}

/// Archive name of the optional type-check helper.
pub fn tsc_asset_name(target: &str) -> String {
    asset_name_of("shakeits-tsc", target)
}

fn asset_name_of(prefix: &str, target: &str) -> String {
    let ext = if target.contains("windows") {
        "zip"
    } else {
        "tar.gz"
    };
    format!("{prefix}-{target}.{ext}")
}

/// Download URL of an asset; `version` is a tag like `v0.1.0`, or `None` for the latest.
pub fn asset_url(version: Option<&str>, asset: &str) -> String {
    match version {
        Some(v) => format!("https://github.com/{REPO}/releases/download/{v}/{asset}"),
        None => format!("https://github.com/{REPO}/releases/latest/download/{asset}"),
    }
}

/// `https://github.com/o/r/releases/tag/v1.2.3` -> `v1.2.3`.
pub fn tag_from_url(url: &str) -> Option<&str> {
    url.trim()
        .rsplit_once("/tag/")
        .map(|(_, t)| t)
        .filter(|t| !t.is_empty())
}

pub fn normalize_tag(v: &str) -> String {
    if v.starts_with('v') {
        v.to_string()
    } else {
        format!("v{v}")
    }
}

fn latest_tag() -> Option<String> {
    let out = Command::new("curl")
        .args(["-fsSLI", "-o", "/dev/null", "-w", "%{url_effective}"])
        .arg(format!("https://github.com/{REPO}/releases/latest"))
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    tag_from_url(&String::from_utf8_lossy(&out.stdout)).map(str::to_string)
}

fn curl_to(url: &str, dest: &Path) -> Result<(), i32> {
    let st = Command::new("curl")
        .args(["-fsSL", "-o"])
        .arg(dest)
        .arg(url)
        .status()
        .map_err(|_| -1)?;
    if st.success() {
        Ok(())
    } else {
        Err(st.code().unwrap_or(-1))
    }
}

fn sha256_of(file: &Path) -> Option<String> {
    for (cmd, args) in [("sha256sum", &[][..]), ("shasum", &["-a", "256"][..])] {
        if let Ok(out) = Command::new(cmd).args(args).arg(file).output()
            && out.status.success()
        {
            let s = String::from_utf8_lossy(&out.stdout);
            return s.split_whitespace().next().map(str::to_lowercase);
        }
    }
    None
}

/// Replace `dest` with `src`, even if `dest` is the running executable.
fn replace_file(src: &Path, dest: &Path) -> std::io::Result<()> {
    let staged = dest.with_extension("new");
    std::fs::copy(src, &staged)?;
    if cfg!(windows) {
        // A running .exe cannot be overwritten but can be renamed.
        let old = dest.with_extension("old");
        let _ = std::fs::remove_file(&old);
        if dest.exists() {
            std::fs::rename(dest, &old)?;
        }
    }
    std::fs::rename(&staged, dest)
}

pub fn run(args: &[String]) -> ExitCode {
    let mut version: Option<String> = None;
    let mut with_tsc = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--with-tsc" => with_tsc = true,
            "--version" => match it.next() {
                Some(v) => version = Some(normalize_tag(v)),
                None => {
                    eprintln!("usage: shakeits update [--version vX.Y.Z] [--with-tsc]");
                    return ExitCode::from(2);
                }
            },
            _ => {
                eprintln!("usage: shakeits update [--version vX.Y.Z] [--with-tsc]");
                return ExitCode::from(2);
            }
        }
    }
    let target = target();
    if target == "unsupported" {
        eprintln!(
            "error: no prebuilt release for {} {}; build from source: cargo install --git https://github.com/{REPO} shakeits_cli",
            std::env::consts::OS,
            std::env::consts::ARCH
        );
        return ExitCode::FAILURE;
    }
    let current = format!("v{}", env!("CARGO_PKG_VERSION"));
    let wanted = version.clone().or_else(latest_tag);
    let up_to_date = matches!(&wanted, Some(w) if *w == current);
    match &wanted {
        Some(_) if up_to_date => println!("shakeits is already at {current}"),
        Some(w) => println!("updating {current} -> {w}"),
        None => println!("updating from {current} to the latest release"),
    }

    let work = std::env::temp_dir().join(format!("shakeits-update-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    if let Err(e) = std::fs::create_dir_all(&work) {
        eprintln!("error: {}: {e}", work.display());
        return ExitCode::FAILURE;
    }
    let mut result = Ok(());
    if !up_to_date {
        let asset = asset_name(target);
        let url = asset_url(version.as_deref(), &asset);
        result = download_and_install(&url, &asset, &work);
    }
    if result.is_ok() && with_tsc {
        let asset = tsc_asset_name(target);
        let url = asset_url(version.as_deref(), &asset);
        result = install_tsc(&url, &asset, &work.join("tsc"));
    }
    let _ = std::fs::remove_dir_all(&work);
    match result {
        Ok(()) => {
            println!("done. Run `shakeits doctor` to check the install.");
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

/// Download `asset` into `work`, verify its checksum when the release has
/// one, and unpack it. Returns the unpacked directory.
fn fetch_and_unpack(url: &str, asset: &str, work: &Path) -> Result<PathBuf, String> {
    std::fs::create_dir_all(work).map_err(|e| e.to_string())?;
    let archive = work.join(asset);
    match curl_to(url, &archive) {
        Ok(()) => {}
        Err(22) => {
            return Err(format!(
                "no release asset {asset} at {url}\n\
                 The release may not exist yet, or has no build for this platform.\n\
                 See https://github.com/{REPO}/releases, or install from source:\n  \
                 cargo install --git https://github.com/{REPO} shakeits_cli"
            ));
        }
        Err(-1) => return Err("could not run `curl`; install it and retry".into()),
        Err(code) => return Err(format!("download failed (curl exit {code}): {url}")),
    }

    // Verify the checksum when the release has one and a hashing tool exists.
    let sum_file = work.join("asset.sha256");
    if curl_to(&format!("{url}.sha256"), &sum_file).is_ok() {
        let expected = std::fs::read_to_string(&sum_file)
            .ok()
            .and_then(|s| s.split_whitespace().next().map(str::to_lowercase));
        match (expected, sha256_of(&archive)) {
            (Some(e), Some(a)) if e != a => {
                return Err(format!(
                    "checksum mismatch for {asset}: expected {e}, got {a}"
                ));
            }
            (Some(_), None) => {
                eprintln!("warning: no sha256sum/shasum found; checksum not verified")
            }
            _ => {}
        }
    }

    let unpacked = work.join("unpacked");
    std::fs::create_dir_all(&unpacked).map_err(|e| e.to_string())?;
    let st = Command::new("tar")
        .arg("-xf")
        .arg(&archive)
        .arg("-C")
        .arg(&unpacked)
        .status()
        .map_err(|_| "could not run `tar`; install it and retry".to_string())?;
    if !st.success() {
        return Err(format!("could not unpack {asset}"));
    }
    Ok(unpacked)
}

/// Put `shakeits-tsc` next to this binary, where `--typecheck-contracts` looks.
fn install_tsc(url: &str, asset: &str, work: &Path) -> Result<(), String> {
    let unpacked = fetch_and_unpack(url, asset, work).map_err(|e| {
        format!("{e}\n(the optional shakeits-tsc helper is built best effort; it may be missing from this release)")
    })?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let dir = exe.parent().ok_or("cannot find the install directory")?;
    let name = format!("shakeits-tsc{}", std::env::consts::EXE_SUFFIX);
    let src =
        find_file(&unpacked, &name).ok_or_else(|| format!("{asset} does not contain {name}"))?;
    let dest = dir.join(&name);
    replace_file(&src, &dest).map_err(|e| {
        format!(
            "could not write {}: {e} (is the directory writable?)",
            dest.display()
        )
    })?;
    println!("  installed {}", dest.display());
    Ok(())
}

fn download_and_install(url: &str, asset: &str, work: &Path) -> Result<(), String> {
    let unpacked = fetch_and_unpack(url, asset, work)?;

    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let dir = exe.parent().ok_or("cannot find the install directory")?;
    let ext = if cfg!(windows) { ".exe" } else { "" };
    let main = find_file(&unpacked, &format!("shakeits{ext}"))
        .ok_or_else(|| format!("{asset} does not contain a shakeits binary"))?;
    replace_file(&main, &exe).map_err(|e| {
        format!(
            "could not replace {}: {e} (is the directory writable?)",
            exe.display()
        )
    })?;
    println!("  replaced {}", exe.display());
    // Keep the companions that live next to us in step.
    for file in [
        format!("shakeits-mcp{ext}"),
        format!("z3{ext}"),
        "libz3.so".to_string(),
        "libz3.dylib".to_string(),
        "libz3.dll".to_string(),
    ] {
        let target = dir.join(&file);
        if target.is_file()
            && let Some(src) = find_file(&unpacked, &file)
        {
            match replace_file(&src, &target) {
                Ok(()) => println!("  replaced {}", target.display()),
                Err(e) => eprintln!("warning: could not replace {}: {e}", target.display()),
            }
        }
    }
    Ok(())
}

/// Find `name` in `dir` or one level below it.
fn find_file(dir: &Path, name: &str) -> Option<PathBuf> {
    let direct = dir.join(name);
    if direct.is_file() {
        return Some(direct);
    }
    std::fs::read_dir(dir)
        .ok()?
        .flatten()
        .map(|e| e.path().join(name))
        .find(|p| p.is_file())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn targets_and_assets() {
        assert_eq!(target_for("linux", "x86_64"), "x86_64-unknown-linux-musl");
        assert_eq!(target_for("macos", "aarch64"), "aarch64-apple-darwin");
        assert_eq!(target_for("freebsd", "x86_64"), "unsupported");
        assert_eq!(
            asset_name("x86_64-unknown-linux-musl"),
            "shakeits-x86_64-unknown-linux-musl.tar.gz"
        );
        assert_eq!(
            asset_name("x86_64-pc-windows-msvc"),
            "shakeits-x86_64-pc-windows-msvc.zip"
        );
    }

    #[test]
    fn tsc_asset() {
        assert_eq!(
            tsc_asset_name("aarch64-apple-darwin"),
            "shakeits-tsc-aarch64-apple-darwin.tar.gz"
        );
        assert_eq!(
            tsc_asset_name("x86_64-pc-windows-msvc"),
            "shakeits-tsc-x86_64-pc-windows-msvc.zip"
        );
    }

    #[test]
    fn urls_and_tags() {
        assert_eq!(
            asset_url(Some("v0.2.0"), "a.tar.gz"),
            "https://github.com/mateustozoni/shakeits/releases/download/v0.2.0/a.tar.gz"
        );
        assert!(asset_url(None, "a.tar.gz").contains("/releases/latest/download/"));
        assert_eq!(
            tag_from_url("https://github.com/mateustozoni/shakeits/releases/tag/v0.3.1\n"),
            Some("v0.3.1")
        );
        assert_eq!(
            tag_from_url("https://github.com/mateustozoni/shakeits/releases"),
            None
        );
        assert_eq!(normalize_tag("0.1.0"), "v0.1.0");
        assert_eq!(normalize_tag("v0.1.0"), "v0.1.0");
    }

    #[test]
    fn replace_file_swaps_contents() {
        let dir = std::env::temp_dir().join(format!("shakeits-repl-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("src"), "new").unwrap();
        std::fs::write(dir.join("dest"), "old").unwrap();
        replace_file(&dir.join("src"), &dir.join("dest")).unwrap();
        assert_eq!(std::fs::read_to_string(dir.join("dest")).unwrap(), "new");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
