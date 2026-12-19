//! `shakeits update [--version vX.Y.Z]`: replace this binary with a release.
//!
//! Shells out to `curl` and `tar` so the CLI needs no HTTP or archive crates.

use std::fs;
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
        .args(["-q", "-fsSLI", "--proto", "=https", "-o"])
        .arg(if cfg!(windows) { "NUL" } else { "/dev/null" })
        .args(["-w", "%{url_effective}"])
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
        .args(["-q", "-fsSL", "--proto", "=https", "-o"])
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

fn is_sha256(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())
}

/// One GNU-format digest, with the exact asset name. The Windows release
/// uses the binary marker (*) while Unix builds use the text marker (space).
fn expected_digest<'a>(sidecar: &'a str, asset: &str) -> Option<&'a str> {
    let line = sidecar
        .strip_suffix("\r\n")
        .or_else(|| sidecar.strip_suffix('\n'))
        .unwrap_or(sidecar);
    let (digest, name) = line.split_once(' ')?;
    let name = name.strip_prefix([' ', '*'])?;
    (is_sha256(digest) && name == asset).then_some(digest)
}

fn sha256_of(file: &Path) -> Option<String> {
    #[cfg(windows)]
    {
        // certutil's surrounding messages are localized. Only use a complete
        // line of exactly 64 hex digits following a successful invocation.
        let out = Command::new("certutil.exe")
            .arg("-hashfile")
            .arg(file)
            .arg("SHA256")
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .map(str::trim)
            .find(|s| is_sha256(s))
            .map(str::to_string)
    }
    #[cfg(not(windows))]
    {
        for (cmd, args) in [("sha256sum", &[][..]), ("shasum", &["-a", "256"][..])] {
            if let Ok(out) = Command::new(cmd)
                .args(args)
                .stdin(fs::File::open(file).ok()?)
                .output()
                && out.status.success()
                && let Some(digest) = String::from_utf8_lossy(&out.stdout)
                    .split_whitespace()
                    .next()
                && is_sha256(digest)
            {
                return Some(digest.to_string());
            }
        }
        None
    }
}

fn verify_digest(archive: &Path, asset: &str, sidecar: &str) -> Result<(), String> {
    let expected = expected_digest(sidecar, asset)
        .ok_or_else(|| format!("malformed checksum or wrong filename in {asset}.sha256"))?;
    let got = sha256_of(archive).ok_or_else(|| {
        format!(
            "could not compute SHA-256 for {asset} (requires sha256sum, shasum or Windows certutil)"
        )
    })?;
    if !got.eq_ignore_ascii_case(expected) {
        return Err(format!(
            "checksum mismatch for {asset}: expected {expected}, got {got}"
        ));
    }
    Ok(())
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

    let result = if up_to_date && !with_tsc {
        Ok(())
    } else {
        std::env::current_exe()
            .map_err(|e| e.to_string())
            .and_then(|exe| update(&exe, wanted.as_deref(), !up_to_date, with_tsc))
    };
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

/// No extraction until both the download and its matching digest succeeded.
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

    let sum_file = work.join("asset.sha256");
    curl_to(&format!("{url}.sha256"), &sum_file)
        .map_err(|code| format!("required {asset}.sha256 download failed (curl exit {code})"))?;
    let sidecar =
        fs::read_to_string(&sum_file).map_err(|e| format!("could not read {asset}.sha256: {e}"))?;
    verify_digest(&archive, asset, &sidecar)?;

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
    let folder = asset
        .strip_suffix(".zip")
        .or_else(|| asset.strip_suffix(".tar.gz"))
        .unwrap();
    Ok(unpacked.join(folder))
}

type Plan = Vec<(PathBuf, PathBuf)>;

fn required_file(folder: &Path, name: &str) -> Result<PathBuf, String> {
    let path = folder.join(name);
    if !path.is_file() || path.is_symlink() {
        return Err(format!("missing regular file {}", path.display()));
    }
    Ok(path)
}

fn plan_helper(folder: &Path, dir: &Path, plan: &mut Plan) -> Result<(), String> {
    let exe = format!("shakeits-tsc{}", std::env::consts::EXE_SUFFIX);
    for name in [&exe[..], "LICENSE-tsc-rs.txt", "NOTICE-tsc-rs.txt"] {
        // v0.4.0 predates the consolidated third-party notices.
        if name == "NOTICE-tsc-rs.txt"
            && !folder.join(name).try_exists().map_err(|e| e.to_string())?
        {
            continue;
        }
        plan.push((required_file(folder, name)?, dir.join(name)));
    }
    Ok(())
}

/// Extract on the destination filesystem so promotion and rollback are renames.
/// Never replace the CLI before a requested helper has also been verified.
fn update(exe: &Path, version: Option<&str>, core: bool, helper: bool) -> Result<(), String> {
    let dir = exe.parent().ok_or("cannot find the install directory")?;
    let work = dir.join(format!(".shakeits-update-{}", std::process::id()));
    fs::create_dir(&work).map_err(|e| format!("cannot create {}: {e}", work.display()))?;
    let backup = work.join("previous");
    let mut plan = Plan::new();
    let mut keep_backup = false;
    let result = (|| {
        if core {
            let asset = asset_name(target());
            let folder = fetch_and_unpack(&asset_url(version, &asset), &asset, &work.join("core"))?;
            let ext = std::env::consts::EXE_SUFFIX;
            for file in [
                format!("shakeits-mcp{ext}"),
                format!("z3{ext}"),
                "libz3.so".into(),
                "libz3.dylib".into(),
                "libz3.dll".into(),
            ] {
                let dest = dir.join(&file);
                if dest.try_exists().map_err(|e| e.to_string())? {
                    plan.push((required_file(&folder, &file)?, dest));
                }
            }
            plan.push((
                required_file(&folder, &format!("shakeits{ext}"))?,
                exe.to_owned(),
            ));
        }
        if helper {
            let asset = tsc_asset_name(target());
            let folder = fetch_and_unpack(&asset_url(version, &asset), &asset, &work.join("tsc"))?;
            plan_helper(&folder, dir, &mut plan)?;
        }
        install(&plan, &backup, &mut keep_backup)
    })();
    #[cfg(windows)]
    if result.is_ok() {
        // An open Windows executable can be renamed but not deleted. Keep
        // at most one previous version, separate from the download area.
        for (i, (_, dest)) in plan.iter().enumerate() {
            let old = backup.join(i.to_string());
            if let Err(e) = fs::remove_file(&old)
                && e.kind() == std::io::ErrorKind::PermissionDenied
                && let Some(name) = dest.file_name()
            {
                let previous = dir.join(format!(".{}.shakeits-old", name.to_string_lossy()));
                if let Err(e) = fs::rename(&old, &previous) {
                    eprintln!("warning: could not move {} aside: {e}", old.display());
                }
            }
        }
    }
    if !keep_backup && let Err(e) = fs::remove_dir_all(&work) {
        eprintln!("warning: could not remove {}: {e}", work.display());
    }
    result?;
    for (_, dest) in plan {
        println!("  installed {}", dest.display());
    }
    Ok(())
}

/// Roll back the whole batch on a failed move, including the file whose
/// original was just moved aside. Retain backups if recovery itself fails.
fn install(plan: &Plan, backup: &Path, keep_backup: &mut bool) -> Result<(), String> {
    fs::create_dir(backup).map_err(|e| e.to_string())?;
    let mut applied = Vec::new();
    for (i, (src, dest)) in plan.iter().enumerate() {
        let result = (|| -> std::io::Result<()> {
            let old = backup.join(i.to_string());
            if dest.try_exists()? {
                if !dest.is_file() || dest.is_symlink() {
                    return Err(std::io::Error::other("expected an ordinary file"));
                }
                // Renaming works even for the running executable on Windows.
                fs::rename(dest, &old)?;
            }
            applied.push((dest, old));
            fs::rename(src, dest)
        })();
        if let Err(e) = result {
            let mut msg = format!("could not install {}: {e}", dest.display());
            for (dest, old) in applied.into_iter().rev() {
                let restored = if old.is_file() {
                    fs::rename(&old, dest)
                } else if dest.exists() {
                    fs::remove_file(dest)
                } else {
                    Ok(())
                };
                if let Err(e) = restored {
                    *keep_backup = true;
                    msg.push_str(&format!(
                        "\ncould not restore {}: {e}. Check {}",
                        dest.display(),
                        backup.display()
                    ));
                }
            }
            return Err(msg);
        }
    }
    Ok(())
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

    const DIGEST: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

    fn fixture(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("shakeits-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        dir
    }

    #[test]
    fn digest_requires_one_complete_record_for_this_archive() {
        for marker in ["  ", " *"] {
            let ok = format!("{DIGEST}{marker}asset.zip\r\n");
            assert_eq!(expected_digest(&ok, "asset.zip"), Some(DIGEST));
        }
        for bad in [
            String::new(),
            DIGEST.to_string(),
            format!("{}  asset.zip", &DIGEST[..63]),
            format!("{}  asset.zip", "g".repeat(64)),
            format!("{DIGEST}  other.zip"),
            format!("{DIGEST}  asset.zip\n{DIGEST}  asset.zip"),
        ] {
            assert_eq!(expected_digest(&bad, "asset.zip"), None);
        }
    }

    #[test]
    fn verifies_downloaded_bytes_and_fails_closed() {
        let dir = fixture("checksum");
        let path = dir.join("archive with spaces");
        let sidecar = format!("{} *asset.zip\n", DIGEST.to_uppercase());
        fs::write(&path, b"abc").unwrap();
        verify_digest(&path, "asset.zip", &sidecar).unwrap();
        fs::write(&path, b"abcd").unwrap();
        assert!(
            verify_digest(&path, "asset.zip", &sidecar)
                .unwrap_err()
                .contains("mismatch")
        );
        fs::remove_file(&path).unwrap();
        assert!(verify_digest(&path, "asset.zip", &sidecar).is_err());
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn failed_install_restores_every_original() {
        let dir = fixture("rollback");
        let dest = dir.join("installed");
        let new = dir.join("fresh");
        let last = dir.join("other");
        fs::write(&dest, b"old").unwrap();
        fs::write(&last, b"old too").unwrap();
        fs::write(dir.join("one"), b"new").unwrap();
        fs::write(dir.join("two"), b"new too").unwrap();
        let plan = vec![
            (dir.join("one"), dest.clone()),
            (dir.join("two"), new.clone()),
            (dir.join("missing"), last.clone()),
        ];
        let mut keep = false;
        assert!(install(&plan, &dir.join("backup"), &mut keep).is_err());
        assert!(!keep && !new.exists());
        assert_eq!(fs::read(dest).unwrap(), b"old");
        assert_eq!(fs::read(last).unwrap(), b"old too");
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn helper_includes_licenses_and_optional_notices() {
        let dir = fixture("notices");
        let dest = dir.join("bin");
        fs::create_dir(&dest).unwrap();
        let exe = format!("shakeits-tsc{}", std::env::consts::EXE_SUFFIX);
        fs::write(dir.join(&exe), b"executable").unwrap();
        assert!(plan_helper(&dir, &dest, &mut Plan::new()).is_err());
        fs::write(dir.join("LICENSE-tsc-rs.txt"), b"license").unwrap();
        let mut old_plan = Plan::new();
        plan_helper(&dir, &dest, &mut old_plan).unwrap();
        assert_eq!(old_plan.len(), 2);
        fs::write(dir.join("NOTICE-tsc-rs.txt"), b"notice").unwrap();
        let mut plan = Plan::new();
        plan_helper(&dir, &dest, &mut plan).unwrap();
        let mut keep = false;
        install(&plan, &dir.join("backup"), &mut keep).unwrap();
        assert_eq!(fs::read(dest.join(exe)).unwrap(), b"executable");
        assert_eq!(
            fs::read(dest.join("LICENSE-tsc-rs.txt")).unwrap(),
            b"license"
        );
        assert_eq!(fs::read(dest.join("NOTICE-tsc-rs.txt")).unwrap(), b"notice");
        fs::remove_dir_all(&dir).unwrap();
    }
}
