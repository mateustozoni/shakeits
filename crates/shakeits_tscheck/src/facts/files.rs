//! All tsc-rs parser workers open their own filesystem. Install the same
//! read-only overlay on each one before constructing the compiler system.

use std::collections::{HashMap, HashSet};
use std::io;
use std::rc::Rc;
use std::sync::Arc;
use std::time::SystemTime;

use ts_goport::frontend::nativepath::is_symlink_or_reparse_point;
use ts_goport::frontend::tspath::{
    get_base_file_name, get_canonical_file_name, get_directory_path, normalize_path,
};
use ts_goport::frontend::vfs::{
    Common, Entries, FileInfo, FileMode, Fs, FsError, OsOverride, filepath_from_slash,
    go_string_from_os, install_os_override, os_dir_fs, os_fs_realpath, os_path,
};
use ts_goport::scanner_util::{go_len, go_string_from_utf8};

const CASE_SENSITIVE: bool = !cfg!(any(windows, target_os = "macos"));

struct Source {
    path: String,
    text: String,
}

#[derive(Default)]
struct Overlay {
    sources: HashMap<String, Source>,
    dirs: HashMap<String, Entries>,
}

fn key(path: &str) -> String {
    get_canonical_file_name(&normalize_path(path), CASE_SENSITIVE)
}

pub(super) fn same_path(a: &str, b: &str) -> bool {
    a == b || key(a) == key(b)
}

impl Overlay {
    fn insert(&mut self, path: String, text: String) -> Result<(), String> {
        let id = key(&path);
        if self.sources.contains_key(&id) {
            return Err(format!("duplicate source buffer path: {path}"));
        }
        if self.dirs.contains_key(&id) || os_path(&path).is_dir() {
            return Err(format!("source buffer path is a directory: {path}"));
        }
        // Register the file and every missing parent. The compiler discovers
        // these names through include globs and through module resolution.
        let mut dir = get_directory_path(&path);
        let mut name = get_base_file_name(&path);
        let mut file = true;
        loop {
            let parent = key(&dir);
            if self.sources.contains_key(&parent) || os_path(&dir).is_file() {
                return Err(format!("source buffer parent is a file: {dir}"));
            }
            let known = self.dirs.contains_key(&parent);
            let entries = self.dirs.entry(parent).or_default();
            if file {
                entries.files.push(name);
            } else {
                entries.directories.push(name);
            }
            let next = get_directory_path(&dir);
            if known || next == dir || os_path(&dir).is_dir() {
                break;
            }
            name = get_base_file_name(&dir);
            dir = next;
            file = false;
        }
        self.sources.insert(
            id,
            Source {
                path,
                text: go_string_from_utf8(text),
            },
        );
        Ok(())
    }
}

struct Files {
    disk: Common,
    overlay: Arc<Overlay>,
}

pub fn install(sources: Vec<(String, String)>) -> Result<(), String> {
    let mut overlay = Overlay::default();
    for (path, text) in sources {
        overlay.insert(path, text)?;
    }
    let overlay = Arc::new(overlay);
    install_os_override(OsOverride {
        current_directory: go_string_from_os(std::env::current_dir().map_err(|e| e.to_string())?),
        fs: Arc::new(move || {
            Rc::new(Files {
                disk: Common {
                    root_for: os_dir_fs,
                    is_reparse_point: Some(|p| {
                        is_symlink_or_reparse_point(&filepath_from_slash(p))
                    }),
                },
                overlay: Arc::clone(&overlay),
            })
        }),
    });
    Ok(())
}

impl Files {
    fn overlay(&self, path: &str) -> Option<&Source> {
        self.overlay.sources.get(&key(path))
    }
}

fn merge_names(names: &mut Vec<String>, extra: &[String]) {
    if extra.is_empty() {
        return;
    }
    let mut seen: HashSet<_> = names.iter().map(|name| key(name)).collect();
    names.extend(extra.iter().filter(|name| seen.insert(key(name))).cloned());
    names.sort();
}

impl Fs for Files {
    fn use_case_sensitive_file_names(&self) -> bool {
        CASE_SENSITIVE
    }

    fn file_exists(&self, path: &str) -> bool {
        self.overlay(path).is_some() || self.disk.file_exists(path)
    }

    fn read_file(&self, path: &str) -> (String, bool) {
        if let Some(overlay) = self.overlay(path) {
            return (overlay.text.clone(), true);
        }
        // Common::read_file strips a leading BOM. The facts protocol uses
        // exact UTF-8 byte offsets into the editor's original source.
        if matches!(
            path.rsplit('.').next(),
            Some("ts" | "mts" | "cts" | "js" | "mjs" | "cjs" | "tsx" | "jsx")
        ) {
            return match std::fs::read_to_string(os_path(path)) {
                Ok(text) => (go_string_from_utf8(text), true),
                Err(_) => (String::new(), false),
            };
        }
        self.disk.read_file(path)
    }

    fn stat(&self, path: &str) -> Option<FileInfo> {
        if let Some(overlay) = self.overlay(path) {
            return Some(FileInfo {
                name: get_base_file_name(&overlay.path),
                size: go_len(&overlay.text) as i64,
                ..FileInfo::default()
            });
        }
        self.disk.stat(path).or_else(|| {
            self.overlay
                .dirs
                .contains_key(&key(path))
                .then(|| FileInfo {
                    name: get_base_file_name(path),
                    mode: FileMode::DIR,
                    ..FileInfo::default()
                })
        })
    }

    fn directory_exists(&self, path: &str) -> bool {
        self.overlay.dirs.contains_key(&key(path)) || self.disk.directory_exists(path)
    }

    fn get_accessible_entries(&self, path: &str) -> Entries {
        let mut entries = self.disk.get_accessible_entries(path);
        if let Some(extra) = self.overlay.dirs.get(&key(path)) {
            merge_names(&mut entries.files, &extra.files);
            merge_names(&mut entries.directories, &extra.directories);
        }
        entries
    }

    fn realpath(&self, path: &str) -> String {
        self.overlay(path)
            .map_or_else(|| os_fs_realpath(path), |o| o.path.clone())
    }

    fn write_file(&self, path: &str, _: &str) -> Result<(), FsError> {
        Err(read_only(path))
    }

    fn append_file(&self, path: &str, _: &str) -> Result<(), FsError> {
        Err(read_only(path))
    }

    fn remove(&self, path: &str) -> Result<(), FsError> {
        Err(read_only(path))
    }

    fn chtimes(
        &self,
        path: &str,
        _: Option<SystemTime>,
        _: Option<SystemTime>,
    ) -> Result<(), FsError> {
        Err(read_only(path))
    }
}

fn read_only(path: &str) -> FsError {
    FsError::path("write", path, io::ErrorKind::PermissionDenied.into())
}
