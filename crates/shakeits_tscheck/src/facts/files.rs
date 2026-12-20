//! All tsc-rs parser workers open their own filesystem. Install the same
//! read-only overlay on each one before constructing the compiler system.

use std::io;
use std::rc::Rc;
use std::sync::Arc;
use std::time::SystemTime;

use ts_goport::frontend::nativepath::is_symlink_or_reparse_point;
use ts_goport::frontend::tspath::{
    get_base_file_name, get_canonical_file_name, get_directory_path, normalize_path,
};
use ts_goport::frontend::vfs::{
    Common, Entries, FileInfo, Fs, FsError, OsOverride, filepath_from_slash, go_string_from_os,
    install_os_override, os_dir_fs, os_fs_realpath, os_path,
};
use ts_goport::scanner_util::{go_len, go_string_from_utf8};

const CASE_SENSITIVE: bool = !cfg!(any(windows, target_os = "macos"));

struct Overlay {
    path: String,
    text: String,
}

struct Files {
    disk: Common,
    overlay: Option<Arc<Overlay>>,
}

pub fn install(stdin_path: Option<&str>) -> io::Result<()> {
    let overlay = if let Some(path) = stdin_path {
        Some(Arc::new(Overlay {
            path: normalize_path(path),
            text: go_string_from_utf8(io::read_to_string(io::stdin().lock())?),
        }))
    } else {
        None
    };
    install_os_override(OsOverride {
        current_directory: go_string_from_os(std::env::current_dir()?),
        fs: Arc::new(move || {
            Rc::new(Files {
                disk: Common {
                    root_for: os_dir_fs,
                    is_reparse_point: Some(|p| {
                        is_symlink_or_reparse_point(&filepath_from_slash(p))
                    }),
                },
                overlay: overlay.clone(),
            })
        }),
    });
    Ok(())
}

pub(super) fn same_path(a: &str, b: &str) -> bool {
    a == b
        || get_canonical_file_name(&normalize_path(a), CASE_SENSITIVE)
            == get_canonical_file_name(b, CASE_SENSITIVE)
}

impl Files {
    fn overlay(&self, path: &str) -> Option<&Overlay> {
        self.overlay.as_deref().filter(|o| same_path(path, &o.path))
    }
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
        self.disk.stat(path)
    }

    fn directory_exists(&self, path: &str) -> bool {
        self.disk.directory_exists(path)
    }

    fn get_accessible_entries(&self, path: &str) -> Entries {
        let mut entries = self.disk.get_accessible_entries(path);
        if let Some(overlay) = &self.overlay
            && same_path(path, &get_directory_path(&overlay.path))
        {
            let name = get_base_file_name(&overlay.path);
            if !entries.files.iter().any(|file| same_path(file, &name)) {
                entries.files.push(name);
                entries.files.sort();
            }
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
