//! An invalid .sts file must not be rewritten, stamped, or reported as fresh.
use std::{fs, process::Command};

#[test]
fn no_output_on_malformed_contracts() {
    let dir = std::env::current_exe()
        .unwrap()
        .with_file_name(format!("native-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let src = "@context\r\nDocs.\r\n@end\r\nfunction f(): number { return 1; }\r\n@verify\r\n";
    fs::write(dir.join("bad.sts"), src).unwrap();
    fs::write(dir.join("out.ts"), "keep me").unwrap();
    for args in [
        &["build", "bad.sts", "-o", "out.ts"][..],
        &["context", "bad.sts"],
        &["context", "--stamp", "bad.sts"],
        &["context", "--prompt", "bad.sts"],
        &["context", "--fill", "--command", "unused", "bad.sts"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_shakeits"))
            .current_dir(&dir)
            .args(args)
            .output()
            .unwrap();
        assert!(!out.status.success(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("not followed by"),
            "{args:?}: {out:?}"
        );
        assert_eq!(fs::read_to_string(dir.join("bad.sts")).unwrap(), src);
        assert_eq!(fs::read_to_string(dir.join("out.ts")).unwrap(), "keep me");
    }
    fs::remove_file(dir.join("out.ts")).unwrap();
    fs::remove_file(dir.join("bad.sts")).unwrap();
    fs::remove_dir(dir).unwrap();
}
