//! Compiling generated code against the runtime and running it, shared by the tests.

#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

fn rustc() -> String {
    std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_owned())
}

/// The runtime crate, compiled once per test process as an rlib with debug assertions (so
/// that `live_objects` counts), for generated code to link against.
fn runtime_rlib() -> &'static Path {
    static RLIB: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    RLIB.get_or_init(|| {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../inlean-runtime/src/lib.rs");
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("emit-runtime-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let rlib = dir.join("libinlean_runtime.rlib");
        let output = Command::new(rustc())
            .args(["--edition", "2021", "--crate-type", "rlib", "--crate-name", "inlean_runtime", "-C", "debug-assertions", "-o"])
            .arg(&rlib)
            .arg(&source)
            .output()
            .expect("cannot run rustc");
        assert!(output.status.success(), "the runtime does not compile:\n{}", String::from_utf8_lossy(&output.stderr));
        rlib
    })
}

/// Compiles `code` (the output of `emit`) with `main_body` as the body of `main`, and runs
/// it. Panics with the compiler's output or the program's output on failure.
pub fn run(code: &str, main_body: &str) {
    run_with(code, main_body, &["-A", "unused_imports"]);
}

/// Like `run`, with every warning an error, `unused_imports` included.
pub fn run_strict(code: &str, main_body: &str) {
    run_with(code, main_body, &[]);
}

/// Compiles `code` with `main_body` as the body of `main`, checks that the compiler rejects it,
/// and returns the compiler's output.
pub fn compile_errors(code: &str, main_body: &str) -> String {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let rlib = runtime_rlib();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("emit-fail-{}-{}", std::process::id(), COUNTER.fetch_add(1, Ordering::SeqCst)));
    std::fs::create_dir_all(&dir).unwrap();
    let source = format!("{code}\nfn main() {{\n{main_body}\n}}\n");
    let main = dir.join("main.rs");
    std::fs::write(&main, &source).unwrap();
    let output = Command::new(rustc())
        .args(["--edition", "2021", "--crate-type", "bin", "-A", "warnings", "-o"])
        .arg(dir.join("main"))
        .arg("--extern")
        .arg(format!("inlean_runtime={}", rlib.display()))
        .arg(&main)
        .output()
        .expect("cannot run rustc");
    assert!(!output.status.success(), "generated code compiles:\n--- source ---\n{source}");
    let _ = std::fs::remove_dir_all(&dir);
    String::from_utf8_lossy(&output.stderr).into_owned()
}

pub fn run_with(code: &str, main_body: &str, extra: &[&str]) {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let rlib = runtime_rlib();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("emit-{}-{}", std::process::id(), COUNTER.fetch_add(1, Ordering::SeqCst)));
    std::fs::create_dir_all(&dir).unwrap();
    let source = format!("{code}\nfn main() {{\n{main_body}\n}}\n");
    let main = dir.join("main.rs");
    std::fs::write(&main, &source).unwrap();
    let exe = dir.join("main");
    let output = Command::new(rustc())
        .args(["--edition", "2021", "--crate-type", "bin", "-D", "warnings", "-A", "dead_code", "-C", "debug-assertions", "-o"])
        .arg(&exe)
        .args(extra)
        .arg("--extern")
        .arg(format!("inlean_runtime={}", rlib.display()))
        .arg(&main)
        .output()
        .expect("cannot run rustc");
    assert!(
        output.status.success(),
        "generated code does not compile:\n{}\n--- source ---\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(&exe).output().unwrap();
    assert!(
        output.status.success(),
        "generated code misbehaves:\n{}\n--- source ---\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

