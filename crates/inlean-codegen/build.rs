//! Locates the Lean toolchain of the pinned release and records its path for the crate.
//!
//! The path is passed to the crate with `cargo:rustc-env`, so the code that runs Lean and
//! this script cannot disagree about where the toolchain is. A missing toolchain is not an
//! error here: Lean is only needed when a snippet is not in the cache, and the error is
//! reported then, at the snippet.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The only Lean release this crate works with. The driver uses compiler internals.
const LEAN_VERSION: &str = "4.36.0";

fn is_pinned_toolchain(dir: &Path) -> bool {
    let lean = dir.join("bin").join(if cfg!(windows) { "lean.exe" } else { "lean" });
    let Ok(output) = Command::new(lean).arg("--version").output() else {
        return false;
    };
    String::from_utf8_lossy(&output.stdout).contains(&format!("version {LEAN_VERSION},"))
}

fn home() -> Option<PathBuf> {
    env::var_os("HOME").or_else(|| env::var_os("USERPROFILE")).map(PathBuf::from)
}

fn candidates() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(home) = env::var_os("ELAN_HOME").map(PathBuf::from).or_else(|| home().map(|h| h.join(".elan"))) {
        dirs.push(home.join("toolchains").join(format!("leanprover--lean4---v{LEAN_VERSION}")));
    }
    dirs
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=INLEAN_LEAN_TOOLCHAIN");
    println!("cargo:rustc-env=INLEAN_LEAN_VERSION={LEAN_VERSION}");

    let found = match env::var_os("INLEAN_LEAN_TOOLCHAIN").map(PathBuf::from) {
        Some(dir) => {
            if !is_pinned_toolchain(&dir) {
                println!(
                    "cargo:warning=INLEAN_LEAN_TOOLCHAIN={} is not a Lean {LEAN_VERSION} toolchain (expected bin/lean of that release)",
                    dir.display()
                );
            }
            // The user named this directory: use it, and let a mismatch surface as an error.
            Some(dir)
        }
        None => candidates().into_iter().find(|dir| is_pinned_toolchain(dir)),
    };
    match found {
        Some(dir) => {
            println!("cargo:rerun-if-changed={}", dir.join("bin").display());
            println!("cargo:rustc-env=INLEAN_TOOLCHAIN_RESOLVED={}", dir.display());
        }
        None => println!("cargo:rustc-env=INLEAN_TOOLCHAIN_RESOLVED="),
    }
}
