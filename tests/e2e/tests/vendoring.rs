//! Committed results (`.inlean/`, `INLEAN_VENDOR`) and the `trust-compiler` option, by
//! running `cargo` on scratch crates in a temporary directory.
//!
//! SLOW: every test runs nested `cargo build`s (and Lean for blocks that are not cached).
//! The scratch crates share one target directory, and each test has a private
//! `INLEAN_CACHE_DIR`, so the machine's cache cannot mask anything. Downloads are forbidden
//! (`INLEAN_OFFLINE`); when Lean is needed, `INLEAN_LEAN_TOOLCHAIN` names the toolchain the
//! workspace already has.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn inlean_crate() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../crates/inlean").canonicalize().unwrap()
}

fn toolchain() -> PathBuf {
    match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain().expect("no Lean toolchain").to_path_buf(),
    }
}

/// A fresh directory for one test.
fn scratch(name: &str) -> PathBuf {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("vendoring-{}-{}-{name}", std::process::id(), COUNTER.fetch_add(1, Ordering::SeqCst)));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The token form, the raw string form and a file, each with an export.
const MAIN: &str = r##"
inlean::lean! {
    @[export tok_double]
    def tokDouble (x : UInt32) : UInt32 := x * 2
}

inlean::lean!(r#"
@[export raw_square]
def rawSquare (x : UInt64) : UInt64 := x * x
theorem rawSquare_three : rawSquare 3 = 9 := by decide
"#);

inlean::lean_file!("src/block.lean");

fn main() {
    assert_eq!(tok_double(21), 42);
    assert_eq!(raw_square(12), 144);
    assert_eq!(file_neg(5), -5);
    println!("ran");
}
"##;

const FILE_BLOCK: &str = "@[export file_neg]\ndef fileNeg (x : Int32) : Int32 := -x\n";

/// A crate named `name` in `dir` with `main` as its program.
fn write_crate(dir: &Path, name: &str, main: &str, metadata: &str) {
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n{metadata}\n\n\
             [dependencies]\ninlean = {{ path = {:?} }}\n\n[workspace]\n",
            inlean_crate().display().to_string()
        ),
    )
    .unwrap();
    std::fs::write(dir.join("src/main.rs"), main).unwrap();
    std::fs::write(dir.join("src/block.lean"), FILE_BLOCK).unwrap();
}

struct Env<'a> {
    cache: &'a Path,
    vendor: Option<&'a str>,
    /// Point `INLEAN_LEAN_TOOLCHAIN` at a directory that does not exist.
    no_lean: bool,
    /// A target directory of its own; otherwise the shared one.
    target: Option<&'a Path>,
}

/// Runs `cargo <args>` in `dir` with a clean environment: nothing of the outer cargo's
/// per-package variables, and only the inlean variables given.
fn cargo(dir: &Path, args: &[&str], env: &Env) -> Output {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
    let mut command = Command::new(cargo);
    command.current_dir(dir).args(args).arg("--offline");
    for (key, _) in std::env::vars() {
        if (key.starts_with("CARGO_") && key != "CARGO_HOME") || key.starts_with("INLEAN_") || key == "RUSTC" {
            command.env_remove(&key);
        }
    }
    // Tests that run at the same time share the target directory, and each rebuilds inlean
    // with its own `INLEAN_CACHE_DIR`; a test that needs to see what cargo alone decides to
    // rebuild uses a target directory of its own.
    let target = env.target.map(Path::to_path_buf).unwrap_or_else(|| Path::new(env!("CARGO_TARGET_TMPDIR")).join("vendoring-target"));
    command.env("CARGO_TARGET_DIR", target).env("INLEAN_CACHE_DIR", env.cache).env("INLEAN_OFFLINE", "1");
    if env.no_lean {
        command.env("INLEAN_LEAN_TOOLCHAIN", env.cache.join("no-such-toolchain"));
    } else {
        command.env("INLEAN_LEAN_TOOLCHAIN", toolchain());
    }
    if let Some(vendor) = env.vendor {
        command.env("INLEAN_VENDOR", vendor);
    }
    command.output().expect("cannot run cargo")
}

fn ok(output: &Output, what: &str) -> String {
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{what} failed:\n{stderr}");
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn failed(output: &Output, what: &str) -> String {
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(!output.status.success(), "{what} should have failed:\n{stderr}");
    stderr
}

/// The committed files, with their contents.
fn committed(dir: &Path) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> = std::fs::read_dir(dir.join(".inlean"))
        .map(|entries| {
            entries
                .map(|e| e.unwrap().path())
                .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
                .collect()
        })
        .unwrap_or_default();
    files.sort();
    files
}

/// SLOW. Vendor, check, edit, check again; a crate that never vendored fails the check.
#[test]
fn vendor_then_check() {
    let root = scratch("check");
    let (krate, cache) = (root.join("a"), root.join("cache"));
    write_crate(&krate, "vend_a", MAIN, "");
    let env = |vendor| Env { cache: &cache, vendor, no_lean: false, target: None };

    // Never vendored: the check fails and says where the results belong.
    let stderr = failed(&cargo(&krate, &["build"], &env(Some("check"))), "check without vendoring");
    assert!(stderr.contains(".inlean") && stderr.contains("is missing"), "{stderr}");

    ok(&cargo(&krate, &["build"], &env(Some("1"))), "vendoring");
    let files = committed(&krate);
    assert_eq!(files.len(), 3, "one file per block, all three forms: {:?}", files.iter().map(|f| &f.0).collect::<Vec<_>>());
    for (name, text) in &files {
        assert!(name.ends_with(".jsonl"), "{name}");
        for machine_specific in [root.to_string_lossy().as_ref(), cache.to_string_lossy().as_ref(), "/Users/", "/home/", "/tmp/", "/private/"] {
            assert!(!text.contains(machine_specific), "{name} contains `{machine_specific}`:\n{text}");
        }
        assert!(!text.contains(&format!("-{}.lean", std::process::id())), "{name} contains a process id");
        assert!(!text.contains(".tmp-"), "{name} names a scratch file");
    }

    ok(&cargo(&krate, &["build"], &env(Some("check"))), "check after vendoring");

    // Editing a block: its committed result no longer matches.
    let main = std::fs::read_to_string(krate.join("src/main.rs")).unwrap();
    std::fs::write(krate.join("src/main.rs"), main.replace("x * 2", "x * 2 + 0")).unwrap();
    let stderr = failed(&cargo(&krate, &["build"], &env(Some("check"))), "check after an edit");
    assert!(stderr.contains(".inlean"), "{stderr}");
    let _ = std::fs::remove_dir_all(&root);
}

/// SLOW. With the results committed, the crate builds and runs with no Lean at all, and a
/// crate that depends on it builds without writing into it, even with `INLEAN_VENDOR=1`.
#[test]
fn committed_results_need_no_lean() {
    let root = scratch("nolean");
    let (krate, user) = (root.join("a"), root.join("b"));
    write_crate(&krate, "vend_lib", &MAIN.replace("fn main() {", "pub fn check() {").replace("println!(\"ran\");", ""), "");
    std::fs::rename(krate.join("src/main.rs"), krate.join("src/lib.rs")).unwrap();
    ok(&cargo(&krate, &["build"], &Env { cache: &root.join("cache1"), vendor: Some("1"), no_lean: false, target: None }), "vendoring");
    let before = committed(&krate);
    assert_eq!(before.len(), 3);

    // No Lean, an empty cache: the committed results are enough.
    let empty = root.join("cache2");
    ok(&cargo(&krate, &["build"], &Env { cache: &empty, vendor: None, no_lean: true, target: None }), "build without Lean");

    // A crate depending on it by path.
    std::fs::create_dir_all(user.join("src")).unwrap();
    std::fs::write(
        user.join("Cargo.toml"),
        "[package]\nname = \"vend_user\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n\n\
         [dependencies]\nvend_lib = { path = \"../a\" }\n\n[workspace]\n",
    )
    .unwrap();
    std::fs::write(user.join("src/main.rs"), "fn main() { vend_lib::check(); println!(\"user ran\"); }\n").unwrap();
    let out = ok(&cargo(&user, &["run"], &Env { cache: &root.join("cache3"), vendor: Some("1"), no_lean: true, target: None }), "dependent crate");
    assert!(out.contains("user ran"), "{out}");
    assert_eq!(committed(&krate), before, "the dependency's `.inlean` changed");
    assert!(!user.join(".inlean").exists());
    let _ = std::fs::remove_dir_all(&root);
}

/// SLOW. Changing `INLEAN_VENDOR` alone re-expands the blocks: a check after a plain build
/// fails without the source being touched.
#[test]
fn changing_the_variable_reexpands() {
    let root = scratch("reexpand");
    let (krate, cache) = (root.join("a"), root.join("cache"));
    write_crate(&krate, "vend_env", MAIN, "");
    let out = ok(&cargo(&krate, &["run"], &Env { cache: &cache, vendor: None, no_lean: false, target: None }), "plain build");
    assert!(out.contains("ran"));
    assert!(committed(&krate).is_empty(), "a plain build must not write `.inlean`");
    failed(&cargo(&krate, &["build"], &Env { cache: &cache, vendor: Some("check"), no_lean: false, target: None }), "check after a plain build");
    ok(&cargo(&krate, &["build"], &Env { cache: &cache, vendor: Some("1"), no_lean: false, target: None }), "vendoring");
    assert_eq!(committed(&krate).len(), 3);
    let _ = std::fs::remove_dir_all(&root);
}

const TRUSTING: &str = r##"
inlean::lean! {
    import Std.Tactic.BVDecide

    @[export sat_double]
    def satDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295

    theorem satDouble_ge (x : UInt32) : x <= satDouble x := by
      unfold satDouble; split <;> bv_decide

    theorem satDouble_ten : satDouble 10 = 20 := by native_decide
}

fn main() {
    assert_eq!(sat_double(21), 42);
    println!("trusted");
}
"##;

/// SLOW. `trust-compiler = true` accepts `bv_decide` and `native_decide`; `sorry` and a user
/// axiom are still rejected; without the option the same crate is rejected.
#[test]
fn trust_compiler_option() {
    let root = scratch("trust");
    let cache = root.join("cache");
    let target = root.join("target");
    let env = Env { cache: &cache, vendor: None, no_lean: false, target: Some(&target) };
    let option = "\n[package.metadata.inlean]\ntrust-compiler = true\n";

    let trusting = root.join("trusting");
    write_crate(&trusting, "vend_trust", TRUSTING, option);
    let out = ok(&cargo(&trusting, &["run"], &env), "a crate that trusts the compiler");
    assert!(out.contains("trusted"));

    let plain = root.join("plain");
    write_crate(&plain, "vend_plain", TRUSTING, "");
    let stderr = failed(&cargo(&plain, &["build"], &env), "the same code without the option");
    assert!(stderr.contains("trust-compiler = true"), "the message says how to opt in:\n{stderr}");

    for (name, body) in [
        ("sorry", "theorem t : satDouble 1 = 3 := by sorry"),
        ("axiom", "axiom everything (x : UInt32) : x = 0\n    theorem t : satDouble 1 = 0 := everything _"),
    ] {
        let krate = root.join(name);
        write_crate(&krate, &format!("vend_{name}"), &TRUSTING.replace("theorem satDouble_ten : satDouble 10 = 20 := by native_decide", body), option);
        let stderr = failed(&cargo(&krate, &["build"], &env), name);
        assert!(stderr.contains(name), "{stderr}");
    }

    // Turning the option off after a successful build: the next build must judge the proofs
    // again. Cargo does not track `[package.metadata]`, so this only works if the expansion
    // does.
    let manifest = std::fs::read_to_string(trusting.join("Cargo.toml")).unwrap();
    std::fs::write(trusting.join("Cargo.toml"), manifest.replace("trust-compiler = true", "trust-compiler = false")).unwrap();
    let output = cargo(&trusting, &["build"], &env);
    assert!(
        !output.status.success(),
        "the crate still builds after `trust-compiler` was turned off: the old expansion is reused"
    );
    let _ = std::fs::remove_dir_all(&root);
}
