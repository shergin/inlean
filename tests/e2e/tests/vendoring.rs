//! Committed results (`.inlean/`, `INLEAN_VENDOR`), those of an earlier version among them, the
//! `trust-compiler` option and two rejections that need a table of `Cargo.toml`, which the
//! programs of `tests/ui` cannot have, by running `cargo` on scratch crates in a temporary
//! directory.
//!
//! SLOW: every test runs nested `cargo build`s (and Lean for blocks that are not cached).
//! The scratch crates share one target directory, and each test has a private
//! `INLEAN_CACHE_DIR`, so the machine's cache cannot mask anything. Downloads are forbidden
//! (`INLEAN_OFFLINE`); when Lean is needed, `INLEAN_LEAN_TOOLCHAIN` names the toolchain the
//! workspace already has. The tests of downloading allow it, but on a machine without Lean
//! whose `curl` is a stub that fails, so nothing is ever downloaded.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn inlean_crate() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../crates/inlean").canonicalize().unwrap()
}

fn toolchain() -> PathBuf {
    match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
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
    command(dir, args, env).output().expect("cannot run cargo")
}

/// The command [`cargo`] runs.
fn command(dir: &Path, args: &[&str], env: &Env) -> Command {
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
    command
}

/// A machine without Lean, as far as inlean can tell: an empty elan home, an empty cache,
/// and first on `PATH` a `curl` that records its arguments and fails as curl does on an HTTP
/// error. The real `curl` never runs, so nothing is downloaded.
#[cfg(unix)]
struct NoLean {
    bin: PathBuf,
    elan: PathBuf,
    cache: PathBuf,
    log: PathBuf,
}

#[cfg(unix)]
impl NoLean {
    fn new(root: &Path) -> NoLean {
        use std::os::unix::fs::PermissionsExt;
        let machine = NoLean { bin: root.join("bin"), elan: root.join("elan"), cache: root.join("bare-cache"), log: root.join("curl.log") };
        for dir in [&machine.bin, &machine.elan, &machine.cache] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let log = machine.log.display().to_string().replace('\'', r"'\''");
        let curl = machine.bin.join("curl");
        std::fs::write(&curl, format!("#!/bin/sh\necho \"$*\" >> '{log}'\necho 'curl: (22) a stub that downloads nothing' >&2\nexit 22\n"))
            .unwrap();
        std::fs::set_permissions(&curl, std::fs::Permissions::from_mode(0o755)).unwrap();
        machine
    }

    /// Runs `cargo <args>` like [`cargo`], but with no toolchain named, nothing that forbids
    /// downloading but `forbid` (a variable and its value), and the stub `curl`.
    fn cargo(&self, dir: &Path, args: &[&str], target: Option<&Path>, forbid: Option<(&str, &str)>) -> Output {
        let mut command = command(dir, args, &Env { cache: &self.cache, vendor: None, no_lean: true, target });
        for name in ["INLEAN_LEAN_TOOLCHAIN", "INLEAN_OFFLINE", "CARGO_NET_OFFLINE", "DOCS_RS"] {
            command.env_remove(name);
        }
        let path = std::env::var_os("PATH").unwrap_or_default();
        let path = std::env::join_paths(std::iter::once(self.bin.clone()).chain(std::env::split_paths(&path))).unwrap();
        command.env("ELAN_HOME", &self.elan).env("PATH", path);
        if let Some((name, value)) = forbid {
            command.env(name, value);
        }
        command.output().expect("cannot run cargo")
    }

    /// The argument lists `curl` was run with, one per run.
    fn curl_runs(&self) -> Vec<String> {
        std::fs::read_to_string(&self.log).unwrap_or_default().lines().map(str::to_owned).collect()
    }
}

/// The URL of the archive of the pinned Lean release for this machine, without the extension:
/// `.tar.zst`, or `.zip` where `zstd` is not installed.
#[cfg(unix)]
fn release_url() -> String {
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => "darwin_aarch64",
        ("macos", "x86_64") => "darwin",
        ("linux", "x86_64") => "linux",
        ("linux", "aarch64") => "linux_aarch64",
        other => panic!("Lean publishes no release for {other:?}"),
    };
    let version = inlean_codegen::lean::LEAN_VERSION;
    format!("https://github.com/leanprover/lean4/releases/download/v{version}/lean-{version}-{platform}")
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

/// Two blocks that have no committed result, and no exports.
const UNCOMMITTED: &str = "
inlean::lean! {
    def uncommittedOne : Nat := 1
}

inlean::lean! {
    def uncommittedTwo : Nat := 2
}
";

/// SLOW. Building inlean used to download Lean (about 640 MB) whenever none was installed,
/// even for a crate whose blocks all have committed results and never run Lean. Here such a
/// crate, inlean included, is built from scratch in a target directory of its own on a machine
/// without Lean: nothing tries to download. Then two blocks without results are added: they
/// need Lean, and inlean downloads it, once for the crate, from the pinned release; the
/// download fails, and each of those blocks, and only those, says so.
#[cfg(unix)]
#[test]
fn lean_is_downloaded_only_for_blocks_without_results() {
    let root = scratch("download");
    let krate = root.join("a");
    write_crate(&krate, "vend_download", MAIN, "");
    ok(&cargo(&krate, &["build"], &Env { cache: &root.join("cache"), vendor: Some("1"), no_lean: false, target: None }), "vendoring");
    assert_eq!(committed(&krate).len(), 3);

    let machine = NoLean::new(&root);
    let target = root.join("target");
    let out = ok(&machine.cargo(&krate, &["run"], Some(&target), None), "a build with every result committed, without Lean");
    assert!(out.contains("ran"), "{out}");
    assert_eq!(machine.curl_runs(), Vec::<String>::new(), "the build tried to download Lean");
    assert!(!machine.cache.join("toolchains").exists(), "the build started to download Lean");

    let main = std::fs::read_to_string(krate.join("src/main.rs")).unwrap();
    std::fs::write(krate.join("src/main.rs"), format!("{UNCOMMITTED}{main}")).unwrap();
    let stderr = failed(&machine.cargo(&krate, &["build"], Some(&target), None), "a build with blocks without results, without Lean");
    let runs = machine.curl_runs();
    assert_eq!(runs.len(), 1, "one download for the whole crate: {runs:#?}");
    let url = release_url();
    assert!(
        runs[0].split(' ').any(|arg| arg == format!("{url}.tar.zst") || arg == format!("{url}.zip")),
        "curl was not asked for {url}: {}",
        runs[0]
    );
    assert_eq!(stderr.matches("downloading it failed").count(), 2, "one error per block without a result:\n{stderr}");
    let _ = std::fs::remove_dir_all(&root);
}

/// SLOW. On a machine without Lean, each variable that forbids downloads turns a block that
/// needs Lean into an error that names the variable, without running `curl`.
#[cfg(unix)]
#[test]
fn variables_forbid_downloading_lean() {
    let root = scratch("offline");
    let krate = root.join("a");
    write_crate(&krate, "vend_offline", &format!("{UNCOMMITTED}\nfn main() {{}}\n"), "");
    let machine = NoLean::new(&root);
    for (name, value) in [("INLEAN_OFFLINE", "1"), ("CARGO_NET_OFFLINE", "true"), ("DOCS_RS", "1")] {
        let stderr = failed(&machine.cargo(&krate, &["build"], None, Some((name, value))), name);
        assert!(stderr.contains(&format!("{name} forbids downloading")), "{stderr}");
        assert_eq!(machine.curl_runs(), Vec::<String>::new(), "{name} is set, yet curl ran");
    }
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

/// A structure whose proof is about values of an opaque type. The type is a counter: `differ` is
/// proved to be `false`, and would be `true` once one of the two counted.
const COUNTERS: &str = r##"
use std::sync::atomic::{AtomicU32, Ordering};

#[derive(Debug)]
pub struct Tok(pub AtomicU32);

impl Clone for Tok {
    fn clone(&self) -> Tok {
        Tok(AtomicU32::new(weight(self)))
    }
}

impl PartialEq for Tok {
    fn eq(&self, other: &Tok) -> bool {
        weight(self) == weight(other)
    }
}

pub fn weight(tok: &Tok) -> u32 {
    tok.0.load(Ordering::SeqCst)
}

inlean::lean! {
    opaque Tok : Type

    @[extern "weight"]
    opaque weight (t : @& Tok) : UInt32

    structure Same where
      a : Tok
      b : Tok
      h : a = b

    @[export dup]
    def dup (t : Tok) : Same := { a := t, b := t, h := rfl }

    @[export differ]
    def differ (s : Same) : Bool := weight s.a != weight s.b

    theorem differ_false (s : Same) : differ s = false := by simp [differ, s.h]
}

fn main() {}
"##;

/// SLOW. A structure with a proof cannot hold a value of a type that `Cargo.toml` names.
#[test]
fn a_named_type_under_a_proof() {
    let root = scratch("named");
    let target = root.join("target");
    let env = Env { cache: &root.join("cache"), vendor: None, no_lean: false, target: Some(&target) };
    let tables = "\n[package.metadata.inlean.opaque]\n\"Tok\" = \"crate::Tok\"\n\n\
                  [package.metadata.inlean.trusted]\n\"weight\" = \"crate::weight\"\n";
    let krate = root.join("counters");
    write_crate(&krate, "vend_counters", COUNTERS, tables);
    let stderr = failed(&cargo(&krate, &["build"], &env), "a counter under a proof");
    let message = "error: `dup` cannot be exported: the type `Same` has a field `a : Tok`, but it carries a proof \
                   (`h : a = b`) about one Lean value, so it cannot hold a `Tok`, whose Rust type the crate names in \
                   Cargo.toml: nothing says that such a value stays as it was while Rust holds it";
    assert!(stderr.contains(message), "{stderr}");
    let line = COUNTERS.lines().position(|line| line.contains("def dup")).unwrap() + 1;
    assert!(stderr.contains(&format!("src/main.rs:{line}:9")), "{stderr}");
    let _ = std::fs::remove_dir_all(&root);
}

/// A trusted function that returns its argument, as its model does. `kept` is proved to be `true`,
/// and would be `false` for a map whose entries share a bucket of Lean's table.
const KEEPING: &str = r##"
use std::collections::HashMap;

pub fn keep(m: HashMap<inlean::Nat, String>) -> HashMap<inlean::Nat, String> {
    m
}

inlean::lean! {
    import Std.Data.HashMap

    @[extern "keep"]
    def keep (m : Std.HashMap Nat String) : Std.HashMap Nat String := m

    @[export kept]
    def kept (m : Std.HashMap Nat String) : Bool := (keep m).toList == m.toList

    theorem kept_true (m : Std.HashMap Nat String) : kept m = true := by simp [kept, keep]
}

fn main() {}
"##;

/// SLOW. A trusted function cannot return a map of Lean's library.
#[test]
fn a_map_returned_by_a_trusted_function() {
    let root = scratch("keeping");
    let target = root.join("target");
    let env = Env { cache: &root.join("cache"), vendor: None, no_lean: false, target: Some(&target) };
    let table = "\n[package.metadata.inlean.trusted]\n\"keep\" = \"crate::keep\"\n";
    let krate = root.join("keeping");
    write_crate(&krate, "vend_keeping", KEEPING, table);
    let stderr = failed(&cargo(&krate, &["build"], &env), "a map returned by a trusted function");
    let message = "error: `kept` reaches `keep`, which returns `Std.HashMap Nat String`, but a Rust function cannot return \
                   into Lean a value that is or holds a `Std.HashMap`, which is rebuilt from its entries each time it \
                   crosses and may come back as another Lean value; return the entries as an array, in an order its \
                   model states, such as sorted by key, and build it from them in Lean";
    assert!(stderr.contains(message), "{stderr}");
    let line = KEEPING.lines().position(|line| line.contains("def kept")).unwrap() + 1;
    assert!(stderr.contains(&format!("src/main.rs:{line}:9")), "{stderr}");
    let _ = std::fs::remove_dir_all(&root);
}

/// A crate with a type of its own for `Nat`, whose block uses the operations of a collection that
/// have a `Nat` of their own.
const SIZING: &str = r##"
#[derive(Clone, Debug, PartialEq)]
pub struct Big(pub inlean::Nat);

pub struct BigPrimitive;

impl inlean::Primitive for BigPrimitive {
    type Lean = inlean::Nat;
    type Rust = Big;
    fn to_lean(value: &Big) -> inlean::Nat {
        value.0.clone()
    }
    fn from_lean(value: inlean::Nat) -> Big {
        Big(value)
    }
}

inlean::lean! {
    import Inlean
    open Inlean

    instantiate Vec Nat

    @[export size_of]
    def sizeOfVec (v : Vec Nat) : Nat := v.size
}

fn main() {
    let v = vec![Big(inlean::Nat::from(u128::MAX)), Big(inlean::Nat::from(1u8))];
    assert_eq!(size_of(&v), Big(inlean::Nat::from(2u8)));
    println!("sized");
}
"##;

/// `text` without the values of the key `stated`: a result as versions up to 0.2.3 wrote it.
fn without_stated(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("\"stated\":{") {
        out += &rest[..at];
        let value = &rest[at + "\"stated\":".len()..];
        let mut depth = 0;
        let end = value.find(|c| {
            depth += (c == '{') as i32 - (c == '}') as i32;
            depth == 0
        });
        rest = value[end.unwrap() + 1..].strip_prefix(',').expect("another key after `stated`");
    }
    out + rest
}

/// SLOW. A crate that committed the result of a block with a collection before the signatures of the
/// operations were part of it: the result is still used, without Lean, and means what it meant. For a
/// crate with a type of its own for `Nat` that is an error of rustc's, which writing the results
/// again takes away. The check says that they differ.
#[test]
fn results_committed_before_the_stated_signatures() {
    let root = scratch("stated");
    let (cache, target) = (root.join("cache"), root.join("target"));
    let env = |vendor, no_lean| Env { cache: &cache, vendor, no_lean, target: Some(&target) };
    let table = "\n[package.metadata.inlean.types]\n\"Nat\" = \"crate::BigPrimitive\"\n";
    let plain = SIZING.replace("assert_eq!(size_of(&v), Big(", "let v: Vec<_> = v.into_iter().map(|n| n.0).collect();\n    assert_eq!(size_of(&v), (");
    for (name, main, metadata, builds) in [("named", SIZING, table, false), ("plain", plain.as_str(), "", true)] {
        let krate = root.join(name);
        write_crate(&krate, &format!("vend_stated_{name}"), main, metadata);
        ok(&cargo(&krate, &["build"], &env(Some("1"), false)), "vendoring");
        let files = committed(&krate);
        assert_eq!(files.len(), 1);
        let old = without_stated(&files[0].1);
        assert!(files[0].1.contains("\"stated\"") && !old.contains("\"stated\""), "{old}");
        std::fs::write(krate.join(".inlean").join(&files[0].0), &old).unwrap();

        // Without Lean and with an empty cache, so that nothing but the committed result is used.
        let bare = Env { cache: &root.join("empty"), vendor: None, no_lean: true, target: Some(&target) };
        let output = cargo(&krate, &["run"], &bare);
        if builds {
            assert!(ok(&output, "a crate with an older result").contains("sized"));
        } else {
            let stderr = failed(&output, "a crate with an older result and a type for `Nat`");
            assert!(stderr.contains("mismatched types"), "{stderr}");
        }

        let stderr = failed(&cargo(&krate, &["build"], &env(Some("check"), false)), "check of an older result");
        assert!(stderr.contains("differs from what Lean says now"), "{stderr}");
        ok(&cargo(&krate, &["build"], &env(Some("1"), false)), "vendoring again");
        assert_eq!(committed(&krate), files);
        assert!(ok(&cargo(&krate, &["run"], &bare), "a crate with a new result").contains("sized"));
    }
    let _ = std::fs::remove_dir_all(&root);
}
