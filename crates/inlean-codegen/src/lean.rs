//! Running Lean on a snippet, and the cache of what it said.

use crate::json::Json;
use crate::sha256;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// The Lean program that elaborates a snippet and prints its IR.
const DRIVER: &str = include_str!("../lean/Driver.lean");

/// The Lean library a snippet gets with `import Inlean`.
const LIBRARY: &str = include_str!("../lean/Inlean.lean");

/// The version of what is stored about a snippet. A result stored under another version
/// is not read.
const FORMAT: &str = "2";

/// The name the snippet's file has in stored results, whatever it was called when Lean ran.
const SNIPPET_NAME: &str = "snippet.lean";

/// The Lean release the driver is written for.
pub const LEAN_VERSION: &str = env!("INLEAN_LEAN_VERSION");

/// The directory of the Lean toolchain found when this crate was built, or empty.
const TOOLCHAIN: &str = env!("INLEAN_TOOLCHAIN_RESOLVED");

/// The directory of the Lean toolchain this crate runs, if one was found when it was built.
pub fn toolchain() -> Option<&'static Path> {
    (!TOOLCHAIN.is_empty()).then(|| Path::new(TOOLCHAIN))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Info,
}

/// A message from Lean. Lines are 1-based, columns are 0-based and count characters, both
/// relative to the snippet.
#[derive(Debug, Clone)]
pub struct Message {
    pub severity: Severity,
    pub line: u32,
    pub col: u32,
    pub end: Option<(u32, u32)>,
    pub text: String,
    /// Lean's tag for the message, such as `hasSorry`.
    pub kind: String,
}

/// What Lean reported about a snippet.
#[derive(Debug, Clone)]
pub struct Report {
    pub messages: Vec<Message>,
    /// The driver's final object. `ok` is false when the snippet has errors.
    pub result: Json,
}

pub use crate::paths::cache_dir;

/// The cache key of a snippet: everything that determines what Lean says about it.
pub fn key(snippet: &str) -> String {
    sha256::hex_digest_of_parts(&[
        FORMAT.as_bytes(),
        LEAN_VERSION.as_bytes(),
        DRIVER.as_bytes(),
        LIBRARY.as_bytes(),
        snippet.as_bytes(),
    ])
}

fn parse_report(stdout: &str) -> Result<Report, String> {
    let mut messages = Vec::new();
    let mut result = None;
    for line in stdout.lines().filter(|l| !l.trim().is_empty()) {
        let Ok(json) = Json::parse(line) else {
            // Not ours and not a message: something the snippet printed while elaborating.
            continue;
        };
        if json.get("inlean").is_some() {
            result = Some(json);
        } else if let Some(severity) = json.get("severity").and_then(Json::as_str) {
            let position = |key: &str| {
                let pos = json.get(key)?;
                Some((pos.get("line")?.as_u32()?, pos.get("column")?.as_u32()?))
            };
            let (line, col) = position("pos").unwrap_or((1, 0));
            messages.push(Message {
                severity: match severity {
                    "error" => Severity::Error,
                    "warning" => Severity::Warning,
                    _ => Severity::Info,
                },
                line,
                col,
                end: position("endPos"),
                text: json.get("data").and_then(Json::as_str).unwrap_or_default().to_owned(),
                kind: json.get("kind").and_then(Json::as_str).unwrap_or_default().to_owned(),
            });
        }
    }
    let result = result.ok_or("Lean exited without a result")?;
    Ok(Report { messages, result })
}

fn write_atomically(path: &Path, contents: &str) -> Result<(), String> {
    let dir = path.parent().ok_or("path without a parent")?;
    fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    let tmp = dir.join(format!(".tmp-{}-{}", std::process::id(), path.file_name().unwrap_or_default().to_string_lossy()));
    fs::write(&tmp, contents).map_err(|e| format!("cannot write {}: {e}", tmp.display()))?;
    fs::rename(&tmp, path).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

fn timeout() -> Duration {
    let seconds = std::env::var("INLEAN_TIMEOUT").ok().and_then(|s| s.parse().ok()).unwrap_or(300);
    Duration::from_secs(seconds)
}

/// The directory that holds the compiled Lean library, compiling it on first use.
fn library(cache: &Path, lean: &Path) -> Result<PathBuf, String> {
    let digest = sha256::hex_digest_of_parts(&[LEAN_VERSION.as_bytes(), LIBRARY.as_bytes()]);
    let dir = cache.join(format!("library-{}", &digest[..16]));
    if dir.join("Inlean.olean").exists() {
        return Ok(dir);
    }
    // Built in a directory of its own and moved into place, so that a concurrent build
    // never sees half of it.
    let scratch = cache.join(format!("library-{}.{}", &digest[..16], std::process::id()));
    write_atomically(&scratch.join("Inlean.lean"), LIBRARY)?;
    let output = Command::new(lean)
        .args(["-o", "Inlean.olean", "Inlean.lean"])
        .current_dir(&scratch)
        .env_remove("LEAN_PATH")
        .output()
        .map_err(|e| format!("cannot run {}: {e}", lean.display()))?;
    if !output.status.success() {
        let _ = fs::remove_dir_all(&scratch);
        return Err(format!("cannot compile inlean's Lean library: {}", String::from_utf8_lossy(&output.stdout).trim()));
    }
    if fs::rename(&scratch, &dir).is_err() {
        // Another build got there first.
        let _ = fs::remove_dir_all(&scratch);
    }
    Ok(dir)
}

fn run_lean(cache: &Path, key: &str, snippet: &str) -> Result<String, String> {
    let Some(toolchain) = toolchain() else {
        return Err(format!(
            "no Lean {LEAN_VERSION} toolchain, and it was not downloaded (see the build warnings of inlean-codegen): \
             install it with `elan toolchain install leanprover/lean4:v{LEAN_VERSION}`, \
             or set INLEAN_LEAN_TOOLCHAIN to its directory, then rebuild"
        ));
    };
    let lean = toolchain.join("bin").join("lean");
    let driver = cache.join(format!("driver-{}.lean", &sha256::hex_digest(DRIVER.as_bytes())[..16]));
    if !driver.exists() {
        write_atomically(&driver, DRIVER)?;
    }
    let work = cache.join("work");
    let input = work.join(format!("{}-{}.lean", &key[..16], std::process::id()));
    write_atomically(&input, snippet)?;

    let mut child = Command::new(&lean)
        .arg("--run")
        .arg(&driver)
        .arg(&input)
        .current_dir(&work)
        .env("LEAN_PATH", library(cache, &lean)?)
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_SRC_PATH")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", lean.display()))?;

    // Drain both pipes on threads so a chatty child cannot block on a full pipe.
    let mut stdout = child.stdout.take().expect("piped stdout");
    let mut stderr = child.stderr.take().expect("piped stderr");
    let out = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = stdout.read_to_string(&mut text);
        text
    });
    let err = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = stderr.read_to_string(&mut text);
        text
    });
    let deadline = Instant::now() + timeout();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = fs::remove_file(&input);
                return Err(format!(
                    "Lean did not finish within {} s (raise the limit with INLEAN_TIMEOUT)",
                    timeout().as_secs()
                ));
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => return Err(format!("cannot wait for Lean: {e}")),
        }
    };
    let _ = fs::remove_file(&input);
    // Lean's messages name the file they are about. Stored results must not depend on
    // where that file happened to be.
    let stdout = out.join().unwrap_or_default().replace(&input.display().to_string(), SNIPPET_NAME);
    let stderr = err.join().unwrap_or_default();
    if !status.success() {
        return Err(format!("Lean failed ({status}): {}", stderr.trim()));
    }
    Ok(stdout)
}

fn cached_path(cache: &Path, key: &str) -> PathBuf {
    cache.join("results").join(&key[..2]).join(format!("{key}.jsonl"))
}

/// What to do with results committed next to a crate, in its `.inlean` directory.
#[derive(Clone, Copy, PartialEq)]
enum Vendoring {
    /// Use a committed result when there is one. The default.
    Read,
    /// Store the result of every snippet (`INLEAN_VENDOR=1`).
    Write,
    /// Fail if a committed result is missing or differs from Lean's (`INLEAN_VENDOR=check`).
    Check,
}

fn vendoring() -> Result<Vendoring, String> {
    // Only for the packages being built for their own sake, never for their dependencies,
    // whose sources are not ours to write to or to judge.
    if std::env::var_os("CARGO_PRIMARY_PACKAGE").is_none() {
        return Ok(Vendoring::Read);
    }
    match std::env::var("INLEAN_VENDOR").as_deref() {
        Ok("check") => Ok(Vendoring::Check),
        Ok("1") => Ok(Vendoring::Write),
        Ok("") | Ok("0") | Err(_) => Ok(Vendoring::Read),
        Ok(other) => Err(format!("INLEAN_VENDOR is `{other}`; it must be `1` to write committed results or `check` to verify them")),
    }
}

/// Where the result for `snippet` is committed in the crate being compiled, if anywhere.
///
/// The name depends on the snippet and the Lean release but not on this crate's own
/// sources, so that a crate published with its results still finds them when it is built
/// with a later patch release of inlean.
fn vendored_path(snippet: &str) -> Option<PathBuf> {
    let root = std::env::var_os("CARGO_MANIFEST_DIR")?;
    let key = sha256::hex_digest_of_parts(&[FORMAT.as_bytes(), LEAN_VERSION.as_bytes(), snippet.as_bytes()]);
    Some(Path::new(&root).join(".inlean").join(format!("{key}.jsonl")))
}

/// Whether [`check`] can answer for `snippet` without running Lean.
pub fn is_cached(snippet: &str) -> bool {
    vendored_path(snippet).is_some_and(|path| path.exists())
        || cache_dir().is_ok_and(|cache| cached_path(&cache, &key(snippet)).exists())
}

/// Elaborates `snippet` with Lean, or returns what Lean said about the same text before:
/// a result committed with the crate, or one in this machine's cache.
pub fn check(snippet: &str) -> Result<Report, String> {
    let mode = vendoring()?;
    let vendored = vendored_path(snippet);
    let committed = vendored.as_ref().and_then(|path| fs::read_to_string(path).ok());
    if mode == Vendoring::Read {
        if let Some(report) = committed.as_deref().and_then(|stdout| parse_report(stdout).ok()) {
            return Ok(report);
        }
    }
    let cache = cache_dir()?;
    let key = key(snippet);
    let cached = cached_path(&cache, &key);
    let stdout = match fs::read_to_string(&cached) {
        Ok(stdout) if parse_report(&stdout).is_ok() => stdout,
        _ => {
            let stdout = run_lean(&cache, &key, snippet)?;
            parse_report(&stdout)?;
            // Only a run that reached the end is stored, so a crash or a timeout is retried.
            let _ = write_atomically(&cached, &stdout);
            stdout
        }
    };
    match (mode, vendored) {
        (Vendoring::Write, Some(path)) => write_atomically(&path, &stdout)?,
        (Vendoring::Check, _) if committed.as_deref() != Some(stdout.as_str()) => {
            let problem = if committed.is_some() { "differs from what Lean says now" } else { "is missing" };
            return Err(format!(
                "the result committed for this block in `.inlean` {problem}; \
                 run `INLEAN_VENDOR=1 cargo build` and commit the directory"
            ));
        }
        _ => {}
    }
    parse_report(&stdout)
}
