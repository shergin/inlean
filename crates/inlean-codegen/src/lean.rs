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

/// The Lean release the driver is written for.
pub const LEAN_VERSION: &str = env!("INLEAN_LEAN_VERSION");

/// The directory of the Lean toolchain found when this crate was built, or empty.
const TOOLCHAIN: &str = env!("INLEAN_TOOLCHAIN_RESOLVED");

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

/// Where cached results and scratch files live.
pub fn cache_dir() -> Result<PathBuf, String> {
    if let Some(dir) = std::env::var_os("INLEAN_CACHE_DIR") {
        return Ok(PathBuf::from(dir));
    }
    let home = std::env::var_os("HOME").map(PathBuf::from);
    if cfg!(target_os = "macos") {
        if let Some(home) = home {
            return Ok(home.join("Library/Caches/inlean"));
        }
    } else if let Some(dir) = std::env::var_os("XDG_CACHE_HOME") {
        return Ok(PathBuf::from(dir).join("inlean"));
    } else if let Some(home) = home {
        return Ok(home.join(".cache/inlean"));
    }
    Err("cannot choose a cache directory: set INLEAN_CACHE_DIR".to_owned())
}

/// The cache key of a snippet: everything that determines what Lean says about it.
pub fn key(snippet: &str) -> String {
    sha256::hex_digest_of_parts(&[LEAN_VERSION.as_bytes(), DRIVER.as_bytes(), snippet.as_bytes()])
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

fn run_lean(cache: &Path, key: &str, snippet: &str) -> Result<String, String> {
    if TOOLCHAIN.is_empty() {
        return Err(format!(
            "no Lean {LEAN_VERSION} toolchain: install it with `elan toolchain install leanprover/lean4:v{LEAN_VERSION}`, \
             or set INLEAN_LEAN_TOOLCHAIN to its directory, then rebuild"
        ));
    }
    let lean = Path::new(TOOLCHAIN).join("bin").join("lean");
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
        .env_remove("LEAN_PATH")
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
    let stdout = out.join().unwrap_or_default();
    let stderr = err.join().unwrap_or_default();
    if !status.success() {
        return Err(format!("Lean failed ({status}): {}", stderr.trim()));
    }
    Ok(stdout)
}

fn cached_path(cache: &Path, key: &str) -> PathBuf {
    cache.join("results").join(&key[..2]).join(format!("{key}.jsonl"))
}

/// Whether [`check`] can answer for `snippet` without running Lean.
pub fn is_cached(snippet: &str) -> bool {
    cache_dir().is_ok_and(|cache| cached_path(&cache, &key(snippet)).exists())
}

/// Elaborates `snippet` with Lean, or returns what Lean said about the same text before.
pub fn check(snippet: &str) -> Result<Report, String> {
    let cache = cache_dir()?;
    let key = key(snippet);
    let cached = cached_path(&cache, &key);
    if let Ok(stdout) = fs::read_to_string(&cached) {
        if let Ok(report) = parse_report(&stdout) {
            return Ok(report);
        }
    }
    let stdout = run_lean(&cache, &key, snippet)?;
    let report = parse_report(&stdout)?;
    // Only a run that reached the end is stored, so a crash or a timeout is retried.
    let _ = write_atomically(&cached, &stdout);
    Ok(report)
}
