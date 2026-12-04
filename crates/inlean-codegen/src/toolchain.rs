//! Finds the Lean toolchain of the pinned release, and downloads it when a block needs Lean
//! and there is none.
//!
//! Only a block that has to run Lean asks for the toolchain: one with no committed result and
//! nothing in the local cache. So a build whose blocks all have results never looks for Lean,
//! let alone downloads it, and neither does a build of anything that depends on such a crate.

use crate::paths;
use crate::sha256;
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

/// The only Lean release this crate works with. The driver uses compiler internals.
pub const LEAN_VERSION: &str = "4.36.0";

/// SHA-256 of the release archives, as published by GitHub for the release assets.
struct Archive {
    platform: &'static str,
    tar_zst: &'static str,
    zip: &'static str,
}

const ARCHIVES: &[Archive] = &[
    Archive {
        platform: "darwin_aarch64",
        tar_zst: "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd",
        zip: "35ea8a8eba3d014feb16414610454322f6aad7679f8f0d9f09fb63754bb16e39",
    },
    Archive {
        platform: "darwin",
        tar_zst: "476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce",
        zip: "39d519550cc574ff8814f5a7d3da9bcc8fd8e27c37ac79ef75a23b66b18fa5e2",
    },
    Archive {
        platform: "linux",
        tar_zst: "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
        zip: "92a996be487b48e1c2f2985be6b150490475c94d02f5a5e26665a9dab780902a",
    },
    Archive {
        platform: "linux_aarch64",
        tar_zst: "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726",
        zip: "3f738f79418929e215b69661c7cc34dba193ee1db648cb9b5020efbd9118bab6",
    },
];

/// Parts of the release that running `lean` does not need: static libraries, editor indexes
/// and the bundled C compiler's libraries. Together about 0.9 GB of 3.2 GB.
const SKIPPED: &[&str] = &["*.a", "*.ilean", "*/lib/libLLVM*", "*/lib/libclang-cpp*"];

/// The directory of the Lean toolchain to run: the one `INLEAN_LEAN_TOOLCHAIN` names, else
/// elan's toolchain of the pinned release, else the one in inlean's cache directory, which is
/// downloaded there first if it is missing and downloads are allowed.
///
/// The answer, an error included, holds for the rest of the process: the compiler expands
/// every block of a crate in one process, and a failed download is not retried per block.
pub fn toolchain() -> Result<PathBuf, String> {
    static FOUND: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    FOUND.get_or_init(find).clone()
}

fn find() -> Result<PathBuf, String> {
    if let Some(dir) = env::var_os("INLEAN_LEAN_TOOLCHAIN").filter(|dir| !dir.is_empty()).map(PathBuf::from) {
        if is_pinned_toolchain(&dir) {
            return Ok(dir);
        }
        return Err(format!(
            "INLEAN_LEAN_TOOLCHAIN={} is not a Lean {LEAN_VERSION} toolchain (expected bin/lean of that release)",
            dir.display()
        ));
    }
    if let Some(dir) = elan_toolchain().filter(|dir| is_pinned_toolchain(dir)) {
        return Ok(dir);
    }
    let install = format!(
        "install it with `elan toolchain install leanprover/lean4:v{LEAN_VERSION}`, \
         or set INLEAN_LEAN_TOOLCHAIN to its directory"
    );
    let Some(archive) = archive() else {
        return Err(format!("no Lean {LEAN_VERSION} toolchain, and inlean downloads Lean only on macOS and Linux: {install}"));
    };
    let dir = paths::cache_dir()?.join("toolchains").join(format!("lean-{LEAN_VERSION}-{}", archive.platform));
    if is_pinned_toolchain(&dir) {
        return Ok(dir);
    }
    if let Some(variable) = downloads_forbidden() {
        return Err(format!("no Lean {LEAN_VERSION} toolchain, and {variable} forbids downloading it: {install}"));
    }
    eprintln!("inlean: downloading Lean {LEAN_VERSION} (about 640 MB) into {}", dir.display());
    download(&dir, archive).map_err(|e| format!("no Lean {LEAN_VERSION} toolchain, and downloading it failed: {e}; {install}"))?;
    eprintln!("inlean: installed Lean {LEAN_VERSION} in {}", dir.display());
    Ok(dir)
}

/// The archive for the machine this runs on, which is the machine that will run Lean.
fn archive() -> Option<&'static Archive> {
    let platform = match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => "darwin_aarch64",
        ("macos", "x86_64") => "darwin",
        ("linux", "x86_64") => "linux",
        ("linux", "aarch64") => "linux_aarch64",
        _ => return None,
    };
    ARCHIVES.iter().find(|a| a.platform == platform)
}

fn is_pinned_toolchain(dir: &Path) -> bool {
    let Ok(output) = Command::new(dir.join("bin").join("lean")).arg("--version").output() else {
        return false;
    };
    String::from_utf8_lossy(&output.stdout).contains(&format!("version {LEAN_VERSION},"))
}

fn elan_toolchain() -> Option<PathBuf> {
    let elan = env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan")))?;
    Some(elan.join("toolchains").join(format!("leanprover--lean4---v{LEAN_VERSION}")))
}

/// The variable that forbids downloading, if one is set.
fn downloads_forbidden() -> Option<&'static str> {
    let set = |name: &str| env::var(name).is_ok_and(|v| !v.is_empty() && v != "0" && v != "false");
    ["INLEAN_OFFLINE", "CARGO_NET_OFFLINE", "DOCS_RS"].into_iter().find(|name| set(name))
}

fn run(command: &mut Command) -> Result<(), String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let output = command.output().map_err(|e| format!("cannot run `{program}`: {e}"))?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!("`{program}` failed ({}): {}", output.status, String::from_utf8_lossy(&output.stderr).trim()))
    }
}

fn sha256_of_file(path: &Path) -> Result<String, String> {
    let mut file = fs::File::open(path).map_err(|e| format!("cannot open {}: {e}", path.display()))?;
    let mut hasher = sha256::Hasher::default();
    let mut buffer = vec![0u8; 1 << 20];
    loop {
        let n = file.read(&mut buffer).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if n == 0 {
            return Ok(hasher.finish());
        }
        hasher.update(&buffer[..n]);
    }
}

/// Unpacks `archive` into `out`, without the archive's top-level directory.
fn unpack(archive: &Path, out: &Path, zstd: bool) -> Result<(), String> {
    fs::create_dir_all(out).map_err(|e| format!("cannot create {}: {e}", out.display()))?;
    if zstd {
        let mut decoder = Command::new("zstd")
            .args(["--decompress", "--stdout"])
            .arg(archive)
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot run `zstd`: {e}"))?;
        let mut tar = Command::new("tar");
        tar.args(["-x", "-f", "-", "--strip-components=1", "-C"]).arg(out);
        for pattern in SKIPPED {
            tar.arg("--exclude").arg(pattern);
        }
        tar.stdin(decoder.stdout.take().expect("piped stdout"));
        let unpacked = run(&mut tar);
        let decoded = decoder.wait().map_err(|e| format!("cannot wait for `zstd`: {e}"))?;
        unpacked?;
        if !decoded.success() {
            return Err(format!("`zstd` failed ({decoded})"));
        }
        return Ok(());
    }
    // Without zstd: the zip archive. `unzip` cannot strip the top-level directory, so unpack
    // beside `out` and move the one directory inside into place.
    let raw = out.with_extension("raw");
    let mut unzip = Command::new("unzip");
    unzip.arg("-q").arg(archive).arg("-d").arg(&raw).arg("-x").args(SKIPPED);
    run(&mut unzip)?;
    let top = fs::read_dir(&raw)
        .ok()
        .and_then(|mut entries| entries.next())
        .and_then(Result::ok)
        .ok_or("the archive is empty")?
        .path();
    fs::remove_dir(out).and_then(|()| fs::rename(top, out)).map_err(|e| format!("cannot move the toolchain into place: {e}"))?;
    let _ = fs::remove_dir_all(raw);
    Ok(())
}

fn download_into(dest: &Path, archive: &Archive, scratch: &Path) -> Result<(), String> {
    let _ = fs::remove_dir_all(scratch);
    fs::create_dir_all(scratch).map_err(|e| format!("cannot create {}: {e}", scratch.display()))?;
    // The zstd archive is a third smaller, but needs the `zstd` program.
    let zstd = Command::new("zstd").arg("--version").output().is_ok_and(|o| o.status.success());
    let (extension, expected) = if zstd { ("tar.zst", archive.tar_zst) } else { ("zip", archive.zip) };
    let name = format!("lean-{LEAN_VERSION}-{}.{extension}", archive.platform);
    let url = format!("https://github.com/leanprover/lean4/releases/download/v{LEAN_VERSION}/{name}");
    let file = scratch.join(&name);
    run(Command::new("curl")
        .args(["--fail", "--location", "--silent", "--show-error", "--retry", "3", "--output"])
        .arg(&file)
        .arg(&url))?;
    let actual = sha256_of_file(&file)?;
    if actual != expected {
        return Err(format!("{url} has SHA-256 {actual}, expected {expected}"));
    }
    let out = scratch.join("toolchain");
    unpack(&file, &out, zstd)?;
    if !is_pinned_toolchain(&out) {
        return Err(format!("the toolchain unpacked from {url} does not run"));
    }
    fs::rename(&out, dest).map_err(|e| format!("cannot move the toolchain to {}: {e}", dest.display()))
}

/// Downloads the toolchain to `dest`, unless another build gets there first.
fn download(dest: &Path, archive: &Archive) -> Result<(), String> {
    let parent = dest.parent().ok_or("toolchain path without a parent")?;
    fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    let name = dest.file_name().unwrap_or_default().to_string_lossy();
    // A directory is created atomically, so it serves as a lock between concurrent builds.
    let lock = parent.join(format!(".{name}.lock"));
    let started = Instant::now();
    while let Err(e) = fs::create_dir(&lock) {
        if is_pinned_toolchain(dest) {
            return Ok(());
        }
        if e.kind() != std::io::ErrorKind::AlreadyExists {
            return Err(format!("cannot create {}: {e}", lock.display()));
        }
        if started.elapsed() > Duration::from_secs(30 * 60) {
            return Err(format!("another build seems to be downloading Lean; if none is, remove {}", lock.display()));
        }
        std::thread::sleep(Duration::from_millis(500));
    }
    let scratch = parent.join(format!(".{name}.partial"));
    let result = if is_pinned_toolchain(dest) { Ok(()) } else { download_into(dest, archive, &scratch) };
    let _ = fs::remove_dir_all(&scratch);
    let _ = fs::remove_dir(&lock);
    result
}
