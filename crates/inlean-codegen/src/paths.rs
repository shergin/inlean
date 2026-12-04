//! Where inlean keeps files outside the project. Also compiled into the build script.

use std::path::PathBuf;

/// The directory for cached results, scratch files and downloaded toolchains.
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
