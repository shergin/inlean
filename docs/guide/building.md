# Building

This page covers adding inlean to a crate, getting Lean, build time, committing the results of a
crate's blocks, and the environment variables.

Add it from crates.io with `cargo add inlean`, or with `inlean = "0.3"` under `[dependencies]`
in `Cargo.toml`. It needs Rust 1.88 or later and a macOS or Linux build host, x86-64 or ARM64.
CI tests it on all four with stable Rust, and on the two x86-64 hosts with Rust 1.88 as well.

Lean is needed by the author of a block, not by everyone who builds it: a crate that commits
its results (see [Committed results](#committed-results)) builds with no Lean at all. The
macro looks for Lean only when a block has to run it: when the block has no committed result
and no result in the local cache. It needs Lean 4.36.0, exactly that release, and looks in the
directory named by `INLEAN_LEAN_TOOLCHAIN`, then in elan (Lean's toolchain manager), then in
inlean's own cache directory. If none has it, the macro downloads the official release archive
from GitHub into the cache directory, and says so on stderr first. The download is 638 MB and
takes 2.3 GB on disk; on a fast connection it takes about a minute (measured on macOS ARM64).
The archive is checked against its published SHA-256 before it is unpacked. It happens once
per machine. To avoid it, install the toolchain with
`elan toolchain install leanprover/lean4:v4.36.0` or point `INLEAN_LEAN_TOOLCHAIN` at one. To
forbid it, set `INLEAN_OFFLINE=1` or `CARGO_NET_OFFLINE=true`; cargo's `--offline` flag alone
does not reach the macro. A block that needs Lean then fails with an error that says how to
install it.

After that, each block that Lean has not seen costs about 1.2 s of build time. Results are
cached by the block's text, so an unchanged block costs nothing on rebuild. Under
rust-analyzer the macro never runs Lean. It answers from the cache, so a block resolves in the
editor once `cargo check` has compiled it and the file that holds it is next edited, or when
rust-analyzer restarts. Until then its functions are unresolved, and the macro reports no
error. A change to the file of a `lean_file!` reaches the editor only with the next edit of the
Rust file that names it.

## Committed results

What Lean says about a block depends only on the block's text, the Lean release and, with `import
Inlean`, inlean's own Lean library. A crate can keep those results in `.inlean/`, next to its
`Cargo.toml`, and commit them:

```
INLEAN_VENDOR=1 cargo build       # write every block's result to .inlean/
INLEAN_VENDOR=check cargo build   # fail if a result is missing or differs from Lean's (for CI)
```

By default a committed result is used when there is one; otherwise the local cache, otherwise
Lean. With `.inlean/` committed, building the crate, or anything that depends on it, needs no
Lean and downloads nothing: not for downstream users, not on docs.rs, not offline. The author
runs `INLEAN_VENDOR=1` before committing and CI runs `INLEAN_VENDOR=check`, so a committed
result is never older than its block ([principle 5](../principles/5-lean-stays-out.md)). Stale
files are not removed; to start clean, delete the directory and write it again.

A release of inlean that is not a patch release can change the format of the results or the Lean
release. Results committed before the upgrade are then not used, and the blocks need Lean again:
delete `.inlean/`, run `INLEAN_VENDOR=1 cargo build` and commit the directory. Any release can
change the library behind `import Inlean`. Results committed before are then still used and still
work, but where Lean's result for a block is another one, `INLEAN_VENDOR=check` fails until
`INLEAN_VENDOR=1 cargo build` has written it again. The [changelog](../../CHANGELOG.md) says which
releases do either.

A crate published to crates.io has to carry `.inlean/` in its package. Cargo leaves the
directory out when the crate is not in a git repository, since it then skips directories whose
names start with a dot, and when the crate has an `include` list that does not name it.
Packaging does not notice: the verification build of `cargo package` and `cargo publish` finds
the missing results in the author's local cache. Check that `cargo package --list` lists the
files in `.inlean/`, or run `INLEAN_VENDOR=check cargo package`, which fails if a block's
result is missing from the package.

## Environment variables

| Variable | Effect |
| --- | --- |
| `INLEAN_LEAN_TOOLCHAIN` | Use the Lean 4.36.0 toolchain in this directory. |
| `INLEAN_OFFLINE` | Never download Lean. |
| `INLEAN_CACHE_DIR` | Where results and the downloaded toolchain are kept. Default: `~/Library/Caches/inlean` on macOS, `$XDG_CACHE_HOME/inlean` or `~/.cache/inlean` elsewhere. |
| `INLEAN_VENDOR` | `1`: write results to `.inlean/`; `check`: fail if a committed result is missing or stale. |
| `INLEAN_TIMEOUT` | Seconds Lean may take on one block before the build fails. Default: 300. |

---

[Guide](README.md)
