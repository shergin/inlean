//! The engine behind `inlean`'s macros: runs Lean on a snippet and translates the compiler
//! IR of its exported functions to Rust.
//!
//! This crate is an implementation detail of `inlean`; depend on `inlean` instead.

mod boundary;
pub mod emit;
pub mod ir;
pub mod json;
pub mod lean;
mod paths;
pub mod sha256;
mod toolchain;

pub use lean::Severity;

/// Something to tell the user about a place in the snippet.
#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub severity: Severity,
    /// 1-based line in the snippet, or 0 when the diagnostic is about the snippet as a whole.
    pub line: u32,
    /// 0-based column in characters.
    pub col: u32,
    /// Exclusive end, when Lean gave a range.
    pub end: Option<(u32, u32)>,
    pub message: String,
}

/// The Rust code for a snippet, with the warnings Lean had about it.
#[derive(Debug, Clone)]
pub struct Expansion {
    pub code: String,
    pub warnings: Vec<Diagnostic>,
}

/// Why a snippet has no expansion.
#[derive(Debug, Clone)]
pub enum Failure {
    /// The snippet is wrong, or uses something that is not supported; says where.
    Rejected(Vec<Diagnostic>),
    /// Lean could not be run at all.
    Unavailable(String),
}

/// What the crate that contains a snippet has chosen.
#[derive(Debug, Clone, Default)]
pub struct Options {
    /// Accept proofs by `native_decide` and `bv_decide`. Both evaluate a check with compiled
    /// code and take its answer as an axiom, so they trust Lean's compiler where other
    /// proofs trust only its kernel.
    pub trust_compiler: bool,
}

impl Options {
    /// The options a crate sets in its `Cargo.toml`, under `[package.metadata.inlean]`.
    ///
    /// This reads the spellings TOML allows for one boolean in one table: the table as a
    /// header, as dotted keys, or as an inline table, with bare or quoted keys. It is not a
    /// TOML parser, which the macro would otherwise need a dependency for.
    pub fn from_manifest(manifest: &str) -> Options {
        let unquote = |part: &str| part.trim().trim_matches(|c| c == '"' || c == '\'').to_owned();
        let path = |dotted: &str| dotted.split('.').map(unquote).collect::<Vec<_>>();
        let mut options = Options::default();
        let mut section: Vec<String> = Vec::new();
        for line in manifest.lines().map(|line| line.split('#').next().unwrap_or_default().trim()) {
            if let Some(header) = line.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
                section = path(header);
                continue;
            }
            let Some((key, value)) = line.split_once('=') else { continue };
            let mut key_path = section.clone();
            key_path.extend(path(key));
            // `inlean = { trust-compiler = true }`: the keys inside continue the path.
            let value = value.trim();
            let entries: Vec<(Vec<String>, &str)> = match value.strip_prefix('{').and_then(|v| v.strip_suffix('}')) {
                Some(inline) => inline
                    .split(',')
                    .filter_map(|entry| entry.split_once('='))
                    .map(|(k, v)| (key_path.iter().cloned().chain(path(k)).collect(), v.trim()))
                    .collect(),
                None => vec![(key_path, value)],
            };
            for (full, value) in entries {
                if full == ["package", "metadata", "inlean", "trust-compiler"] {
                    options.trust_compiler = value == "true";
                }
            }
        }
        options
    }
}

fn violation_message(decl: &str, kind: &str, detail: &str) -> String {
    match kind {
        "sorry" => format!("`{decl}` depends on `sorry`"),
        "axiom" if detail.contains("._native.") => {
            // `native_decide` and `bv_decide` each add an axiom saying a compiled check returned true.
            let tactic = if detail.contains("bv_decide") { "bv_decide" } else { "native_decide" };
            format!(
                "`{decl}` is proved with `{tactic}`, which trusts Lean's compiler instead of its kernel; \
                 to accept such proofs, set `trust-compiler = true` under `[package.metadata.inlean]` in Cargo.toml"
            )
        }
        "axiom" if decl == detail => format!("`{decl}` is an axiom; only `propext`, `Classical.choice` and `Quot.sound` are accepted"),
        "axiom" => format!("`{decl}` depends on the axiom `{detail}`; only `propext`, `Classical.choice` and `Quot.sound` are accepted"),
        "unsafe" => format!("`{decl}` is `unsafe`"),
        "implemented_by" => format!("`{decl}` is `@[implemented_by {detail}]`: what would run is not what the proofs are about"),
        "extern" => format!("`{decl}` is `@[extern]`: there is no Lean code to translate"),
        "init" => format!("`{decl}` is an initializer, which cannot run in generated Rust"),
        other => format!("`{decl}` is not accepted ({other})"),
    }
}

/// Checks `snippet` with Lean and translates it.
///
/// `module_name` names the hidden module of the expansion; it must be unique among the
/// expansions that share a Rust module. `runtime` is the path the generated code uses for
/// the runtime crate.
pub fn expand(snippet: &str, module_name: &str, runtime: &str, options: &Options) -> Result<Expansion, Failure> {
    let report = lean::check(snippet).map_err(Failure::Unavailable)?;
    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    for m in &report.messages {
        let diagnostic = Diagnostic { severity: m.severity, line: m.line, col: m.col, end: m.end, message: m.text.clone() };
        match m.severity {
            Severity::Error => errors.push(diagnostic),
            // Reported below as an error, at the declaration, with the other policy violations.
            Severity::Warning if m.kind == "hasSorry" => {}
            Severity::Warning => warnings.push(diagnostic),
            Severity::Info => {}
        }
    }
    let result = &report.result;
    if result.get("ok").and_then(json::Json::as_bool) != Some(true) {
        if errors.is_empty() {
            return Err(Failure::Unavailable("Lean rejected the snippet without saying why".to_owned()));
        }
        return Err(Failure::Rejected(errors));
    }
    let field = |v: &json::Json, key: &str| v.get(key).and_then(json::Json::as_str).unwrap_or_default().to_owned();
    for v in result.get("violations").and_then(json::Json::as_arr).unwrap_or_default() {
        let number = |key: &str| v.get(key).and_then(json::Json::as_u32).unwrap_or(0);
        let decl = field(v, "decl");
        // The axioms a tactic generates are reported through the declarations that use them.
        if decl.contains("._native.") {
            continue;
        }
        if options.trust_compiler && field(v, "kind") == "axiom" && field(v, "detail").contains("._native.") {
            continue;
        }
        let message = violation_message(&decl, &field(v, "kind"), &field(v, "detail"));
        // A proof can use many generated axioms; one message per declaration says it all.
        if errors.iter().any(|e: &Diagnostic| e.message == message) {
            continue;
        }
        errors.push(Diagnostic {
            severity: Severity::Error,
            line: number("line"),
            col: number("col"),
            end: Some((number("endLine"), number("endCol"))),
            message,
        });
    }
    for name in result.get("missing").and_then(json::Json::as_arr).unwrap_or_default() {
        let name = name.as_str().unwrap_or_default();
        errors.push(whole(format!("Lean has no compiled code for `{name}`")));
    }
    if !errors.is_empty() {
        return Err(Failure::Rejected(errors));
    }
    // Reading and translating the IR recurse once per nesting level of the Lean code. A thread
    // with a large stack makes deep nesting a non-issue, whatever stack the caller runs on.
    let (module_name, runtime) = (module_name.to_owned(), runtime.to_owned());
    let translate = move || {
        let module = ir::Module::from_json(&report.result).map_err(|e| format!("cannot read Lean's output: {e}"))?;
        Ok(emit::emit(&module, &module_name, &runtime))
    };
    let translated: Result<_, String> = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(translate)
        .map_err(|e| format!("cannot start a thread: {e}"))
        .and_then(|thread| thread.join().map_err(|_| "the translator panicked".to_owned()))
        .and_then(|result| result);
    match translated.map_err(Failure::Unavailable)? {
        Ok(code) => Ok(Expansion { code, warnings }),
        Err(unsupported) => Err(Failure::Rejected(
            unsupported
                .into_iter()
                .map(|u| {
                    let ((line, col), end) = u.range;
                    Diagnostic {
                        severity: Severity::Error,
                        line,
                        col,
                        end: (line != 0).then_some(end),
                        message: format!("`{}` {}", u.decl, u.message),
                    }
                })
                .collect(),
        )),
    }
}

fn whole(message: String) -> Diagnostic {
    Diagnostic { severity: Severity::Error, line: 0, col: 0, end: None, message }
}
