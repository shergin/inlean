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
    /// Rust types of the crate's choice: a Lean type as it is written, such as `BitVec 256`,
    /// and the path of the type that implements `Primitive` for it.
    pub types: Vec<(String, String)>,
    /// The Rust types that stand for opaque Lean types: the name of a type a block declares
    /// with `opaque`, and the path of the Rust type whose values Lean carries for it.
    pub opaque: Vec<(String, String)>,
    /// The Rust types that stand for foreign types: the name of a structure or inductive type
    /// a block defines, and the path of the Rust type whose values Lean carries for it. The
    /// Lean definition is then a model: proofs are about it, and only declarations bound to
    /// Rust functions may use it.
    pub foreign: Vec<(String, String)>,
    /// The Rust functions that are trusted to stand behind Lean declarations: the name of a
    /// declaration a block marks `@[extern]`, and the path of the function that runs in its
    /// place. Nothing checks that the function computes what the declaration says.
    pub trusted: Vec<(String, String)>,
}

/// The parts of a dotted TOML key, where a quoted part may itself contain dots.
fn key_path(dotted: &str) -> Vec<String> {
    let mut parts = vec![String::new()];
    let mut quote = None;
    for c in dotted.trim().chars() {
        match quote {
            Some(open) if c == open => quote = None,
            Some(_) => parts.last_mut().unwrap().push(c),
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == '.' => parts.push(String::new()),
            None if c.is_whitespace() => {}
            None => parts.last_mut().unwrap().push(c),
        }
    }
    parts
}

/// The index of the first `needle` in `text` that is outside quotes.
fn find_unquoted(text: &str, needle: char) -> Option<usize> {
    let mut quote = None;
    for (i, c) in text.char_indices() {
        match quote {
            Some(open) if c == open => quote = None,
            Some(_) => {}
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == needle => return Some(i),
            None => {}
        }
    }
    None
}

/// `text` cut at every `separator` that is outside quotes.
fn split_unquoted(mut text: &str, separator: char) -> Vec<&str> {
    let mut parts = Vec::new();
    while let Some(i) = find_unquoted(text, separator) {
        parts.push(&text[..i]);
        text = &text[i + 1..];
    }
    parts.push(text);
    parts
}

impl Options {
    /// The options a crate sets in its `Cargo.toml`, under `[package.metadata.inlean]`.
    ///
    /// This reads the spellings TOML allows for booleans and strings in a table: the table
    /// as a header, as dotted keys, or as an inline table, with bare or quoted keys. It is
    /// not a TOML parser, which the macro would otherwise need a dependency for.
    pub fn from_manifest(manifest: &str) -> Options {
        let unquote = |value: &str| value.trim().trim_matches(|c| c == '"' || c == '\'').to_owned();
        let pair = |entry| find_unquoted(entry, '=').map(|i| (&entry[..i], entry[i + 1..].trim()));
        let mut options = Options::default();
        let mut section: Vec<String> = Vec::new();
        for line in manifest.lines() {
            let line = line[..find_unquoted(line, '#').unwrap_or(line.len())].trim();
            if let Some(header) = line.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
                section = key_path(header);
                continue;
            }
            let Some((key, value)) = pair(line) else { continue };
            let mut prefix = section.clone();
            prefix.extend(key_path(key));
            // `inlean = { trust-compiler = true }`: the keys inside continue the path.
            let entries: Vec<(Vec<String>, &str)> = match value.strip_prefix('{').and_then(|v| v.strip_suffix('}')) {
                Some(inline) => split_unquoted(inline, ',')
                    .into_iter()
                    .filter_map(pair)
                    .map(|(k, v)| (prefix.iter().cloned().chain(key_path(k)).collect(), v))
                    .collect(),
                None => vec![(prefix, value)],
            };
            for (full, value) in entries {
                let full: Vec<&str> = full.iter().map(String::as_str).collect();
                match full.as_slice() {
                    ["package", "metadata", "inlean", "trust-compiler"] => options.trust_compiler = value == "true",
                    ["package", "metadata", "inlean", table @ ("types" | "opaque" | "foreign" | "trusted"), lean] => {
                        // Lean types are compared as written with single spaces.
                        let lean = lean.split_whitespace().collect::<Vec<_>>().join(" ");
                        let entries = match *table {
                            "types" => &mut options.types,
                            "opaque" => &mut options.opaque,
                            "foreign" => &mut options.foreign,
                            _ => &mut options.trusted,
                        };
                        entries.push((lean, unquote(value)));
                    }
                    _ => {}
                }
            }
        }
        options
    }

    /// What is wrong with the options, if anything.
    fn check(&self) -> Result<(), String> {
        let rooted = |path: &str| {
            (path.starts_with("crate::") || path.starts_with("::"))
                && path.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':')
        };
        for (lean, path) in &self.types {
            if !rooted(path) {
                return Err(format!(
                    "Cargo.toml gives `{path}` as the Rust type for `{lean}`; \
                     write the path of a type that implements `inlean::Primitive`, starting with `crate::` or `::`"
                ));
            }
        }
        for (lean, path) in &self.foreign {
            if !rooted(path) {
                return Err(format!(
                    "Cargo.toml gives `{path}` as the Rust type for the foreign type `{lean}`; \
                     write the path of the type, starting with `crate::` or `::` \
                     (name a generic type such as `Arc<T>` through a type alias of the crate)"
                ));
            }
        }
        for (lean, path) in &self.trusted {
            if !rooted(path) {
                return Err(format!(
                    "Cargo.toml gives `{path}` as the Rust function trusted for `{lean}`; \
                     write the path of the function, starting with `crate::` or `::`"
                ));
            }
        }
        for (lean, path) in &self.opaque {
            if !rooted(path) {
                return Err(format!(
                    "Cargo.toml gives `{path}` as the Rust type for the opaque type `{lean}`; \
                     write the path of the type, starting with `crate::` or `::` \
                     (name a generic type such as `Arc<T>` through a type alias of the crate)"
                ));
            }
        }
        Ok(())
    }
}

/// What to add to an error of Lean's that says a collection of inlean's library has no
/// operations at some element types: the line that gives it them.
fn instantiation_hint(message: &str) -> Option<String> {
    if !message.starts_with("failed to synthesize") {
        return None;
    }
    let class = message.lines().nth(1)?.trim();
    let class = class.strip_prefix("Inlean.").unwrap_or(class);
    let (collection, types) = class.split_once(".Ops ")?;
    matches!(collection, "Vec" | "VecDeque" | "HashMap" | "HashSet").then(|| {
        format!(
            "a `{collection}` is used at element types it has no operations for; \
             add `instantiate {collection} {types}` to the block, once for each collection of each element type"
        )
    })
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
        // It names an operation of inlean's library and is not that operation.
        "extern" if !detail.is_empty() => format!(
            "`{decl}` is bound to `{detail}` of inlean's library, but it is not that function applied to its own \
             parameters in order, so the Rust function would not compute what `{decl}` says; `instantiate` \
             writes the operations of a collection"
        ),
        "extern" => format!(
            "`{decl}` is `@[extern]`: there is no Lean code to translate. To have a Rust function run in its place, \
             name the function in Cargo.toml, as `\"{decl}\" = \"crate::...\"` under `[package.metadata.inlean.trusted]`; \
             nothing then checks that it computes what `{decl}` says"
        ),
        "init" => format!("`{decl}` is an initializer, which cannot run in generated Rust"),
        // Lean compiled no code for it, so no export would come of it, and nothing would say so.
        "export" => {
            let marked = format!("`{decl}` is marked `@[export]`, but");
            match detail {
                "type" => format!(
                    "{marked} it returns a type, which Lean compiles no code for: \
                     an exported function must return a value, not a type"
                ),
                "proposition" => format!(
                    "{marked} it returns a proposition, which Lean compiles no code for: \
                     an exported function must return a value, such as a `Bool`"
                ),
                "inductive" => format!(
                    "{marked} it is a type, which Lean compiles no code for: `@[export]` is for functions, \
                     and a type of the block gets its Rust definition from the exported functions that mention it"
                ),
                "proof" => format!(
                    "{marked} it is a proof, which Lean compiles no code for: \
                     there is nothing for Rust to call, and a theorem is checked without `@[export]`"
                ),
                "noncomputable" => {
                    format!("{marked} it is `noncomputable`: Lean compiled no code for it, so there is nothing for Rust to call")
                }
                _ => format!("{marked} Lean compiled no code for it, so there is nothing for Rust to call"),
            }
        }
        other => format!("`{decl}` is not accepted ({other})"),
    }
}

/// Checks `snippet` with Lean and translates it.
///
/// `module_name` names the hidden module of the expansion; it must be unique among the
/// expansions that share a Rust module. `runtime` is the path the generated code uses for
/// the runtime crate.
pub fn expand(snippet: &str, module_name: &str, runtime: &str, options: &Options) -> Result<Expansion, Failure> {
    options.check().map_err(|message| Failure::Rejected(vec![whole(message)]))?;
    let report = lean::check(snippet).map_err(Failure::Unavailable)?;
    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    for m in &report.messages {
        let message = match instantiation_hint(&m.text) {
            Some(hint) => format!("{}\n\n{hint}", m.text.trim_end()),
            None => m.text.clone(),
        };
        let diagnostic = Diagnostic { severity: m.severity, line: m.line, col: m.col, end: m.end, message };
        match m.severity {
            // A command that writes many declarations, as `instantiate` does, gets the same
            // error from Lean for each of them. It is one mistake, at one place.
            Severity::Error if errors.iter().any(|e: &Diagnostic| (e.line, e.col, &e.message) == (m.line, m.col, &diagnostic.message)) => {}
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
    let mut seen = Vec::new();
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
        // A declaration the crate names a Rust function for is one it chose to trust.
        if field(v, "kind") == "extern" && options.trusted.iter().any(|(lean, _)| *lean == decl) {
            continue;
        }
        let message = violation_message(&decl, &field(v, "kind"), &field(v, "detail"));
        // A proof can use many generated axioms; one message per declaration says it all.
        if errors.iter().any(|e: &Diagnostic| e.message == message) {
            continue;
        }
        // A command that writes many declarations puts them all at its own place. What is
        // wrong with one of them for a reason is wrong with the rest for the same reason.
        let cause = (number("line"), number("col"), field(v, "kind"), field(v, "detail"));
        if seen.contains(&cause) {
            continue;
        }
        seen.push(cause);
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
    let (primitives, opaque_types) = (options.types.clone(), options.opaque.clone());
    let (foreign_types, trusted) = (options.foreign.clone(), options.trusted.clone());
    let translate = move || {
        let mut module = ir::Module::from_json(&report.result).map_err(|e| format!("cannot read Lean's output: {e}"))?;
        module.primitives = primitives;
        module.opaque_types = opaque_types;
        module.foreign_types = foreign_types;
        module.trusted = trusted;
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
