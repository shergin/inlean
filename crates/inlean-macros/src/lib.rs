//! The macros of `inlean`. Use them through the `inlean` crate, whose runtime their
//! expansions refer to, or through the `lean` crate, which exports the hidden pair whose
//! expansions refer to the runtime by that crate's name.

mod source;

use inlean_codegen::{Diagnostic, Failure, Severity};
use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};
use source::{Source, Spans};

/// The path generated code uses for the runtime.
const RUNTIME: &str = "::inlean::__rt";

/// The same for a block of the `lean` crate, which is `inlean` under another name: a crate
/// that depends on `lean` alone has no `::inlean` to name.
const LEAN_CRATE_RUNTIME: &str = "::lean::__rt";

/// Defines each macro twice: under its own name, where the expansion names the runtime
/// through `inlean`, and under a hidden name that the `lean` crate exports as its own,
/// where the expansion names the runtime through `lean`. The two have the same documentation,
/// in which the macros link to each other by the name of the page and not by path: a path
/// would lead from the pages of the `lean` crate to those of this one.
macro_rules! entry_points {
    ($($(#[$doc:meta])* $name:ident, $lean_crate_name:ident => $expand:ident;)*) => {$(
        $(#[$doc])*
        #[proc_macro]
        pub fn $name(input: TokenStream) -> TokenStream {
            $expand(input, RUNTIME)
        }

        $(#[$doc])*
        #[doc(hidden)]
        #[proc_macro]
        pub fn $lean_crate_name(input: TokenStream) -> TokenStream {
            $expand(input, LEAN_CRATE_RUNTIME)
        }
    )*};
}

entry_points! {
    /// Lean code, checked by Lean when the crate is compiled and translated to Rust.
    ///
    /// Every `@[export name]` function of the block becomes a Rust function `name`, public in
    /// the module the macro is used in. Each block is a separate Lean file: blocks do not see
    /// each other's declarations. The build fails, with the error at the offending line, if
    /// Lean reports an error or if a declaration depends on `sorry` or on an axiom other than
    /// `propext`, `Classical.choice` and `Quot.sound`. So does an `@[export]` on something that
    /// Lean compiles no code for, such as a theorem. A declaration marked `@[extern]` fails
    /// it too, unless the crate names the Rust function that runs for it under
    /// `[package.metadata.inlean.trusted]` in its `Cargo.toml`; see [Rust functions in a
    /// block][rust-functions] in the guide.
    ///
    /// The block must lex as Rust. Unicode operators, primes in names (`x'`), `//`, backslash,
    /// backtick and an odd number of apostrophes in a comment do not; pass such code as a raw
    /// string instead, `lean!(r#" ... "#)`, or keep it in a file and use [`lean_file!`].
    ///
    /// [rust-functions]: https://github.com/shergin/inlean/blob/main/docs/guide/rust-functions.md
    /// [`lean_file!`]: macro.lean_file.html
    lean, __lean_crate_lean => block;

    /// Like [`lean!`], for Lean code kept in a file: `lean_file!("src/proofs.lean")`.
    ///
    /// The path is relative to the directory of the crate's `Cargo.toml`. A file can be edited
    /// with Lean's own tooling, and is free of the lexical limits of [`lean!`].
    ///
    /// [`lean!`]: macro.lean.html
    lean_file, __lean_crate_lean_file => file;
}

/// Expands a block written in the macro's input, for code that names the runtime `runtime`.
fn block(input: TokenStream, runtime: &str) -> TokenStream {
    let token_key = token_key(input.clone());
    match source::from_macro_input(input) {
        Ok(source) => expand(&source, Some(&token_key), runtime),
        Err(reason) => match cached_by_tokens(&token_key, runtime) {
            Some(code) => code,
            // An editor's macro server does not give macros their source text. An empty
            // expansion there keeps the editor quiet; the compiler reports the real result.
            None if in_editor() => TokenStream::new(),
            None => compile_error(&reason, Span::call_site(), Span::call_site()),
        },
    }
}

/// Expands a block kept in the file the macro's input names.
fn file(input: TokenStream, runtime: &str) -> TokenStream {
    match source::from_file(input) {
        Ok((source, path)) => {
            let mut out = expand(&source, None, runtime);
            // Makes the compiler rebuild the crate when the file changes. An editor's macro
            // server does not expand the block again for it, and rust-analyzer cannot give a
            // type to what it puts in the place of `include_bytes!`.
            if !in_editor() {
                let tracking = format!("const _: &[u8] = ::core::include_bytes!({path:?});");
                out.extend(tracking.parse::<TokenStream>().expect("valid tokens"));
            }
            out
        }
        Err(reason) => compile_error(&reason, Span::call_site(), Span::call_site()),
    }
}

/// The `Cargo.toml` of the crate being compiled.
fn manifest_path() -> Option<std::path::PathBuf> {
    std::env::var_os("CARGO_MANIFEST_DIR").map(|dir| std::path::Path::new(&dir).join("Cargo.toml"))
}

/// The options of the crate being compiled, from its `Cargo.toml`.
fn crate_options() -> inlean_codegen::Options {
    let manifest = manifest_path().and_then(|path| std::fs::read_to_string(path).ok());
    inlean_codegen::Options::from_manifest(&manifest.unwrap_or_default())
}

fn in_editor() -> bool {
    std::env::var_os("RUST_ANALYZER_INTERNALS_DO_NOT_USE").is_some()
}

/// The tokens of a block as text that is the same whoever lexed the block: the compiler, or
/// an editor's macro server. `TokenStream::to_string` is not: the two put spaces and line
/// breaks between the same tokens differently, and an expansion that the compiler stored
/// under the one text was never found under the other.
fn token_key(stream: TokenStream) -> String {
    let mut key = String::new();
    write_token_key(stream, &mut key);
    key
}

/// Writes each token of `stream` and a space, except after a punctuation character that is
/// joined to the next one, as the `:` of `:=` is.
fn write_token_key(stream: TokenStream, key: &mut String) {
    for token in stream {
        match token {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                key.push_str(open);
                key.push(' ');
                write_token_key(group.stream(), key);
                key.push_str(close);
            }
            TokenTree::Punct(punct) => {
                key.push(punct.as_char());
                if punct.spacing() == Spacing::Joint {
                    continue;
                }
            }
            other => key.push_str(&other.to_string()),
        }
        key.push(' ');
    }
}

/// Where the expansion of a block with these tokens is kept. The expansion names the
/// runtime, so the same tokens have one for each path the runtime goes by.
fn by_tokens_path(token_key: &str, runtime: &str) -> Option<std::path::PathBuf> {
    let dir = inlean_codegen::lean::cache_dir().ok()?;
    let parts = [inlean_codegen::lean::LEAN_VERSION.as_bytes(), runtime.as_bytes(), token_key.as_bytes()];
    let digest = inlean_codegen::sha256::hex_digest_of_parts(&parts);
    Some(dir.join("by-tokens").join(format!("{digest}.rs")))
}

/// The last expansion of a block with these tokens, for when its text cannot be recovered.
fn cached_by_tokens(token_key: &str, runtime: &str) -> Option<TokenStream> {
    std::fs::read_to_string(by_tokens_path(token_key, runtime)?).ok()?.parse().ok()
}

fn expand(source: &Source, token_key: Option<&str>, runtime: &str) -> TokenStream {
    if in_editor() && !inlean_codegen::lean::is_cached(&source.text) {
        // Never start Lean from an editor's macro server: it expands on every keystroke.
        return token_key.and_then(|key| cached_by_tokens(key, runtime)).unwrap_or_default();
    }
    let digest = inlean_codegen::lean::key(&source.text);
    let module_name = format!("__inlean_{}", &digest[..16]);
    match inlean_codegen::expand(&source.text, &module_name, runtime, &crate_options()) {
        Ok(expansion) => {
            for warning in &expansion.warnings {
                eprintln!("warning: {}\n  --> {}", warning.message, source.location(warning));
            }
            if let Some(path) = token_key.and_then(|key| by_tokens_path(key, runtime)) {
                if let Some(dir) = path.parent() {
                    let _ = std::fs::create_dir_all(dir);
                }
                let _ = std::fs::write(path, &expansion.code);
            }
            // Read with `option_env!` so that the compiler expands the block again when the
            // variable that selects what to do with committed results changes.
            let mut code = format!("{}const _: ::core::option::Option<&str> = ::core::option_env!(\"INLEAN_VENDOR\");\n", expansion.code);
            // The options come from the manifest, and cargo does not rebuild a crate when
            // only its `[package.metadata]` changes. Including the file makes the compiler
            // depend on it, so that turning an option off checks the blocks again. That is
            // for the compiler: rust-analyzer cannot give a type to what it puts in the place
            // of `include_bytes!`.
            if let Some(path) = manifest_path().filter(|path| path.exists() && !in_editor()) {
                code.push_str(&format!("const _: &[u8] = ::core::include_bytes!({:?});\n", path.display().to_string()));
            }
            code.parse().unwrap_or_else(|e| {
                compile_error(&format!("inlean generated invalid Rust: {e}"), Span::call_site(), Span::call_site())
            })
        }
        Err(Failure::Rejected(diagnostics)) => {
            let mut out = TokenStream::new();
            for d in diagnostics.iter().filter(|d| d.severity == Severity::Error) {
                out.extend(diagnostic_error(source, d));
            }
            out
        }
        Err(Failure::Unavailable(reason)) => compile_error(&format!("inlean: {reason}"), Span::call_site(), Span::call_site()),
    }
}

fn diagnostic_error(source: &Source, d: &Diagnostic) -> TokenStream {
    let (start, end) = source.spans_of(d);
    let message = match source.spans {
        // The error can only be attached to the whole literal, so say where it is.
        Spans::Whole(_) if d.line != 0 => format!("{}\n  --> {}", d.message, source.location(d)),
        _ => d.message.clone(),
    };
    compile_error(&message, start, end)
}

/// `compile_error! { "message" }`, reported by the compiler from `start` to `end`.
fn compile_error(message: &str, start: Span, end: Span) -> TokenStream {
    let mut colon = Punct::new(':', Spacing::Joint);
    colon.set_span(start);
    let mut colon2 = Punct::new(':', Spacing::Alone);
    colon2.set_span(start);
    let mut bang = Punct::new('!', Spacing::Alone);
    bang.set_span(start);
    let mut body = Group::new(Delimiter::Brace, TokenTree::Literal(Literal::string(message)).into());
    body.set_span(end);
    [
        TokenTree::Punct(colon.clone()),
        TokenTree::Punct(colon2.clone()),
        TokenTree::Ident(Ident::new("core", start)),
        TokenTree::Punct(colon),
        TokenTree::Punct(colon2),
        TokenTree::Ident(Ident::new("compile_error", start)),
        TokenTree::Punct(bang),
        TokenTree::Group(body),
    ]
    .into_iter()
    .collect()
}
