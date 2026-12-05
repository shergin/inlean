//! Opaque types through `inlean_codegen::expand` with real Lean: the manifest table, the
//! generated code for opaque parameters, results and fields, and the rejections that need
//! options a test crate's `Cargo.toml` cannot vary.

use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

fn opaque(list: &[(&str, &str)]) -> Options {
    Options { opaque: pairs(list), ..Options::default() }
}

/// The generated code for `snippet`, which must be accepted.
fn code(snippet: &str, options: &Options) -> String {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// The messages for `snippet`, which must be rejected.
fn rejection(snippet: &str, options: &Options) -> Vec<String> {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => panic!("accepted:\n{}", expansion.code),
        Err(Failure::Rejected(diagnostics)) => diagnostics.into_iter().map(|d| d.message).collect(),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// `[package.metadata.inlean.opaque]`, in the TOML spellings the `types` table accepts, next to
/// that table and kept apart from it.
#[test]
fn the_manifest_table_is_read() {
    let read = |manifest: &str| Options::from_manifest(manifest).opaque;
    assert!(read("").is_empty());
    assert!(read("[package.metadata.inlean.types]\nUrl = \"crate::Url\"\n").is_empty());
    assert_eq!(
        read("[package.metadata.inlean.opaque]\n\"Url\" = \"crate::Url\"\nWide = '::other::Wide'\n"),
        pairs(&[("Url", "crate::Url"), ("Wide", "::other::Wide")])
    );
    // A dotted Lean name stays one key when quoted.
    assert_eq!(read("[package.metadata.inlean.opaque]\n\"Net.Url\" = \"crate::Url\"\n"), pairs(&[("Net.Url", "crate::Url")]));
    assert_eq!(read("[package.metadata.inlean]\nopaque.Url = \"crate::Url\"\n"), pairs(&[("Url", "crate::Url")]));
    assert_eq!(
        read("[package.metadata.inlean]\nopaque = { Url = \"crate::Url\", Wide = \"crate::Wide\" }\n"),
        pairs(&[("Url", "crate::Url"), ("Wide", "crate::Wide")])
    );
    let both = "\
[package.metadata.inlean]
trust-compiler = true
[package.metadata.inlean.types]
Token = \"crate::TokenPrimitive\"
[package.metadata.inlean.opaque]
Token = \"crate::Token\" # the value Lean carries
[dependencies]
Url = \"1\"
";
    let options = Options::from_manifest(both);
    assert!(options.trust_compiler);
    assert_eq!(options.types, pairs(&[("Token", "crate::TokenPrimitive")]));
    assert_eq!(options.opaque, pairs(&[("Token", "crate::Token")]));
}

/// A path that is not rooted, or not a plain path, is rejected before Lean runs.
#[test]
fn opaque_paths_are_checked() {
    for path in ["Url", "self::Url", "super::Url", "crate::Rc<Url>", "crate:: Url", "", "crate::Url;", "std::Url"] {
        let options = opaque(&[("Url", path)]);
        match expand("def x : Nat := 1", "m", RT, &options) {
            Err(Failure::Rejected(diagnostics)) => {
                let message = &diagnostics[0].message;
                assert!(message.contains(&format!("`{path}`")) && message.contains("the opaque type `Url`"), "{path}: {message}");
                assert!(message.contains("starting with `crate::` or `::`"), "{path}: {message}");
                assert!(message.contains("through a type alias"), "{path}: {message}");
            }
            Err(Failure::Unavailable(e)) => panic!("{path}: Lean was needed: {e}"),
            Ok(_) => panic!("{path} was accepted"),
        }
    }
}

const ROUTES: &str = r#"
opaque Url : Type

structure Route where
  url : Url
  weight : UInt32

@[export url_keep] def keep (u : Url) : Url := u
@[export url_twice] def twice (u : Url) : Url × Option Url := (u, some u)
@[export route_make] def makeRoute (u : Url) (w : UInt32) : Route := { url := u, weight := w }
@[export route_url] def routeUrl (r : Route) : Url := r.url
"#;

/// An opaque parameter is an `impl Pass` of the Rust type, the result is the Rust type, a
/// field has the Rust type, and the codec is `Opaque` of the Rust type.
#[test]
fn generated_code_for_parameters_results_and_fields() {
    let code = code(ROUTES, &opaque(&[("Url", "crate::Url")]));
    let has = |text: &str| assert!(code.contains(text), "no `{text}` in:\n{code}");
    has("pub fn url_keep(u: impl ::inlean_runtime::Pass<crate::Url>) -> crate::Url");
    has("pub fn url_twice(u: impl ::inlean_runtime::Pass<crate::Url>) -> (crate::Url, ::core::option::Option<crate::Url>)");
    has("pub fn route_make(u: impl ::inlean_runtime::Pass<crate::Url>, w: u32) -> Route");
    has("::inlean_runtime::codec::Opaque<crate::Url>");
    has("pub url: crate::Url");
    // Only the derives that a Rust type of the crate can be expected to have.
    let derive = code[..code.find("pub struct Route").expect("no Route")].rfind("#[derive(").unwrap();
    let derive = &code[derive..code[derive..].find(")]").unwrap() + derive];
    assert!(derive.contains("Clone") && derive.contains("Debug") && derive.contains("PartialEq"), "{derive}");
    assert!(!derive.contains("Eq,") && !derive.contains("Hash"), "{derive}");

    // The code compiles and behaves, with a type of the test's own for `crate::Url`.
    let program = format!(
        "#[derive(Clone, Debug, PartialEq)]\npub struct Url(pub String);\n{code}\nuse m::*;\n"
    );
    support::run(
        &program,
        r#"
        let live = ::inlean_runtime::live_objects();
        let a = Url("a".repeat(30));
        let p = a.0.as_ptr();
        let got = url_keep(a);
        assert_eq!(got.0.as_ptr(), p);
        let (x, y) = url_twice(&got);
        assert_eq!(Some(x), y);
        let r = route_make(got, 7);
        assert_eq!(r.url.0.as_ptr(), p);
        assert_eq!(route_url(&r), r.url);
        assert_eq!(route_url(r).0.as_ptr(), p);
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// An opaque type in a signature or a field needs a Rust type from `Cargo.toml`.
#[test]
fn an_opaque_type_with_no_rust_type_is_rejected() {
    for (snippet, place) in [
        ("opaque Url : Type\n@[export k] def k (u : Url) : Nat := 1", "takes `u : Url`"),
        ("opaque Url : Type\n@[export k] def k (n : Nat) : Option Url := none", "returns `Option Url`"),
        ("opaque Url : Type\nstructure R where\n  u : Url\n@[export k] def k (r : R) : Nat := 1", "has a field `u : Url`"),
    ] {
        let messages = rejection(snippet, &Options::default());
        assert!(
            messages.iter().any(|m| m.contains(place) && m.contains("`Url` is an opaque type with no Rust type; name one in Cargo.toml")),
            "{snippet}: {messages:#?}"
        );
    }
    // Named for another opaque type, it does not count for this one.
    let messages = rejection("opaque Url : Type\n@[export k] def k (u : Url) : Nat := 1", &opaque(&[("Uri", "crate::Url")]));
    assert!(messages.iter().any(|m| m.contains("`Url` is an opaque type with no Rust type")), "{messages:#?}");
}

/// A Rust type may only stand for a type Lean cannot look inside. A structure of the block
/// belongs under `foreign`, and a name the block does not declare `opaque` under neither.
#[test]
fn a_rust_type_for_a_type_that_is_not_opaque_is_rejected() {
    let not_declared = |name: &str| {
        format!(
            "a Rust value cannot stand for `{name}`, which Cargo.toml lists under `[package.metadata.inlean.opaque]`: \
             this block does not declare `{name}` as `opaque {name} : Type`"
        )
    };
    let structure = "structure Url where\n  text : String\n@[export k] def k (u : Url) : Url := u";
    let builtin = "@[export k] def k (n : Nat) : Nat := n";
    let definition = "def Url : Type := String\n@[export k] def k (u : Url) : Nat := 1";
    let cases = [
        (
            structure,
            "Url",
            "`Url` is listed under `[package.metadata.inlean.opaque]` in Cargo.toml and is not an opaque type: this block defines it. \
             To have a Rust value stand for a type with a definition, list it under `[package.metadata.inlean.foreign]`"
                .to_owned(),
        ),
        (builtin, "Nat", not_declared("Nat")),
        (definition, "Url", not_declared("Url")),
    ];
    for (snippet, name, expected) in cases {
        let messages = rejection(snippet, &opaque(&[(name, "crate::Thing")]));
        assert!(messages.iter().any(|m| m.contains(&expected)), "{snippet}: {messages:#?}");
    }
}

/// An opaque type with a parameter cannot cross: a Rust value for `Handle α` would need a Rust
/// type for every `α`.
#[test]
fn an_opaque_type_with_a_parameter_is_rejected() {
    let snippet = "opaque Handle (α : Type) : Type\n@[export k] def k (h : Handle Nat) : Handle Nat := h";
    let messages = rejection(snippet, &Options::default());
    assert!(messages.iter().any(|m| m.contains("takes `h : Handle Nat`, a type that cannot cross into Rust yet")), "{messages:#?}");
    // Naming a Rust type for it does not help: only `opaque Name : Type` counts as opaque.
    let messages = rejection(snippet, &opaque(&[("Handle", "crate::Handle")]));
    assert!(
        messages.iter().any(|m| m.contains(
            "a Rust value cannot stand for `Handle`, which Cargo.toml lists under `[package.metadata.inlean.opaque]`: \
             this block does not declare `Handle` as `opaque Handle : Type`"
        )),
        "{messages:#?}"
    );
}

/// Only a type declared in `Type` itself is opaque: a value of `opaque U : Type 1` is not
/// carried as a Rust value, with or without a table entry for it.
#[test]
fn an_opaque_type_in_a_higher_universe_is_not_opaque() {
    let snippet = "opaque U : Type 1\n@[export k] def k (u : U) : U := u";
    let messages = rejection(snippet, &Options::default());
    assert!(messages.iter().any(|m| m.contains("takes `u : U`, a type that cannot cross into Rust yet")), "{messages:#?}");
    let messages = rejection(snippet, &opaque(&[("U", "crate::U")]));
    let expected = "a Rust value cannot stand for `U`, which Cargo.toml lists under `[package.metadata.inlean.opaque]`: \
                    this block does not declare `U` as `opaque U : Type`";
    assert!(messages.iter().any(|m| m.contains(expected)), "{messages:#?}");
}

const NAMED_KEY: &str = "a map or set at the boundary has a key type that is or holds a type the crate names in \
                         Cargo.toml, which may not be `Eq` and `Hash`; convert it to an array of entries in Lean";

/// A map or set whose key is, or holds, a type the crate names in `Cargo.toml` is rejected for
/// that reason: nothing is known of the Rust type's `Eq` and `Hash`.
#[test]
fn a_map_key_of_a_type_the_crate_names_is_rejected() {
    // Lean needs `BEq` and `Hashable` for the key; these say nothing about the Rust type.
    let url = "import Std.Data.HashMap\nopaque Url : Type\n\
               instance : BEq Url := ⟨fun _ _ => true⟩\ninstance : Hashable Url := ⟨fun _ => 0⟩\n";
    let cases = [
        (format!("{url}@[export k] def k (m : Std.HashMap Url Nat) : Nat := m.size"), opaque(&[("Url", "crate::Url")])),
        (format!("{url}@[export k] def k (n : Nat) : Std.HashSet Url := {{}}"), opaque(&[("Url", "crate::Url")])),
        (
            format!(
                "{url}structure Key where\n  url : Url\n  port : UInt16\nderiving BEq, Hashable\n\
                 @[export k] def k (m : Std.HashMap Key Nat) : Nat := m.size"
            ),
            opaque(&[("Url", "crate::Url")]),
        ),
        (
            "import Std.Data.HashMap\n@[export k] def k (m : Std.HashMap Nat String) : Nat := m.size".to_owned(),
            Options { types: pairs(&[("Nat", "crate::BigPrimitive")]), ..Options::default() },
        ),
    ];
    for (snippet, options) in cases {
        let messages = rejection(&snippet, &options);
        assert!(messages.iter().any(|m| m.contains(NAMED_KEY)), "{snippet}: {messages:#?}");
        assert!(!messages.iter().any(|m| m.contains("float")), "{snippet}: {messages:#?}");
    }
}

/// A key that holds a float keeps its own reason, also next to an opaque parameter.
#[test]
fn a_float_map_key_keeps_its_reason() {
    // Lean has no `Hashable Float`; a structure holding one gives its own.
    let snippet = "import Std.Data.HashMap\nopaque Url : Type\n\
                   structure Reading where\n  sensor : String\n  value : Float\nderiving BEq\n\
                   instance : Hashable Reading := ⟨fun r => hash r.sensor⟩\n\
                   @[export k] def k (u : Url) (m : Std.HashMap Reading Nat) : Nat := m.size";
    let messages = rejection(snippet, &opaque(&[("Url", "crate::Url")]));
    let expected = "a map or set at the boundary has a key type that holds a float or a map, which Rust cannot hash; \
                    convert it to an array of entries in Lean";
    assert!(messages.iter().any(|m| m.contains(expected)), "{messages:#?}");
    assert!(!messages.iter().any(|m| m.contains("names in Cargo.toml")), "{messages:#?}");
}

/// The Rust type must be `Clone`: the compiler says so where the generated code needs it.
#[test]
fn a_rust_type_that_is_not_clone_does_not_compile() {
    let code = code("opaque Url : Type\n@[export url_keep] def keep (u : Url) : Url := u", &opaque(&[("Url", "crate::Url")]));
    let program = format!("pub struct Url(pub String);\n{code}\n");
    let errors = support::compile_errors(&program, "let _ = m::url_keep(Url(String::new()));");
    assert!(errors.contains("the trait bound `Url: Clone` is not satisfied"), "{errors}");
}
