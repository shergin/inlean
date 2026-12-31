//! The foreign level through `inlean_codegen::expand` with real Lean: declarations bound to
//! Rust functions (`trusted`), and structures and inductive types of the block that Rust values
//! stand for (`foreign`). The manifest tables, the generated shims, call sites and doc lines,
//! every rejection with its message, and the errors that only rustc gives.

use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

/// Options with these `foreign` and `trusted` tables.
fn options(foreign: &[(&str, &str)], trusted: &[(&str, &str)]) -> Options {
    Options { foreign: pairs(foreign), trusted: pairs(trusted), ..Options::default() }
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

/// Checks that some message for `snippet` contains every one of `parts`.
fn rejected_with(snippet: &str, options: &Options, parts: &[&str]) {
    let messages = rejection(snippet, options);
    assert!(messages.iter().any(|m| parts.iter().all(|p| m.contains(p))), "{snippet}\nexpected {parts:#?}\nin {messages:#?}");
}

/// `[package.metadata.inlean.trusted]` and `[package.metadata.inlean.foreign]`, in the TOML
/// spellings the other tables accept, kept apart from each other and from `types` and `opaque`.
#[test]
fn the_manifest_tables_are_read() {
    let trusted = |manifest: &str| Options::from_manifest(manifest).trusted;
    let foreign = |manifest: &str| Options::from_manifest(manifest).foreign;
    assert!(trusted("").is_empty());
    assert!(foreign("").is_empty());
    assert_eq!(
        trusted("[package.metadata.inlean.trusted]\n\"mulDiv\" = \"crate::mul_div\"\nscale = '::other::scale'\n"),
        pairs(&[("mulDiv", "crate::mul_div"), ("scale", "::other::scale")])
    );
    // A dotted Lean name stays one key when quoted.
    assert_eq!(
        trusted("[package.metadata.inlean.trusted]\n\"Counter.incr\" = \"crate::Counter::incr\"\n"),
        pairs(&[("Counter.incr", "crate::Counter::incr")])
    );
    assert_eq!(
        trusted("[package.metadata.inlean]\ntrusted.\"Counter.incr\" = \"crate::Counter::incr\"\n"),
        pairs(&[("Counter.incr", "crate::Counter::incr")])
    );
    assert_eq!(trusted("[package.metadata.inlean]\ntrusted.shout = \"crate::shout\"\n"), pairs(&[("shout", "crate::shout")]));
    assert_eq!(
        trusted("[package.metadata.inlean]\ntrusted = { shout = \"crate::shout\", \"Url.host\" = \"crate::host\" }\n"),
        pairs(&[("shout", "crate::shout"), ("Url.host", "crate::host")])
    );
    assert_eq!(foreign("[package.metadata.inlean.foreign]\n\"Counter\" = \"crate::Counter\"\n"), pairs(&[("Counter", "crate::Counter")]));
    assert_eq!(foreign("[package.metadata.inlean]\nforeign.Counter = \"crate::Counter\"\n"), pairs(&[("Counter", "crate::Counter")]));
    assert_eq!(
        foreign("[package.metadata.inlean]\nforeign = { Counter = \"crate::Counter\", \"Net.Shape\" = \"crate::Shape\" }\n"),
        pairs(&[("Counter", "crate::Counter"), ("Net.Shape", "crate::Shape")])
    );
    let all = "\
[package.metadata.inlean]
trust-compiler = true
[package.metadata.inlean.types]
Token = \"crate::TokenPrimitive\"
[package.metadata.inlean.opaque]
Token = \"crate::Token\"
[package.metadata.inlean.foreign]
Counter = \"crate::Counter\" # a structure of the block
[package.metadata.inlean.trusted]
\"Counter.incr\" = \"crate::Counter::incr\"
[dependencies]
shout = \"1\"
";
    let options = Options::from_manifest(all);
    assert!(options.trust_compiler);
    assert_eq!(options.types, pairs(&[("Token", "crate::TokenPrimitive")]));
    assert_eq!(options.opaque, pairs(&[("Token", "crate::Token")]));
    assert_eq!(options.foreign, pairs(&[("Counter", "crate::Counter")]));
    assert_eq!(options.trusted, pairs(&[("Counter.incr", "crate::Counter::incr")]));
}

/// A path that is not rooted is rejected before Lean runs, in either table.
#[test]
fn unrooted_paths_are_rejected() {
    for path in ["mul_div", "self::mul_div", "super::mul_div", "std::mul_div", ""] {
        match expand("def x : Nat := 1", "m", RT, &options(&[], &[("mulDiv", path)])) {
            Err(Failure::Rejected(diagnostics)) => assert_eq!(
                diagnostics[0].message,
                format!(
                    "Cargo.toml gives `{path}` as the Rust function trusted for `mulDiv`; \
                     write the path of the function, starting with `crate::` or `::`"
                )
            ),
            Err(Failure::Unavailable(e)) => panic!("{path}: Lean was needed: {e}"),
            Ok(_) => panic!("{path} was accepted"),
        }
    }
    for path in ["Counter", "self::Counter", "std::Counter"] {
        match expand("def x : Nat := 1", "m", RT, &options(&[("Counter", path)], &[])) {
            Err(Failure::Rejected(diagnostics)) => assert_eq!(
                diagnostics[0].message,
                format!(
                    "Cargo.toml gives `{path}` as the Rust type for the foreign type `Counter`; write the path of the type, \
                     starting with `crate::` or `::` (name a generic type such as `Arc<T>` through a type alias of the crate)"
                )
            ),
            Err(Failure::Unavailable(e)) => panic!("{path}: Lean was needed: {e}"),
            Ok(_) => panic!("{path} was accepted"),
        }
    }
}

const SHAPES: &str = r#"
structure Counter where
  n : Nat

/-- Only the model of `Counter` mentions it. -/
structure Hidden where
  k : Nat

structure Box where
  c : Counter
  h : Hidden

@[extern "a"] def addw (a b : UInt64) : UInt64 := a + b
@[extern "b"] def shout (s : @& String) (n : UInt8) : String := s
@[extern "c"] def rev (s : String) : String := s
@[extern "d"] def scale (x : UInt64) (k : @& Nat) (h : k ≠ 0) : UInt64 := x * k.toUInt64
@[extern "e"] def Counter.zero : Counter := ⟨0⟩
@[extern "f"] def Counter.value (c : @& Counter) : Nat := c.n
@[extern "g"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩

def helper (x : UInt64) : UInt64 := addw x 1
@[export k_direct] def kDirect (x : UInt64) : UInt64 := addw x x
@[export k_helper] def kHelper (x : UInt64) : UInt64 := helper x
@[export k_plain] def kPlain (x : UInt64) : UInt64 := x + 1
@[export k_text] def kText (s : String) : String := rev (shout s 2)
@[export k_scaled] def kScaled (x : UInt64) : UInt64 := scale x 3 (by decide)
@[export k_counter] def kCounter (c : Counter) : Nat := c.incr.value
@[export k_fresh] def kFresh (_u : UInt8) : Counter := Counter.zero.incr
"#;

fn shapes_options() -> Options {
    options(
        &[("Counter", "crate::Counter")],
        &[
            ("addw", "crate::addw"),
            ("shout", "crate::shout"),
            ("rev", "crate::rev"),
            ("scale", "crate::scale"),
            ("Counter.zero", "crate::Counter::zero"),
            ("Counter.value", "crate::Counter::value"),
            ("Counter.incr", "crate::Counter::incr"),
            // No export reaches it, and nothing declares it: it is ignored.
            ("unreached", "crate::does_not_exist"),
        ],
    )
}

/// The text of the shim of `decl`: from its doc line to the end of the function.
fn shim<'a>(code: &'a str, decl: &str) -> &'a str {
    let start = code.find(&format!("#[doc = \" `{decl}`, which runs")).unwrap_or_else(|| panic!("no shim for {decl} in:\n{code}"));
    let end = code[start..].find("\n}\n").unwrap() + start;
    &code[start..end]
}

/// The doc lines of the export `name`: those right above `pub fn name(`.
fn docs<'a>(code: &'a str, name: &str) -> Vec<&'a str> {
    let at = code.find(&format!("pub fn {name}(")).unwrap_or_else(|| panic!("no export {name} in:\n{code}"));
    code[..at].lines().rev().skip_while(|l| l.starts_with("#[allow")).take_while(|l| l.starts_with("#[doc")).collect()
}

const TRUSTED_ADDW: &str = "#[doc = \" Trusted, not checked: `crate::addw` runs for `addw`.\"]";

#[test]
fn the_shims_for_a_few_shapes() {
    let code = code(SHAPES, &shapes_options());
    // Scalars only: a safe function, which converts each argument and the result.
    let addw = shim(&code, "addw");
    assert!(addw.contains("fn m_l_addw(x_0: u64, x_1: u64) -> u64 {"), "{addw}");
    assert!(!addw.contains("unsafe fn") && !addw.contains("unsafe {"), "{addw}");
    assert!(addw.contains("let result = crate::addw("), "{addw}");
    assert!(addw.contains("#[doc(hidden)]"), "{addw}");
    // A lent string: lent from the object, which keeps its reference.
    let shout = shim(&code, "shout");
    assert!(shout.contains("unsafe fn m_l_shout(x_0: ::inlean_runtime::Obj, x_1: u8) -> ::inlean_runtime::Obj {"), "{shout}");
    assert!(shout.contains("::core::mem::ManuallyDrop::new(::inlean_runtime::Value::<::inlean_runtime::codec::String>::from_raw(x_0))"), "{shout}");
    assert!(shout.contains("<::inlean_runtime::codec::String as ::inlean_runtime::Codec>::lend(&l0, |a0| crate::shout(a0, "), "{shout}");
    // An owned object: taken with `from_lean`.
    let rev = shim(&code, "rev");
    assert!(rev.contains("let a0 = <::inlean_runtime::codec::String as ::inlean_runtime::Codec>::from_lean("), "{rev}");
    assert!(rev.contains("let result = crate::rev(a0);"), "{rev}");
    assert!(!rev.contains("ManuallyDrop"), "{rev}");
    // A proof parameter: absent, in the shim and in the call.
    let scale = shim(&code, "scale");
    assert!(scale.contains("unsafe fn m_l_scale(x_0: u64, x_1: ::inlean_runtime::Obj) -> u64 {"), "{scale}");
    assert!(scale.contains("|a1| crate::scale(") && scale.contains(", a1));"), "{scale}");
    // A held result: the type must be one Lean may keep for all threads.
    let zero = shim(&code, "Counter.zero");
    assert!(zero.contains("unsafe fn m_l_Counter_zero() -> ::inlean_runtime::Obj {"), "{zero}");
    assert!(zero.contains("::inlean_runtime::codec::returned_by_a_trusted_function::<crate::Counter>();"), "{zero}");
    assert!(zero.contains("<::inlean_runtime::codec::Opaque<crate::Counter> as ::inlean_runtime::Codec>::into_lean(result)"), "{zero}");
    // A lent held value: lent, not taken; the result is not held, so no assertion.
    let value = shim(&code, "Counter.value");
    assert!(value.contains("<::inlean_runtime::codec::Opaque<crate::Counter> as ::inlean_runtime::Codec>::lend(&l0, |a0| crate::Counter::value(a0))"), "{value}");
    assert!(!value.contains("returned_by_a_trusted_function"), "{value}");
    // A held value taken and one returned: changed inside its object.
    let incr = shim(&code, "Counter.incr");
    assert!(incr.contains("returned_by_a_trusted_function::<crate::Counter>()"), "{incr}");
    assert!(incr.contains("<::inlean_runtime::codec::Opaque<crate::Counter>>::update(v0, |a0| crate::Counter::incr(a0)).into_raw()"), "{incr}");
    // The code that calls a shim is in another module than the shim.
    for decl in ["addw", "shout", "Counter.zero", "Counter.incr"] {
        assert!(shim(&code, decl).contains("\n#[inline]\n"), "{decl}");
    }
}

/// Which argument a shim changes inside its object: the first one that Lean gives up and that has
/// the type of the result, where that is a type a Rust value stands for. Every other argument is
/// taken or lent as before, and a result without such an argument gets a new object.
#[test]
fn a_held_value_taken_and_returned_stays_in_its_object() {
    let snippet = r#"
structure Bag where
  n : Nat
@[extern "a"] def Bag.bump (b : Bag) (k : UInt64) : Bag := ⟨b.n + k.toNat⟩
@[extern "b"] def Bag.join (a b : Bag) : Bag := ⟨a.n + b.n⟩
@[extern "c"] def Bag.label (s : String) (b : Bag) : Bag := ⟨b.n + s.length⟩
@[extern "d"] def Bag.plus (a : @& Bag) (b : Bag) : Bag := ⟨a.n + b.n⟩
@[extern "e"] def Bag.copy (a : @& Bag) : Bag := a
@[extern "f"] def Bag.total (b : Bag) : Nat := b.n
@[extern "g"] def Bag.opt (b : Bag) : Option Bag := some b
@[export k_bump] def kBump (b : Bag) (k : UInt64) : Bag := (b.bump k).bump k
@[export k_kept] def kKept (b : Bag) (k : UInt64) : Bag × Bag := (b, b.bump k)
@[export k_join] def kJoin (a b : Bag) : Bag := a.join b
@[export k_twice] def kTwice (a : Bag) : Bag := a.join a
@[export k_label] def kLabel (s : String) (b : Bag) : Bag := Bag.label s b
@[export k_plus] def kPlus (a b : Bag) : Bag := a.plus b
@[export k_self] def kSelf (a : Bag) : Bag := a.plus a
@[export k_copy] def kCopy (a : Bag) : Bag := a.copy
@[export k_total] def kTotal (b : Bag) : Nat := b.total
@[export k_opt] def kOpt (b : Bag) : Option Bag := b.opt
"#;
    let trusted = [
        ("Bag.bump", "crate::bump"),
        ("Bag.join", "crate::join"),
        ("Bag.label", "crate::label"),
        ("Bag.plus", "crate::plus"),
        ("Bag.copy", "crate::copy"),
        ("Bag.total", "crate::total"),
        ("Bag.opt", "crate::opt"),
    ];
    let code = code(snippet, &options(&[("Bag", "crate::Bag")], &trusted));
    const TAKE: &str = "<::inlean_runtime::codec::Opaque<crate::Bag> as ::inlean_runtime::Codec>::from_lean(";
    const UPDATE: &str = "<::inlean_runtime::codec::Opaque<crate::Bag>>::update(";
    assert!(shim(&code, "Bag.bump").contains(&format!("{UPDATE}v0, |a0| crate::bump(a0, ")));
    // The first of two, whether or not it is the first argument. The other one is taken.
    let join = shim(&code, "Bag.join");
    assert!(join.contains(&format!("{UPDATE}v0, |a0| crate::join(a0, a1)).into_raw()")) && join.contains(&format!("let a1 = {TAKE}")), "{join}");
    let label = shim(&code, "Bag.label");
    assert!(label.contains(&format!("{UPDATE}v1, |a1| crate::label(a0, a1)).into_raw()")), "{label}");
    // One that is lent is not the function's to change.
    let plus = shim(&code, "Bag.plus");
    assert!(plus.contains(&format!("{UPDATE}v1, |a1| <::inlean_runtime::codec::Opaque<crate::Bag> as ::inlean_runtime::Codec>::lend(&l0, ")), "{plus}");
    for decl in ["Bag.copy", "Bag.total", "Bag.opt"] {
        let other = shim(&code, decl);
        assert!(!other.contains("update(") && other.contains("let result = "), "{other}");
    }
    let program = format!(
        r#"
        use std::cell::Cell;
        use std::sync::atomic::{{AtomicBool, Ordering}};
        thread_local! {{ static COUNTS: Cell<(usize, usize)> = const {{ Cell::new((0, 0)) }}; }}
        /// A number that counts the clones and drops.
        #[derive(Debug, PartialEq)]
        pub struct Bag(pub u64);
        impl Clone for Bag {{
            fn clone(&self) -> Bag {{
                COUNTS.with(|c| c.set((c.get().0 + 1, c.get().1)));
                Bag(self.0)
            }}
        }}
        impl Drop for Bag {{
            fn drop(&mut self) {{
                COUNTS.with(|c| c.set((c.get().0, c.get().1 + 1)));
            }}
        }}
        static BOOM: AtomicBool = AtomicBool::new(false);
        pub fn bump(mut b: Bag, k: u64) -> Bag {{ assert!(!BOOM.load(Ordering::Relaxed), "boom"); b.0 += k; b }}
        pub fn join(mut a: Bag, b: Bag) -> Bag {{ a.0 += b.0; a }}
        pub fn label(s: String, mut b: Bag) -> Bag {{ b.0 += s.len() as u64; b }}
        pub fn plus(a: &Bag, mut b: Bag) -> Bag {{ b.0 += a.0; b }}
        pub fn copy(a: &Bag) -> Bag {{ a.clone() }}
        pub fn total(b: Bag) -> inlean_runtime::Nat {{ b.0.into() }}
        pub fn opt(b: Bag) -> Option<Bag> {{ Some(b) }}
        /// What `f` gives, with the clones and drops it made, after checking that it leaves no Lean object.
        fn counted<T>(f: impl FnOnce() -> T) -> (T, (usize, usize)) {{
            let (live, before) = (inlean_runtime::live_objects(), COUNTS.with(Cell::get));
            let out = f();
            assert_eq!(inlean_runtime::live_objects(), live);
            let after = COUNTS.with(Cell::get);
            (out, (after.0 - before.0, after.1 - before.1))
        }}
        {code}"#
    );
    support::run(
        &program,
        r#"
        let bag = Bag(5);
        // Given up, a value goes through every change without a clone.
        assert_eq!(counted(|| k_bump(Bag(5), 2)), (Bag(9), (0, 0)));
        assert_eq!(counted(|| k_join(Bag(5), Bag(7))), (Bag(12), (0, 1)));
        assert_eq!(counted(|| k_label("abc", Bag(5))), (Bag(8), (0, 0)));
        assert_eq!(counted(|| k_plus(Bag(5), Bag(7))), (Bag(12), (0, 1)));
        assert_eq!(counted(|| k_total(Bag(5))), (5u8.into(), (0, 1)));
        assert_eq!(counted(|| k_opt(Bag(5))), (Some(Bag(5)), (0, 0)));
        // Lent, it is cloned for the first change only, and the caller's is as it was.
        assert_eq!(counted(|| k_bump(&bag, 2)), (Bag(9), (1, 0)));
        assert_eq!(counted(|| k_copy(&bag)), (Bag(5), (1, 0)));
        assert_eq!(bag, Bag(5));
        // Lean keeps the old value, or passes one value as both arguments: the change is on a copy.
        assert_eq!(counted(|| k_kept(Bag(5), 2)), ((Bag(5), Bag(7)), (1, 0)));
        assert_eq!(counted(|| k_twice(Bag(5))), (Bag(10), (1, 1)));
        assert_eq!(counted(|| k_self(Bag(5))), (Bag(10), (1, 1)));
        // A function that panics has dropped the value, and its object is freed.
        BOOM.store(true, Ordering::Relaxed);
        let ((), counts) = counted(|| {
            let payload = std::panic::catch_unwind(|| k_bump(Bag(5), 2)).expect_err("no panic");
            assert_eq!(payload.downcast_ref::<&str>(), Some(&"boom"));
        });
        assert_eq!(counts, (0, 1));
        "#,
    );
}

#[test]
fn call_sites_and_doc_lines() {
    let code = code(SHAPES, &shapes_options());
    assert!(code.contains("super::m_l_addw(x_1, x_1)"), "{code}");
    assert!(code.contains("super::m_l_shout(") && code.contains("super::m_l_rev("), "{code}");
    // The export that calls the declaration, and the one that reaches it through a helper.
    assert_eq!(docs(&code, "k_direct"), [TRUSTED_ADDW, "#[doc = \"\"]", "#[doc = \" Lean: `kDirect (x : UInt64) : UInt64`\"]"]);
    assert_eq!(docs(&code, "k_helper"), [TRUSTED_ADDW, "#[doc = \"\"]", "#[doc = \" Lean: `kHelper (x : UInt64) : UInt64`\"]"]);
    // None for an export that reaches no bound declaration.
    assert_eq!(docs(&code, "k_plain"), ["#[doc = \" Lean: `kPlain (x : UInt64) : UInt64`\"]"]);
    // One line per declaration, by Lean name.
    let text = docs(&code, "k_text");
    assert!(text.contains(&"#[doc = \" Trusted, not checked: `crate::rev` runs for `rev`.\"]"), "{text:#?}");
    assert!(text.contains(&"#[doc = \" Trusted, not checked: `crate::shout` runs for `shout`.\"]"), "{text:#?}");
    assert_eq!(text.len(), 4, "{text:#?}");
    // Through a closed term Lean keeps.
    let fresh = docs(&code, "k_fresh");
    assert!(fresh.contains(&"#[doc = \" Trusted, not checked: `crate::Counter::zero` runs for `Counter.zero`.\"]"), "{fresh:#?}");
    assert!(fresh.contains(&"#[doc = \" Trusted, not checked: `crate::Counter::incr` runs for `Counter.incr`.\"]"), "{fresh:#?}");
    // The export's own signature uses the crate's type.
    assert!(code.contains("pub fn k_counter(c: impl ::inlean_runtime::Pass<crate::Counter>) -> ::inlean_runtime::Nat"), "{code}");
    // The entry no export reaches leaves no trace.
    assert!(!code.contains("does_not_exist"), "{code}");
}

/// No Rust definition for a foreign type, nor for a type only its model mentions. A type that
/// only bound declarations' signatures reach gets one.
#[test]
fn no_rust_definition_for_a_foreign_type() {
    let shapes = code(SHAPES, &shapes_options());
    for name in ["Counter", "Hidden", "Box"] {
        assert!(!shapes.contains(&format!("pub struct {name}")), "{name}:\n{shapes}");
    }
    let snippet = "structure P where\n  x : UInt32\n  y : String\n\
                   @[extern \"p\"] def P.make (x : UInt32) : P := ⟨x, \"\"⟩\n\
                   @[export k] def k (x : UInt32) : UInt32 := (P.make x).x";
    let generated = code(snippet, &options(&[], &[("P.make", "crate::make")]));
    assert!(generated.contains("pub struct P {"), "{generated}");
}

/// The code compiles against the runtime and runs with Rust functions of the test's own.
#[test]
fn the_generated_code_runs() {
    let code = code(SHAPES, &shapes_options());
    let program = format!(
        r#"
pub fn addw(a: u64, b: u64) -> u64 {{ a.wrapping_add(b) }}
pub fn shout(s: &str, n: u8) -> String {{ s.to_ascii_uppercase().repeat(n as usize) }}
pub fn rev(s: String) -> String {{ s.chars().rev().collect() }}
pub fn scale(x: u64, k: &::inlean_runtime::Nat) -> u64 {{ x.wrapping_mul(u64::try_from(k).unwrap()) }}
#[derive(Clone, Debug, PartialEq)]
pub struct Counter(pub u64);
impl Counter {{
    pub fn zero() -> Counter {{ Counter(0) }}
    pub fn value(&self) -> ::inlean_runtime::Nat {{ ::inlean_runtime::Nat::from(self.0 as u128) }}
    pub fn incr(self) -> Counter {{ Counter(self.0.checked_add(1).expect("overflow")) }}
}}
{code}
"#
    );
    support::run(
        &program,
        r#"
        assert_eq!(k_direct(21), 42);
        assert_eq!(k_helper(41), 42);
        assert_eq!(k_text("ab"), "BABA");
        assert_eq!(k_scaled(14), 42);
        assert_eq!(k_counter(Counter(41)), ::inlean_runtime::Nat::from(42u8));
        assert_eq!(k_fresh(0), Counter(1));
        let live = ::inlean_runtime::live_objects();
        assert_eq!(k_text("xy"), "YXYX");
        assert_eq!(k_counter(&Counter(1)), ::inlean_runtime::Nat::from(2u8));
        assert_eq!(k_fresh(0), Counter(1));
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// Errors that only rustc gives: a Rust function whose signature does not match, a held type
/// returned by a bound declaration that is not `Sync`, a held type that is not `Clone`.
#[test]
fn errors_that_rustc_gives() {
    let url = "opaque UrlPointed : NonemptyType\ndef Url : Type := UrlPointed.type\ninstance : Nonempty Url := UrlPointed.property\n\
               @[extern \"p\"] opaque Url.parse (s : @& String) : Url\n\
               @[extern \"h\"] opaque Url.host (u : @& Url) : String\n\
               @[export host_of] def hostOf (s : String) : String := (Url.parse s).host";
    let options = Options {
        opaque: pairs(&[("Url", "crate::Url")]),
        trusted: pairs(&[("Url.parse", "crate::parse"), ("Url.host", "crate::host")]),
        ..Options::default()
    };
    let generated = code(url, &options);
    let parse = "pub fn parse(s: &str) -> Url { Url(s.to_owned()) }\n";
    let main = "let _ = host_of(\"x\");";

    // `host` takes the value it is lent, not a reference.
    let program = format!("#[derive(Clone)]\npub struct Url(String);\n{parse}pub fn host(u: Url) -> String {{ u.0 }}\n{generated}");
    let errors = support::compile_errors(&program, main);
    assert!(errors.contains("expected `Url`, found `&Url`"), "{errors}");

    // Not `Sync`: Lean may keep a value of it for every thread.
    let program = format!(
        "#[derive(Clone)]\npub struct Url(String, std::rc::Rc<()>);\n\
         pub fn parse(s: &str) -> Url {{ Url(s.to_owned(), Default::default()) }}\n\
         pub fn host(u: &Url) -> String {{ u.0.clone() }}\n{generated}"
    );
    let errors = support::compile_errors(&program, main);
    assert!(errors.contains("`Rc<()>` cannot be shared between threads safely"), "{errors}");
    assert!(errors.contains("required for `Url` to implement `KeptByLeanForAllThreads`"), "{errors}");
    assert!(errors.contains("required by a bound in `returned_by_a_trusted_function`"), "{errors}");

    // Not `Clone`.
    let program = format!("pub struct Url(String);\n{parse}pub fn host(u: &Url) -> String {{ u.0.clone() }}\n{generated}");
    let errors = support::compile_errors(&program, main);
    assert!(errors.contains("the trait bound `Url: Clone` is not satisfied"), "{errors}");
}

const COUNTER: &str = "structure Counter where\n  n : Nat\n\
                       @[extern \"v\"] def Counter.value (c : @& Counter) : Nat := c.n\n\
                       @[extern \"z\"] def Counter.zero : Counter := ⟨0⟩\n";

fn counter_options() -> Options {
    options(&[("Counter", "crate::Counter")], &[("Counter.value", "crate::value"), ("Counter.zero", "crate::zero")])
}

const LOOKS: &str = "; a Rust value stands for a `Counter`, so only a declaration bound to a Rust function \
                     (`@[extern]`, listed under `[package.metadata.inlean.trusted]` in Cargo.toml) may build one or take one apart";

/// Compiled code may not build a value of a foreign type or take one apart, directly or
/// through a helper, a used derived instance or a specialised library function.
#[test]
fn looking_inside_a_foreign_type_is_rejected() {
    let direct = [
        "@[export peeked] def peeked (c : Counter) : Nat := c.n",
        "@[export peeked] def peeked (n : Nat) : Counter := ⟨n⟩",
        "@[export peeked] def peeked (c : Counter) : Nat := match c with | ⟨n⟩ => n + 1",
    ];
    for export in direct {
        rejected_with(&format!("{COUNTER}{export}"), &counter_options(), &[&format!("`peeked` looks inside `Counter`{LOOKS}")]);
    }
    // Lean inlines a small helper; one it does not inline is named.
    rejected_with(
        &format!("{COUNTER}@[noinline] def peek (c : Counter) : Nat := c.n\n@[export peeked] def peeked (c : Counter) : Nat := peek c + 1"),
        &counter_options(),
        &[&format!("`peeked` looks inside `Counter`, in `peek`{LOOKS}")],
    );
    // A derived instance that is used.
    let derived = "structure Counter where\n  n : Nat\nderiving BEq\n\
                   @[extern \"v\"] def Counter.value (c : @& Counter) : Nat := c.n\n\
                   @[export same] def same (a b : Counter) : Bool := a == b";
    rejected_with(derived, &counter_options(), &["`same` looks inside `Counter`, in `", LOOKS]);
    // A derived instance that is not used is no problem.
    let unused = "structure Counter where\n  n : Nat\nderiving BEq, Repr\n\
                  @[extern \"v\"] def Counter.value (c : @& Counter) : Nat := c.n\n\
                  @[export value] def value (c : Counter) : Nat := c.value";
    code(unused, &counter_options());
    // A specialised library function.
    rejected_with(
        &format!("{COUNTER}@[export ns] def ns (cs : Array Counter) : Array Nat := cs.map (·.n)"),
        &counter_options(),
        &["`ns` looks inside `Counter`, in `", LOOKS],
    );
}

const SHAPE: &str = "inductive Shape where\n  | circle (r : Nat)\n  | square (s : Nat)\n\
                     @[extern \"c\"] def Shape.mkCircle (r : Nat) : Shape := .circle r\n";

const LOOKS_SHAPE: &str = "; a Rust value stands for a `Shape`, so only a declaration bound to a Rust function \
                           (`@[extern]`, listed under `[package.metadata.inlean.trusted]` in Cargo.toml) may build one or take one apart";

/// `ctorIdx` reads the tag of the object, which holds a Rust value; on a structure it is the
/// constant 0.
#[test]
fn the_constructor_index_of_a_foreign_type() {
    let shape = options(&[("Shape", "crate::Shape")], &[("Shape.mkCircle", "crate::circle")]);
    rejected_with(
        &format!("{SHAPE}@[export shape_idx] def shapeIdx (s : Shape) : Nat := s.ctorIdx"),
        &shape,
        &[&format!("`shapeIdx` looks inside `Shape`{LOOKS_SHAPE}")],
    );
    rejected_with(
        &format!("{SHAPE}@[export shape_idxs] def shapeIdxs (ss : List Shape) : List Nat := ss.map Shape.ctorIdx"),
        &shape,
        &["`shapeIdxs` looks inside `Shape`, in `", LOOKS_SHAPE],
    );
    code(&format!("{COUNTER}@[export idx] def idx (c : Counter) : Nat := c.ctorIdx"), &counter_options());
}

/// Code in the type's namespace that only calls bound declarations is accepted in the forms
/// Lean compiles differently.
#[test]
fn clean_code_in_every_form_is_accepted() {
    let snippet = format!(
        "{COUNTER}@[extern \"i\"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩\n\
         @[inline] def Counter.twice (c : Counter) : Counter := c.incr.incr\n\
         abbrev Counter.thrice (c : Counter) : Counter := c.twice.incr\n\
         @[macro_inline] def Counter.again (c : Counter) : Counter := c.incr\n\
         def Counter.times : Nat → Counter → Counter\n  | 0, c => c\n  | n + 1, c => (Counter.times n c).incr\n\
         instance : ToString Counter := ⟨fun c => toString c.value⟩\n\
         instance : Inhabited Counter := ⟨Counter.zero⟩\n\
         @[export all] def all (c : Counter) (k : Nat) : String := toString (Counter.times k c.thrice.again)\n\
         @[export first] def first (cs : Array Counter) : Counter := cs[0]!"
    );
    let options = options(
        &[("Counter", "crate::Counter")],
        &[("Counter.value", "crate::value"), ("Counter.zero", "crate::zero"), ("Counter.incr", "crate::incr")],
    );
    let code = code(&snippet, &options);
    assert!(code.contains("pub fn all("), "{code}");
}

/// A model that mentions a map with function values never crosses, so no codec is made for
/// that map; a map that an export's signature does reach still gets its codec.
#[test]
fn a_map_only_a_model_mentions_gets_no_codec() {
    let snippet = "import Std.Data.HashMap\n\
                   structure Registry where\n  entries : Std.HashMap String (UInt64 → UInt64)\n  names : List String\n\
                   @[extern \"e\"] def Registry.empty : Registry := ⟨{}, []⟩\n\
                   @[extern \"c\"] def Registry.count (r : @& Registry) : Nat := r.names.length\n\
                   @[export count] def count (_u : UInt8) : Nat := Registry.empty.count\n\
                   @[export sizes] def sizes (m : Std.HashMap String Nat) : Nat := m.size";
    let options = options(&[("Registry", "crate::Registry")], &[("Registry.empty", "crate::empty"), ("Registry.count", "crate::count")]);
    let code = code(snippet, &options);
    let codecs = code.matches("impl ::inlean_runtime::Codec for").count();
    assert_eq!(codecs, 1, "one codec, for `Std.HashMap String Nat`:\n{code}");
    assert!(code.contains("::std::collections::HashMap<::std::string::String, ::inlean_runtime::Nat>"), "{code}");
    assert!(!code.contains("UInt64 → UInt64") && !code.contains("fn(u64)"), "{code}");
}

/// An instance that looks inside a foreign type is fine where only models use it.
#[test]
fn an_instance_only_models_use_is_accepted() {
    let snippet = "import Std.Data.HashMap\n\
                   structure Key where\n  id : Nat\n\
                   instance : BEq Key := ⟨fun a b => a.id == b.id⟩\n\
                   instance : Hashable Key := ⟨fun k => hash k.id⟩\n\
                   structure Index where\n  counts : Std.HashMap Key Nat\n\
                   @[extern \"k\"] def Key.new (id : UInt64) : Key := ⟨id.toNat⟩\n\
                   @[extern \"e\"] def Index.empty : Index := ⟨{}⟩\n\
                   @[extern \"b\"] def Index.bump (i : Index) (k : @& Key) : Index := ⟨i.counts.insert k (i.counts.getD k 0 + 1)⟩\n\
                   @[extern \"g\"] def Index.get (i : @& Index) (k : @& Key) : Nat := i.counts.getD k 0\n\
                   @[export count] def count (ids : Array UInt64) (id : UInt64) : Nat :=\n  \
                   (ids.foldl (fun i k => i.bump (Key.new k)) Index.empty).get (Key.new id)";
    let foreign = [("Key", "crate::Key"), ("Index", "crate::Index")];
    let trusted = [("Key.new", "crate::key"), ("Index.empty", "crate::empty"), ("Index.bump", "crate::bump"), ("Index.get", "crate::get")];
    code(snippet, &options(&foreign, &trusted));
    // The export that does use the instance is rejected.
    let used = format!("{snippet}\n@[export same] def same (a b : UInt64) : Bool := Key.new a == Key.new b");
    rejected_with(&used, &options(&foreign, &trusted), &["`same` looks inside `Key`"]);
}

/// A constant of an opaque type made with the `NonemptyType` idiom: the signature reported for
/// it names the type, not what it unfolds to.
#[test]
fn a_constant_of_a_nonempty_type() {
    let snippet = "opaque SharedPointed : NonemptyType\ndef Shared : Type := SharedPointed.type\n\
                   instance : Nonempty Shared := SharedPointed.property\n\
                   @[extern \"make\"] opaque Shared.make : Shared\n\
                   @[export made] def made : Shared := Shared.make";
    let options = Options {
        opaque: pairs(&[("Shared", "crate::Shared")]),
        trusted: pairs(&[("Shared.make", "crate::make")]),
        ..Options::default()
    };
    let code = code(snippet, &options);
    assert!(code.contains("pub fn made() -> crate::Shared"), "{code}");
    assert!(code.contains("#[doc = \" Lean: `made : Shared`\"]"), "{code}");
    assert!(code.contains("returned_by_a_trusted_function::<crate::Shared>()"), "{code}");
}

/// What a foreign type must be, and which table each kind of type belongs in.
#[test]
fn foreign_types_that_are_rejected() {
    let fails = |snippet: &str, foreign: &[(&str, &str)], opaque: &[(&str, &str)], expected: &str| {
        let options = Options { foreign: pairs(foreign), opaque: pairs(opaque), ..Options::default() };
        rejected_with(snippet, &options, &[expected]);
    };
    fails(
        "structure Box (α : Type) where\n  v : α\n@[export k] def k (b : Box Nat) : Nat := 0",
        &[("Box", "crate::Box")],
        &[],
        "a Rust value cannot stand for `Box`, which Cargo.toml lists under `[package.metadata.inlean.foreign]`: `Box` takes parameters",
    );
    let scalar = |name: &str, def: &str, passed: &str| {
        fails(
            &format!("{def}\n@[export k] def k (x : {name}) : Nat := 0"),
            &[(name, "crate::Thing")],
            &[],
            &format!(
                "a Rust value cannot stand for `{name}`, which Cargo.toml lists under `[package.metadata.inlean.foreign]`: \
                 Lean passes a `{name}` as `{passed}`, not as an object"
            ),
        );
    };
    scalar("Meter", "structure Meter where\n  v : Float", "float");
    scalar("Color", "inductive Color where\n  | red\n  | green", "u8");
    let messages = rejection(
        "structure Token where\n  u : Unit\n@[export k] def k (x : Token) : Nat := 0",
        &options(&[("Token", "crate::Token")], &[]),
    );
    assert!(messages.iter().any(|m| m.contains("Lean passes a `Token` as `") && m.contains("not as an object")), "{messages:#?}");
    fails(
        "@[export k] def k (n : Nat) : Nat := n",
        &[("Nat", "crate::Thing")],
        &[],
        "a Rust value cannot stand for `Nat`, which Cargo.toml lists under `[package.metadata.inlean.foreign]`: \
         this block does not define `Nat` as a structure or an inductive type",
    );
    fails(
        "structure Counter where\n  n : Nat\n@[export k] def k (c : Counter) : Nat := 0",
        &[],
        &[("Counter", "crate::Counter")],
        "`Counter` is listed under `[package.metadata.inlean.opaque]` in Cargo.toml and is not an opaque type: this block defines it. \
         To have a Rust value stand for a type with a definition, list it under `[package.metadata.inlean.foreign]`",
    );
    fails(
        "opaque Url : Type\n@[export k] def k (u : Url) : Nat := 0",
        &[("Url", "crate::Url")],
        &[],
        "`Url` is listed under `[package.metadata.inlean.foreign]` in Cargo.toml, which is for types with a definition; \
         `Url` is declared `opaque` and belongs under `[package.metadata.inlean.opaque]`",
    );
    fails(
        "@[export k] def k (n : Nat) : Nat := n",
        &[],
        &[("Nat", "crate::Thing")],
        "a Rust value cannot stand for `Nat`, which Cargo.toml lists under `[package.metadata.inlean.opaque]`: \
         this block does not declare `Nat` as `opaque Nat : Type`",
    );
    // An opaque type with no Rust type keeps its message.
    fails(
        "opaque Url : Type\n@[export k] def k (u : Url) : Nat := 0",
        &[],
        &[],
        "`Url` is an opaque type with no Rust type; name one in Cargo.toml, as `\"Url\" = \"crate::...\"` under `[package.metadata.inlean.opaque]`",
    );
}

/// What is wrong with a bound declaration itself.
#[test]
fn bound_declarations_that_are_rejected() {
    // `@[extern]` and not listed.
    rejected_with(
        "@[extern \"s\"] def shout (s : String) : String := s\n@[export loud] def loud (s : String) : String := shout s",
        &Options::default(),
        &["`shout` is `@[extern]`: there is no Lean code to translate. To have a Rust function run in its place, \
           name the function in Cargo.toml, as `\"shout\" = \"crate::...\"` under `[package.metadata.inlean.trusted]`; \
           nothing then checks that it computes what `shout` says"],
    );
    // Listed and not `@[extern]`.
    rejected_with(
        "@[noinline] def quote (x : UInt64) : UInt64 := x\n@[export q] def q (x : UInt64) : UInt64 := quote x + 1",
        &options(&[], &[("quote", "crate::quote")]),
        &["`q` reaches `quote`, which is listed under `[package.metadata.inlean.trusted]` in Cargo.toml, \
           but it is not `@[extern]` in this block, so no Rust function would run for it"],
    );
    // A declaration generic in a type is accepted, and the Rust function is generic in it too;
    // `functions.rs` holds what is rejected around one.
    let generic = code(
        "@[extern \"i\"] def ident {α : Type} (a : α) : α := a\n@[export k] def k (n : Nat) : Nat := ident n",
        &options(&[], &[("ident", "crate::ident")]),
    );
    assert!(generic.contains("crate::ident(a1)"), "{generic}");
    // Listed, and reached by no export: ignored, as is an entry for a name no block declares.
    let snippet = "def quote (x : UInt64) : UInt64 := x\n@[extern \"s\"] def shout (s : String) : String := s\n\
                   @[export k] def k (x : UInt64) : UInt64 := x + 1";
    let code = code(snippet, &options(&[], &[("quote", "crate::quote"), ("shout", "crate::shout"), ("nowhere", "crate::nowhere")]));
    assert!(!code.contains("crate::quote") && !code.contains("crate::nowhere"), "{code}");
}

/// The rest of the policy holds with a `trusted` table, and an entry in it excuses nothing.
#[test]
fn the_policy_still_holds_with_trusted_functions() {
    let cases = [
        (
            "def fastImpl (x : UInt32) : UInt32 := x + 2\n@[implemented_by fastImpl] def slow (x : UInt32) : UInt32 := x + 1\n\
             @[export call_slow] def callSlow (x : UInt32) : UInt32 := slow x",
            "slow",
            "`slow` is `@[implemented_by fastImpl]`: what would run is not what the proofs are about",
        ),
        ("@[export peek] unsafe def peek (x : UInt64) : UInt64 := x + 1", "peek", "`peek` is `unsafe`"),
        (
            "axiom everything_is_zero (x : UInt8) : x = 0\n@[export id8] def id8 (x : UInt8) : UInt8 := x\n\
             theorem id8_zero (x : UInt8) : id8 x = 0 := everything_is_zero (id8 x)",
            "everything_is_zero",
            "`id8_zero` depends on the axiom `everything_is_zero`",
        ),
        (
            "@[export double] def double (x : UInt8) : UInt8 := 2 * x\n\
             theorem double_mono (a b : UInt8) (h : a <= b) : double a <= double b := by\n  sorry",
            "double_mono",
            "`double_mono` depends on `sorry`",
        ),
    ];
    for (snippet, name, expected) in cases {
        let with_others = format!("{snippet}\n@[extern \"w\"] def addw (a b : UInt64) : UInt64 := a + b\n@[export w] def w (a : UInt64) : UInt64 := addw a a");
        rejected_with(&with_others, &options(&[], &[("addw", "crate::addw")]), &[expected]);
        // Naming the declaration in the table does not excuse it.
        rejected_with(snippet, &options(&[], &[(name, "crate::anything")]), &[expected]);
    }
}

/// A bound declaration with no parameters that returns an object is a constant: its shim runs
/// the Rust function once and keeps the value. One that returns a scalar, and one with a
/// parameter, are plain calls.
#[test]
fn a_parameterless_bound_declaration_is_kept() {
    let snippet = "structure Counter where\n  n : Nat\n\
                   @[extern \"z\"] def Counter.zero : Counter := ⟨0⟩\n\
                   @[extern \"o\"] def Counter.of (n : @& Nat) : Counter := ⟨n⟩\n\
                   @[extern \"v\"] def Counter.value (c : @& Counter) : Nat := c.n\n\
                   @[extern \"l\"] def limit : UInt64 := 1000\n\
                   @[export k] def k (n : Nat) (x : UInt64) : Nat := Counter.zero.value + (Counter.of n).value + (limit + x).toNat";
    let options = options(
        &[("Counter", "crate::Counter")],
        &[("Counter.zero", "crate::zero"), ("Counter.of", "crate::of"), ("Counter.value", "crate::value"), ("limit", "crate::limit")],
    );
    let code = code(snippet, &options);
    let zero = shim(&code, "Counter.zero");
    assert!(zero.contains("static VALUE: ::inlean_runtime::Constant"), "{zero}");
    assert!(zero.contains("VALUE.get(init)"), "{zero}");
    for plain in [shim(&code, "limit"), shim(&code, "Counter.of")] {
        assert!(!plain.contains("static VALUE") && !plain.contains("VALUE.get(init)"), "{plain}");
    }
}

const MAPS: &str = "import Std.Data.HashMap\nimport Std.Data.HashSet\n\
                    structure Row where\n  entries : Std.HashMap Nat String\n  n : Nat\n";

/// Why a Rust function cannot return a value that is or holds the map or set `held`.
fn cannot_return(held: &str) -> String {
    format!(
        "a Rust function cannot return into Lean a value that is or holds a `{held}`, which is rebuilt from its entries \
         each time it crosses and may come back as another Lean value; return the entries as an array, in an order its \
         model states, such as sorted by key, and build it from them in Lean"
    )
}

/// What a bound declaration returns becomes a Lean value in the middle of a computation, and
/// Lean's code takes it for the one its model gives. A map or a set of Lean's library is rebuilt
/// on the way, so it may be another one.
#[test]
fn a_bound_declaration_that_returns_a_map_is_rejected() {
    let cases = [
        ("Std.HashMap Nat String", "Std.HashMap"),
        ("Std.HashSet Nat", "Std.HashSet"),
        ("Row", "Std.HashMap"),
        ("Array (Std.HashMap Nat String)", "Std.HashMap"),
        ("Option (Std.HashSet Nat)", "Std.HashSet"),
        ("Nat × Std.HashMap Nat String", "Std.HashMap"),
        ("Except String Row", "Std.HashMap"),
        ("Std.HashMap Nat (Std.HashSet Nat)", "Std.HashMap"),
    ];
    let options = options(&[], &[("keep", "crate::keep"), ("made", "crate::made")]);
    for (ty, held) in cases {
        let snippet = format!("{MAPS}@[extern \"keep\"] def keep (x : {ty}) : {ty} := x\n@[export k] def k (x : {ty}) : {ty} := keep x");
        let messages = rejection(&snippet, &options);
        let expected = format!("`k` reaches `keep`, which returns `{ty}`, but {}", cannot_return(held));
        assert!(messages.contains(&expected), "expected {expected:?}\nin {messages:#?}");
        // Without parameters: made once and kept, and as little the value the model gives.
        let snippet = format!(
            "{MAPS}instance : Inhabited Row := ⟨⟨{{}}, 0⟩⟩\n@[extern \"made\"] def made : {ty} := default\n\
             @[export k] def k (_n : Nat) : {ty} := made"
        );
        let messages = rejection(&snippet, &options);
        let expected = format!("`k` reaches `made`, which returns `{ty}`, but {}", cannot_return(held));
        assert!(messages.contains(&expected), "expected {expected:?}\nin {messages:#?}");
    }
}

/// A map or a set that a bound declaration takes, given up or lent, alone or in a structure, goes
/// to Rust only. A foreign type is held as the Rust value, so one whose model holds a map can be
/// returned.
#[test]
fn a_bound_declaration_can_take_a_map() {
    let snippet = format!(
        "{MAPS}structure Index where\n  entries : Std.HashMap Nat String\n\
         @[extern \"index\"] def Index.of (m : @& Std.HashMap Nat String) : Index := ⟨m⟩\n\
         @[extern \"get\"] def Index.get (i : @& Index) (k : @& Nat) : String := i.entries.getD k \"\"\n\
         @[extern \"taken\"] def taken (m : Std.HashMap Nat String) : Nat := m.size\n\
         @[extern \"lent\"] def lent (s : @& Std.HashSet Nat) : Nat := s.size\n\
         @[extern \"row\"] def row (r : @& Row) : Nat := r.entries.size + r.n\n\
         @[export k_taken] def kTaken (m : Std.HashMap Nat String) : Nat := taken (m.insert 1 \"one\")\n\
         @[export k_lent] def kLent (s : Std.HashSet Nat) : Nat := lent s + lent (s.insert 7)\n\
         @[export k_row] def kRow (r : Row) : Nat := row r\n\
         @[export k_index] def kIndex (m : Std.HashMap Nat String) (k : Nat) : String := (Index.of m).get k"
    );
    let options = options(
        &[("Index", "crate::Index")],
        &[("Index.of", "crate::Index::of"), ("Index.get", "crate::Index::get"), ("taken", "crate::taken"), ("lent", "crate::lent"), ("row", "crate::row")],
    );
    let code = code(&snippet, &options);
    let program = format!(
        r#"
use ::inlean_runtime::Nat;
use ::std::collections::{{HashMap, HashSet}};
#[derive(Clone)]
pub struct Index(HashMap<Nat, String>);
impl Index {{
    pub fn of(m: &HashMap<Nat, String>) -> Index {{ Index(m.clone()) }}
    pub fn get(&self, k: &Nat) -> String {{ self.0.get(k).cloned().unwrap_or_default() }}
}}
pub fn taken(m: HashMap<Nat, String>) -> Nat {{ Nat::from(m.len() as u64) }}
pub fn lent(s: &HashSet<Nat>) -> Nat {{ Nat::from(s.len() as u64) }}
pub fn row(r: &Row) -> Nat {{ Nat::from(r.entries.len() as u64 + u64::try_from(&r.n).unwrap()) }}
{code}
"#
    );
    support::run(
        &program,
        r#"
        let map = || [0u32, 8, 16].into_iter().map(|k| (Nat::from(k), k.to_string())).collect::<HashMap<_, _>>();
        let round = || {
            assert_eq!(k_taken(map()), Nat::from(4u8));
            assert_eq!(k_lent(map().into_keys().collect::<HashSet<_>>()), Nat::from(7u8));
            assert_eq!(k_row(Row { entries: map(), n: Nat::from(5u8) }), Nat::from(8u8));
            assert_eq!(k_index(&map(), 8u8), "8");
            assert_eq!(k_index(&map(), 9u8), "");
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}
