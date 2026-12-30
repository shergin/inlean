//! Functions as arguments of declarations bound to Rust, through `inlean_codegen::expand` with
//! real Lean: the closure a shim makes for a Lean function, declarations generic in a type,
//! that the generated code compiles and runs with Rust functions of the test's own, what rustc
//! keeps a Rust function from doing with what it is given, and every rejection with its
//! message.

use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

fn trusted(list: &[(&str, &str)]) -> Options {
    Options { trusted: pairs(list), ..Options::default() }
}

/// The generated code for `snippet`, which must be accepted.
fn code(snippet: &str, options: &Options) -> String {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// Checks that some message for `snippet` is exactly `expected`, at line `line`.
fn rejected_exactly(snippet: &str, options: &Options, line: u32, expected: &str) {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => panic!("accepted:\n{snippet}\n---\n{}", expansion.code),
        Err(Failure::Rejected(diagnostics)) => assert!(
            diagnostics.iter().any(|d| d.line == line && d.message == expected),
            "{snippet}\nexpected at line {line}: {expected:?}\nin {:#?}",
            diagnostics.iter().map(|d| (d.line, &d.message)).collect::<Vec<_>>()
        ),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// The text of the shim of `decl`: from its doc line to the end of the function.
fn shim<'a>(code: &'a str, decl: &str) -> &'a str {
    let start = code.find(&format!("#[doc = \" `{decl}`, which runs")).unwrap_or_else(|| panic!("no shim for {decl} in:\n{code}"));
    let end = code[start..].find("\n}\n").unwrap() + start;
    &code[start..end]
}

const SUPPORTED: &str = "the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, BitVec of 8, 16, 32 or a \
                         multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, \
                         Std.HashSet, opaque and foreign types that Cargo.toml gives a Rust type, the collections of `import \
                         Inlean`, and Array, List, Option, Except and pairs of these";

/// Bound declarations that take functions of several shapes, and some generic in a type.
const SHAPES: &str = r#"
structure Point where
  x : UInt64
  y : String

@[extern "twice"] def twice (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[extern "count"] def count (p : @& (String → Bool)) (xs : @& Array String) : Nat := (xs.filter p).size
@[extern "join"] def join (f : String → Nat → String) (s : String) (n : Nat) : String := f s n
@[extern "attempt"] def attempt (f : Nat → Except String Nat) (n : Nat) : Option Nat :=
  match f n with
  | .ok m => some m
  | .error _ => none
@[extern "halve"] def halve (f : Float → Float) (x : Float) : Float := f x / 2
@[extern "move"] def move (f : Point → Point) (p : Point) : Point := f p
@[extern "iterate"] def iterate {β : Type} (f : β → Nat → β) (init : β) (n : Nat) : β :=
  (List.range n).foldl f init
@[extern "same"] def same {α : Type} (a : @& α) : α := a
@[extern "swap"] def swap {α β : Type} (p : α × β) : β × α := (p.2, p.1)
@[extern "wrap"] def wrap {α : Type} (a : α) : Option (Array α) := some #[a, a]

@[export k_twice] def kTwice (x k : UInt64) : UInt64 := twice (· + k) x
@[export k_count] def kCount (xs : Array String) (n : Nat) : Nat := count (·.length == n) xs
@[export k_join] def kJoin (s : String) (n : Nat) : String := join (fun s n => s ++ toString n) s n
@[export k_attempt] def kAttempt (n limit : Nat) : Option Nat :=
  attempt (fun m => if m < limit then .ok (m * 2) else .error s!"{m}") n
@[export k_halve] def kHalve (x : Float) : Float := halve (· + 1) x
@[export k_move] def kMove (p : Point) (d : UInt64) : Point := move (fun q => { q with x := q.x + d, y := q.y ++ "'" }) p
@[export k_iterate] def kIterate (n : Nat) (sep : String) : String := iterate (fun s i => s ++ sep ++ toString i) "" n
@[export k_iterate_nat] def kIterateNat (n : Nat) : Nat := iterate (fun acc i => acc * 1000000007 + i) 1 n
@[export k_iterate_point] def kIterateNat_point (n : Nat) : Point := iterate (fun p i => { p with x := p.x + i.toUInt64 }) ⟨0, "p"⟩ n
@[export k_same] def kSame (s : String) : String := same s
@[export k_swap] def kSwap (n : UInt64) (s : String) : String × UInt64 := swap (n, s)
@[export k_wrap] def kWrap (s : String) : Option (Array String) := wrap s
"#;

fn shapes_options() -> Options {
    trusted(&[
        ("twice", "crate::twice"),
        ("count", "crate::count"),
        ("join", "crate::join"),
        ("attempt", "crate::attempt"),
        ("halve", "crate::halve"),
        ("move", "crate::move_point"),
        ("iterate", "crate::iterate"),
        ("same", "crate::same"),
        ("swap", "crate::swap"),
        ("wrap", "crate::wrap"),
    ])
}

/// A function Lean gives up is released after the call; one it lends stays Lean's. The Rust
/// function gets a closure that takes each argument by reference, except one of a type the
/// declaration is generic in, which is the Lean value and moves. A declaration generic in a
/// type has a lifetime for the values of it.
#[test]
fn the_shims_of_functions() {
    let code = code(SHAPES, &shapes_options());
    let twice = shim(&code, "twice");
    assert!(twice.contains("unsafe fn m_l_twice(x_0: ::inlean_runtime::Obj, x_1: u64) -> u64 {"), "{twice}");
    assert!(twice.contains("let f0 = ::inlean_runtime::Function::from_raw(x_0);"), "{twice}");
    assert!(twice.contains("crate::twice(|p0: &u64| -> u64 {"), "{twice}");
    assert!(twice.contains("f0.call(&[<::inlean_runtime::codec::UInt64 as ::inlean_runtime::Codec>::to_lean(p0).into_object()])"), "{twice}");
    let count = shim(&code, "count");
    assert!(count.contains("let f0 = ::core::mem::ManuallyDrop::new(::inlean_runtime::Function::from_raw(x_0));"), "{count}");
    assert!(count.contains("|p0: &::std::string::String| -> bool {"), "{count}");
    let join = shim(&code, "join");
    assert!(join.contains("|p0: &::std::string::String, p1: &::inlean_runtime::Nat| -> ::std::string::String {"), "{join}");
    let attempt = shim(&code, "attempt");
    assert!(attempt.contains("-> ::core::result::Result<::inlean_runtime::Nat, ::std::string::String> {"), "{attempt}");
    let iterate = shim(&code, "iterate");
    assert!(iterate.contains("unsafe fn m_l_iterate<'a>("), "{iterate}");
    assert!(
        iterate.contains("|p0: ::inlean_runtime::Generic<'a, 0>, p1: &::inlean_runtime::Nat| -> ::inlean_runtime::Generic<'a, 0> {"),
        "{iterate}"
    );
    assert!(iterate.contains("p0.into_raw()"), "{iterate}");
    // No parameter for the type: Lean passes nothing for it.
    assert!(!iterate.contains("x_0"), "{iterate}");
    let swap = shim(&code, "swap");
    assert!(swap.contains("::inlean_runtime::codec::Prod<::inlean_runtime::codec::Generic<'a, 1>, ::inlean_runtime::codec::Generic<'a, 0>>"), "{swap}");
    let same = shim(&code, "same");
    assert!(same.contains("::inlean_runtime::codec::Generic<'a, 0> as ::inlean_runtime::Codec>::lend(&l1, |a1| crate::same(a1))"), "{same}");
    // A declaration with no type parameter has no lifetime.
    assert!(!shim(&code, "count").contains("<'a>"), "{code}");
}

const RUST: &str = r#"
use ::inlean_runtime::{Generic, Nat};
pub fn twice(mut f: impl FnMut(&u64) -> u64, x: u64) -> u64 { let y = f(&x); f(&y) }
pub fn count(mut p: impl FnMut(&String) -> bool, xs: &Vec<String>) -> Nat { Nat::from(xs.iter().filter(|x| p(x)).count() as u64) }
pub fn join(mut f: impl FnMut(&String, &Nat) -> String, s: String, n: Nat) -> String { f(&s, &n) }
pub fn attempt(mut f: impl FnMut(&Nat) -> Result<Nat, String>, n: Nat) -> Option<Nat> { f(&n).ok() }
pub fn halve(f: impl Fn(&f64) -> f64, x: f64) -> f64 { f(&x) / 2.0 }
pub fn move_point(mut f: impl FnMut(&Point) -> Point, p: Point) -> Point { f(&p) }
pub fn iterate<B>(mut f: impl FnMut(B, &Nat) -> B, init: B, n: Nat) -> B {
    let n = u64::try_from(&n).expect("small");
    (0..n).fold(init, |acc, i| f(acc, &Nat::from(i)))
}
pub fn same<A: Clone>(a: &A) -> A { a.clone() }
pub fn swap<A, B>(p: (A, B)) -> (B, A) { (p.1, p.0) }
pub fn wrap<A: Clone>(a: A) -> Option<Vec<A>> { Some(vec![a.clone(), a]) }
"#;

/// The code compiles against the runtime and runs: a function called no times, once, twice and
/// many times, one that captures arguments of the export, results of several types, and generic
/// declarations at a string, a big number and a structure. Nothing is left behind.
#[test]
fn the_generated_code_runs() {
    let code = code(SHAPES, &shapes_options());
    let program = format!("{RUST}\n{code}");
    support::run(
        &program,
        r#"
        use ::inlean_runtime::Nat;
        let round = || {
        assert_eq!(k_twice(1, 20), 41);
        assert_eq!(k_twice(u64::MAX, 1), 1);
        let words: Vec<String> = ["a", "bb", "cc", "ddd", "日本"].iter().map(|s| s.to_string()).collect();
        assert_eq!(k_count(words.clone(), 2u8), Nat::from(3u8));
        assert_eq!(k_count(Vec::<String>::new(), 2u8), Nat::from(0u8));
        assert_eq!(k_join("x", Nat::from(u128::MAX)), "x340282366920938463463374607431768211455");
        assert_eq!(k_attempt(5u8, 10u8), Some(Nat::from(10u8)));
        assert_eq!(k_attempt(15u8, 10u8), None);
        assert_eq!(k_halve(3.0), 2.0);
        assert_eq!(k_move(Point { x: 1, y: "p".into() }, 4), Point { x: 5, y: "p'".into() });
        assert_eq!(k_iterate(0u8, ","), "");
        assert_eq!(k_iterate(3u8, ","), ",0,1,2");
        let expected = (0..1000u64).fold(String::new(), |s, i| format!("{s};{i}"));
        assert_eq!(k_iterate(1000u16, ";"), expected);
        let p = 1_000_000_007u128;
        assert_eq!(k_iterate_nat(3u8), Nat::from(((p + 0) * p + 1) * p + 2));
        assert_eq!(k_iterate_point(4u8), Point { x: 6, y: "p".into() });
        assert_eq!(k_same("same"), "same");
        assert_eq!(k_swap(7, "s"), ("s".to_owned(), 7));
        assert_eq!(k_wrap("w"), Some(vec!["w".to_owned(), "w".to_owned()]));
        };
        // The first round makes the constants that the block's closures are.
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// What a Rust function cannot do with what it is given: keep the closure past the call, send
/// it to another thread, or keep a value of a type the declaration is generic in.
#[test]
fn what_a_rust_function_cannot_keep() {
    let snippet = "@[extern \"f\"] def f (g : Nat → Nat) (n : Nat) : Nat := g n\n\
                   @[extern \"h\"] def h {β : Type} (b : β) : β := b\n\
                   @[export k] def k (n : Nat) : Nat := f (· + n) n + h n";
    let generated = code(snippet, &trusted(&[("f", "crate::f"), ("h", "crate::h")]));
    let h = "pub fn h<B>(b: B) -> B { b }\n";
    let main = "let _ = k(1u8);";
    let f_spawns = "pub fn f(mut g: impl FnMut(&Nat) -> Nat, n: Nat) -> Nat { \
                    std::thread::scope(|s| s.spawn(move || g(&n)).join().unwrap()) }\n";
    let errors = support::compile_errors(&format!("use ::inlean_runtime::Nat;\n{f_spawns}{h}{generated}"), main);
    assert!(errors.contains("cannot be sent between threads safely") || errors.contains("cannot be shared between threads safely"), "{errors}");
    let f_keeps = "pub fn f(g: impl FnMut(&Nat) -> Nat + 'static, n: Nat) -> Nat { \
                   let mut g: Box<dyn FnMut(&Nat) -> Nat> = Box::new(g); g(&n) }\n";
    let errors = support::compile_errors(&format!("use ::inlean_runtime::Nat;\n{f_keeps}{h}{generated}"), main);
    assert!(errors.contains("closure may outlive the current function, but it borrows `f0`"), "{errors}");
    let f = "pub fn f(mut g: impl FnMut(&Nat) -> Nat, n: Nat) -> Nat { g(&n) }\n";
    let h_keeps = "pub fn h<B: 'static>(b: B) -> B { b }\n";
    let errors = support::compile_errors(&format!("use ::inlean_runtime::Nat;\n{f}{h_keeps}{generated}"), main);
    assert!(errors.contains("argument requires that `'a` must outlive `'static`"), "{errors}");
    let h_sends = "pub fn h<B: Send>(b: B) -> B { b }\n";
    let errors = support::compile_errors(&format!("use ::inlean_runtime::Nat;\n{f}{h_sends}{generated}"), main);
    assert!(errors.contains("cannot be sent between threads safely"), "{errors}");
}

/// Two type parameters are two Rust types: a Rust function that takes them as one type does
/// not compile. Here `pick` returns its second argument, a `UInt64`, where Lean expects the
/// first, a `String`.
#[test]
fn two_type_parameters_are_two_rust_types() {
    let snippet = "@[extern \"pick\"] def pick {α β : Type} (a : α) (b : β) : α := a\n\
                   @[export k] def k (s : String) (n : UInt64) : String := pick s n";
    let generated = code(snippet, &trusted(&[("pick", "crate::pick")]));
    let program = format!("pub fn pick<A>(_a: A, b: A) -> A {{ b }}\n{generated}");
    let errors = support::compile_errors(&program, "assert_eq!(k(\"hello\", 7), \"hello\");");
    assert!(errors.contains("mismatched types"), "{errors}");
    // rustc names the two types, with their path or without it (Rust 1.88 prints
    // `inlean_runtime::Generic<'_, 0>`, later releases `Generic<'_, 0>`).
    assert!(errors.contains("Generic<'_, 0>`"), "{errors}");
    assert!(errors.contains("Generic<'_, 1>`"), "{errors}");
}

/// A Rust value that a callback receives goes into Lean, which can keep it in a constant that
/// every thread reads, as it can keep a value a trusted function returns. So its type must be
/// `Sync` too, and rustc's notes say why. Here `c` is such a constant, and `Tok` holds an `Rc`;
/// with an `Arc` it compiles and runs.
#[test]
fn what_a_callback_receives_must_be_sync() {
    let snippet = "opaque Tok : Type\n\
                   @[extern \"f\"] def f {β : Type} (g : β → Tok → β) (b : β) : β := b\n\
                   def c : Option Tok := f (fun _ t => some t) none\n\
                   @[export k] def k (n : Nat) : Nat := if c.isSome then n else n + 1";
    let options = Options { trusted: pairs(&[("f", "crate::f")]), opaque: pairs(&[("Tok", "crate::Tok")]), ..Options::default() };
    let generated = code(snippet, &options);
    let f = shim(&generated, "f");
    assert!(f.contains("    ::inlean_runtime::codec::given_to_a_lean_function::<crate::Tok>();"), "{f}");
    assert!(!f.contains("returned_by_a_trusted_function"), "{f}");
    let rust = |holder: &str| {
        format!(
            "#[derive(Clone)]\npub struct Tok(std::{holder}<u8>);\n\
             pub fn f<B>(mut g: impl FnMut(B, &Tok) -> B, b: B) -> B {{ g(b, &Tok(std::{holder}::new(1))) }}\n{generated}"
        )
    };
    let errors = support::compile_errors(&rust("rc::Rc"), "let _ = k(1u8);");
    assert!(errors.contains("Rc<u8>` cannot be shared between threads safely"), "{errors}");
    assert!(errors.contains("required for `Tok` to implement `KeptByLeanForAllThreads`"), "{errors}");
    assert!(errors.contains("required by a bound in `given_to_a_lean_function`"), "{errors}");
    support::run(&rust("sync::Arc"), "assert_eq!(k(1u8), ::inlean_runtime::Nat::from(1u8));");
}

/// What is wrong with a function a bound declaration takes, or with a type it is generic in.
#[test]
fn functions_that_are_rejected() {
    let options = trusted(&[("f", "crate::f")]);
    let reaches = |what: &str| format!("`k` reaches `f`, which {what}");
    let cases = [
        (
            "@[extern \"f\"] def f (g : (Nat → Nat) → Nat) : Nat := g id\n@[export k] def k (n : Nat) : Nat := f (fun h => h n)",
            2,
            reaches(&format!("takes `g : (Nat → Nat) → Nat`, a function over a type that cannot cross into Rust yet (supported: {SUPPORTED})")),
        ),
        (
            "@[extern \"f\"] def f (g : Fin 3 → Nat) : Nat := g 0\n@[export k] def k (n : Nat) : Nat := f (fun _ => n)",
            2,
            reaches(&format!("takes `g : Fin 3 → Nat`, a function over a type that cannot cross into Rust yet (supported: {SUPPORTED})")),
        ),
        (
            "@[extern \"f\"] def f (g : Nat → True → Nat) : Nat := g 1 trivial\n@[export k] def k (n : Nat) : Nat := f (fun m _ => m + n)",
            2,
            reaches(&format!("takes `g : Nat → True → Nat`, a function over a type that cannot cross into Rust yet (supported: {SUPPORTED})")),
        ),
        (
            "@[extern \"f\"] def f (g : Nat → IO Unit) : Nat := 0\n@[export k] def k (n : Nat) : Nat := f (fun _ => pure ())",
            2,
            reaches(&format!("takes `g : Nat → IO Unit`, a function that returns a type that cannot cross into Rust yet (supported: {SUPPORTED})")),
        ),
        (
            "@[extern \"f\"] def f (g : (n : Nat) → Fin (n+1)) : Nat := (g 3).val\n@[export k] def k (n : Nat) : Nat := f (fun m => ⟨0, by omega⟩)",
            2,
            reaches("takes `g : (n : Nat) → Fin (n + 1)`, a function whose type depends on its argument, which has no Rust type"),
        ),
        (
            "@[extern \"f\"] def f (g : {γ : Type} → γ → γ) : Nat := g 1\n@[export k] def k (n : Nat) : Nat := f (fun x => x)",
            2,
            reaches("takes `g : {γ : Type} → γ → γ`, a function whose type depends on its argument, which has no Rust type"),
        ),
        (
            "def Pred := Nat → Bool\n@[extern \"f\"] def f (g : Pred) : Bool := g 1\n@[export k] def k (n : Nat) : Bool := f (fun m => m == n)",
            3,
            reaches(&format!("takes `g : Pred`, a type that cannot cross into Rust yet (supported: {SUPPORTED})")),
        ),
        (
            "@[extern \"f\"] def f {α : Type} [Inhabited α] (a : α) : α := a\n@[export k] def k (n : UInt64) : UInt64 := f n",
            2,
            reaches(&format!("takes `inst : Inhabited α`, a type that cannot cross into Rust yet (supported: {SUPPORTED})")),
        ),
    ];
    for (snippet, line, expected) in cases {
        rejected_exactly(snippet, &options, line, &expected);
    }
    // An exported function still takes no function: a Rust caller has no Lean function to pass.
    rejected_exactly(
        "@[export k] def k (g : Nat → Nat) : Nat := g 1",
        &Options::default(),
        1,
        &format!("`k` takes `g : Nat → Nat`, a type that cannot cross into Rust yet (supported: {SUPPORTED})"),
    );
}

/// A collection of a type the declaration is generic in has no Rust type, wherever it is.
#[test]
fn a_type_parameter_inside_a_collection_is_rejected() {
    let options = trusted(&[("f", "crate::f")]);
    let reason = "a `Vec` of a type the declaration is generic in has no Rust type; \
                  a declaration bound to Rust takes a collection at the types it was instantiated at";
    let prefix = "import Inlean\nopen Inlean\ninstantiate Vec UInt64\n";
    let cases = [
        (
            "@[extern \"f\"] def f {α : Type} (v : @& Vec α) : Nat := v.items.size\n@[export k] def k (v : Vec UInt64) : Nat := f v",
            format!("`k` reaches `f`, which takes `v : Inlean.Vec α`, but {reason}"),
        ),
        (
            "@[extern \"f\"] def f {α : Type} (a : α) : Vec α := ⟨#[a]⟩\n@[export k] def k (n : UInt64) : Vec UInt64 := f n",
            format!("`k` reaches `f`, which returns `Inlean.Vec α`, but {reason}"),
        ),
        (
            "@[extern \"f\"] def f {α : Type} (g : Vec α → Nat) (a : α) : Nat := g ⟨#[a]⟩\n\
             @[export k] def k (n : UInt64) : Nat := f (fun v => v.size) n",
            format!("`k` reaches `f`, which takes `g : Inlean.Vec α → Nat`, a function whose argument cannot cross: {reason}"),
        ),
        (
            "@[extern \"f\"] def f {α : Type} (g : α → Vec α) (a : α) : Nat := (g a).items.size\n\
             @[export k] def k (n : UInt64) : Nat := f (fun x => ({} : Vec UInt64).push x) n",
            format!("`k` reaches `f`, which takes `g : α → Inlean.Vec α`, a function whose result cannot cross: {reason}"),
        ),
    ];
    for (snippet, expected) in cases {
        rejected_exactly(&format!("{prefix}{snippet}"), &options, 5, &expected);
    }
    // A model function of the library at a type the declaration is generic in, likewise.
    rejected_exactly(
        &format!("{prefix}@[extern \"Inlean.Vec.Model.ofArray\"] def mk {{α : Type}} (a : Array α) : Vec α := Inlean.Vec.Model.ofArray a\n\
                  @[export k] def k (n : UInt64) : Vec UInt64 := mk #[n]"),
        &Options::default(),
        5,
        &format!("`k` reaches `mk`, which returns `Inlean.Vec α`, but {reason}"),
    );
}

/// A type parameter written out, one of any universe, and one that may be a proposition: Lean
/// passes nothing for any of them, and the value is the Lean object.
#[test]
fn type_parameters_of_every_kind() {
    let snippet = "universe u\n\
                   @[extern \"f\"] def f (α : Type) (a : α) : α := a\n\
                   @[extern \"g\"] def g {α : Type u} (a : α) : α := a\n\
                   @[extern \"h\"] def h {α : Sort u} (a : α) : α := a\n\
                   @[export k] def k (n : UInt64) (s : String) : UInt64 × String := (f UInt64 n, g (h s))";
    let generated = code(snippet, &trusted(&[("f", "crate::f"), ("g", "crate::f"), ("h", "crate::f")]));
    for decl in ["f", "g", "h"] {
        assert!(shim(&generated, decl).contains("<'a>"), "{generated}");
    }
    support::run(
        &format!("pub fn f<A>(a: A) -> A {{ a }}\n{generated}"),
        r#"
        let live = ::inlean_runtime::live_objects();
        assert_eq!(k(u64::MAX, "s"), (u64::MAX, "s".to_owned()));
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// Two and three type parameters, each its own Rust type: bare, in a pair, in an `Option` and
/// an `Array`, and as the argument and the result of a function.
#[test]
fn several_type_parameters() {
    let snippet = "@[extern \"pair\"] def pair {α β : Type} (a : α) (b : β) : α × β := (a, b)\n\
                   @[extern \"apply\"] def apply {α β : Type} (f : α → β) (a : α) : β := f a\n\
                   @[extern \"second\"] def second {α β : Type} (_a : α) (b : Option β) : Option β := b\n\
                   @[extern \"collect\"] def collect {α β γ : Type} (f : α → β → γ) (a : α) (bs : Array β) : Array γ := bs.map (f a)\n\
                   @[export k_pair] def kPair (s : String) (n : UInt64) : String × UInt64 := pair s n\n\
                   @[export k_apply] def kApply (n : Nat) : String := apply (fun m => toString (m + 1)) n\n\
                   @[export k_second] def kSecond (n : UInt64) (s : Option String) : Option String := second n s\n\
                   @[export k_collect] def kCollect (sep : String) (ns : Array Nat) : Array String :=\n  \
                   collect (fun s n => s ++ toString n) sep ns";
    let options = trusted(&[("pair", "crate::pair"), ("apply", "crate::apply"), ("second", "crate::second"), ("collect", "crate::collect")]);
    let generated = code(snippet, &options);
    let collect = shim(&generated, "collect");
    assert!(
        collect.contains(
            "|p0: ::inlean_runtime::Generic<'a, 0>, p1: ::inlean_runtime::Generic<'a, 1>| -> ::inlean_runtime::Generic<'a, 2> {"
        ),
        "{collect}"
    );
    let rust = "pub fn pair<A, B>(a: A, b: B) -> (A, B) { (a, b) }\n\
                pub fn apply<A, B>(f: impl FnOnce(A) -> B, a: A) -> B { f(a) }\n\
                pub fn second<A, B>(_a: A, b: Option<B>) -> Option<B> { b }\n\
                pub fn collect<A: Clone, B, C>(mut f: impl FnMut(A, B) -> C, a: A, bs: Vec<B>) -> Vec<C> {\n\
                    bs.into_iter().map(|b| f(a.clone(), b)).collect()\n}\n";
    support::run(
        &format!("{rust}{generated}"),
        r##"
        use ::inlean_runtime::Nat;
        let round = || {
            assert_eq!(k_pair("s", u64::MAX), ("s".to_owned(), u64::MAX));
            assert_eq!(k_apply(Nat::from(u128::MAX)), "340282366920938463463374607431768211456");
            assert_eq!(k_second(1, Some("x".to_owned())), Some("x".to_owned()));
            assert_eq!(k_second(1, None), None);
            assert_eq!(k_collect("#", vec![Nat::from(1u8), Nat::from(u128::MAX)]), vec!["#1".to_owned(), "#340282366920938463463374607431768211455".to_owned()]);
            assert_eq!(k_collect("#", Vec::<Nat>::new()), Vec::<String>::new());
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "##,
    );
    // Taking the result of the function as the type of its argument, where the two differ,
    // does not compile.
    let wrong = rust.replace("pub fn apply<A, B>(f: impl FnOnce(A) -> B, a: A) -> B { f(a) }", "pub fn apply<A, B>(_f: impl FnOnce(A) -> B, a: A) -> A { a }");
    let errors = support::compile_errors(&format!("{wrong}{generated}"), "let _ = k_apply(1u8);");
    assert!(errors.contains("mismatched types"), "{errors}");
}

/// What a Rust function gives to a Lean function becomes a Lean value on the way, so it cannot be
/// or hold a map or a set of Lean's library, which is rebuilt each time. What the Lean function
/// returns goes to Rust only, and can.
#[test]
fn a_map_given_to_a_lean_function_is_rejected() {
    let prefix = "import Std.Data.HashMap\nimport Std.Data.HashSet\nstructure Row where\n  entries : Std.HashMap Nat String\n  n : Nat\n";
    let options = trusted(&[("f", "crate::f"), ("sizes", "crate::sizes")]);
    for (ty, held) in [
        ("Std.HashMap Nat String", "Std.HashMap"),
        ("Std.HashSet Nat", "Std.HashSet"),
        ("Row", "Std.HashMap"),
        ("Array (Option (Std.HashSet Nat))", "Std.HashSet"),
    ] {
        let expected = |fun: &str| {
            format!(
                "`k` reaches `f`, which takes `g : {fun}`, a function whose argument cannot cross: Rust cannot give a Lean \
                 function a value that is or holds a `{held}`, which is rebuilt from its entries each time it crosses and \
                 may come back as another Lean value"
            )
        };
        rejected_exactly(
            &format!("{prefix}@[extern \"f\"] def f (g : {ty} → Nat) (x : {ty}) : Nat := g x\n@[export k] def k (x : {ty}) : Nat := f (fun _ => 1) x"),
            &options,
            7,
            &expected(&format!("{ty} → Nat")),
        );
        // As the second argument, of a function Lean lends, beside a type parameter.
        rejected_exactly(
            &format!(
                "{prefix}@[extern \"f\"] def f {{β : Type}} (g : @& (β → {ty} → β)) (b : β) (x : {ty}) : β := g b x\n\
                 @[export k] def k (x : {ty}) (n : Nat) : Nat := f (fun n _ => n + 1) n x"
            ),
            &options,
            7,
            &expected(&format!("β → {ty} → β")),
        );
    }
    // As the result, and as a value of a type the declaration is generic in, which passes through
    // Rust as the Lean value it is.
    let snippet = format!(
        "{prefix}@[extern \"sizes\"] def sizes (g : Nat → Std.HashMap Nat String) (n : Nat) : Nat := (g n).size + (g (n + 1)).size\n\
         @[extern \"f\"] def f {{α : Type}} (g : @& (α → α)) (a : α) : α := g a\n\
         @[export k_sizes] def kSizes (m : Std.HashMap Nat String) (n : Nat) : Nat := sizes (fun i => m.insert i \"x\") n\n\
         @[export k_kept] def kKept (m : Std.HashMap Nat String) : Bool :=\n  \
         (f (fun m => m) m).toList.map (·.1) == m.toList.map (·.1)\n\
         theorem kKept_true (m : Std.HashMap Nat String) : kKept m = true := by simp [kKept, f]"
    );
    let generated = code(&snippet, &options);
    let rust = "use ::inlean_runtime::Nat;\nuse ::std::collections::HashMap;\n\
                pub fn sizes(mut g: impl FnMut(&Nat) -> HashMap<Nat, String>, n: Nat) -> Nat {\n    \
                let n = u64::try_from(&n).unwrap();\n    \
                Nat::from((g(&Nat::from(n)).len() + g(&Nat::from(n + 1)).len()) as u64)\n}\n\
                pub fn f<A>(mut g: impl FnMut(A) -> A, a: A) -> A { g(a) }\n";
    support::run(
        &format!("{rust}{generated}"),
        r#"
        let map = || [0u32, 8, 16].into_iter().map(|k| (Nat::from(k), k.to_string())).collect::<HashMap<_, _>>();
        let round = || {
            assert_eq!(k_sizes(map(), 8u8), Nat::from(7u8));
            assert!((0..50).all(|_| k_kept(map())));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// Types that are in no signature but in the type of a function that a bound declaration takes: in
/// its argument, in its result, and inside an `Array` and an `Option` there; a type that only a
/// field of such a type mentions; one with a type parameter; and a map in a result.
const ONLY_IN_FUNCTIONS: &str = r#"
import Std.Data.HashMap

structure Given where
  n : UInt32
  label : String

structure Made where
  n : UInt32

structure Listed where
  n : UInt32

structure Inner where
  n : Nat
structure Chosen where
  inner : Inner

inductive Side where
  | left | right (n : UInt32)

structure Pair (α β : Type) where
  fst : α
  snd : β

@[extern "given"] def given (f : @& (Given → UInt32)) : UInt32 := f ⟨4, "four"⟩
@[extern "made"] def made (f : @& (UInt32 → Made)) : UInt32 := (f 10).n
@[extern "listed"] def listed (f : Array Listed → UInt32) : UInt32 := f #[⟨2⟩, ⟨6⟩]
@[extern "chosen"] def chosen (f : UInt32 → Option Chosen) (x : UInt32) : Nat := ((f x).map (·.inner.n)).getD 0
@[extern "sides"] def sides (f : Side → Pair Side String) : String := (f .left).snd ++ (f (.right 3)).snd
@[extern "counts"] def counts (f : @& (UInt32 → Std.HashMap String Nat)) : Nat := (f 3).size
@[extern "members"] def members (f : UInt32 → Option (Std.HashSet UInt32)) : Nat := ((f 5).map (·.size)).getD 0

@[export k_given] def kGiven (k : UInt32) : UInt32 := given fun e => e.n + k + e.label.length.toUInt32
@[export k_made] def kMade (k : UInt32) : UInt32 := made fun x => ⟨x / k⟩
@[export k_listed] def kListed (k : UInt32) : UInt32 := listed fun es => es.foldl (fun s e => s + e.n) k
@[export k_chosen] def kChosen (x k : UInt32) : Nat := chosen (fun x => if x < k then some ⟨⟨2 ^ 70 + x.toNat⟩⟩ else none) x
@[export k_sides] def kSides (s : String) : String := sides fun
  | .left => ⟨.right 1, s⟩
  | .right n => ⟨.left, toString n ++ s⟩
@[export k_counts] def kCounts (s : String) : Nat :=
  counts fun x => ((∅ : Std.HashMap String Nat).insert s x.toNat).insert (s ++ "'") (2 ^ 70)
@[export k_members] def kMembers (k : UInt32) : Nat :=
  members fun x => if k == 0 then none else some (Std.HashSet.ofList [x, x + k, x])
"#;

fn only_in_functions() -> String {
    let names = ["given", "made", "listed", "chosen", "sides", "counts", "members"];
    let paths: Vec<String> = names.iter().map(|name| format!("crate::{name}")).collect();
    let list: Vec<(&str, &str)> = names.iter().copied().zip(paths.iter().map(String::as_str)).collect();
    code(ONLY_IN_FUNCTIONS, &trusted(&list))
}

/// Each such type has its Rust definition once, and the maps have their codecs.
#[test]
fn types_only_in_functions_are_defined() {
    let code = only_in_functions();
    for item in ["struct Given", "struct Made", "struct Listed", "struct Inner", "struct Chosen", "enum Side", "struct Pair<T0, T1>"] {
        assert_eq!(code.matches(&format!("pub {item} {{")).count(), 1, "{item}\n{code}");
    }
    assert!(shim(&code, "given").contains("crate::given(|p0: &Given| -> u32 {"), "{code}");
    assert!(shim(&code, "made").contains("crate::made(|p0: &u32| -> Made {"), "{code}");
    assert!(shim(&code, "listed").contains("|p0: &::std::vec::Vec<Listed>| -> u32 {"), "{code}");
    assert!(shim(&code, "sides").contains("|p0: &Side| -> Pair<Side, ::std::string::String> {"), "{code}");
    for (decl, rust) in [("counts", "HashMap<::std::string::String, ::inlean_runtime::Nat>"), ("members", "HashSet<u32>")] {
        assert!(shim(&code, decl).contains(&format!("::std::collections::{rust}")), "{code}");
        assert_eq!(code.matches(&format!("type Rust = ::std::collections::{rust};")).count(), 1, "{code}");
    }
}

/// They compile and run, and nothing is left behind.
#[test]
fn types_only_in_functions_cross() {
    let rust = r#"
use ::inlean_runtime::Nat;
use ::std::collections::{HashMap, HashSet};
pub fn given(f: impl Fn(&Given) -> u32) -> u32 { f(&Given { n: 4, label: "four".into() }) }
pub fn made(f: impl Fn(&u32) -> Made) -> u32 { f(&10).n }
pub fn listed(f: impl Fn(&Vec<Listed>) -> u32) -> u32 { f(&vec![Listed { n: 2 }, Listed { n: 6 }]) }
pub fn chosen(f: impl Fn(&u32) -> Option<Chosen>, x: u32) -> Nat { f(&x).map(|c| c.inner.n).unwrap_or_default() }
pub fn sides(f: impl Fn(&Side) -> Pair<Side, String>) -> String {
    let (a, b) = (f(&Side::Left), f(&Side::Right { n: 3 }));
    assert_eq!((a.fst, b.fst), (Side::Right { n: 1 }, Side::Left));
    a.snd + &b.snd
}
pub fn counts(f: impl Fn(&u32) -> HashMap<String, Nat>) -> Nat {
    let map = f(&3);
    assert_eq!(map["s"], Nat::from(3u8));
    assert_eq!(map["s'"], Nat::from(1u128 << 70));
    Nat::from(map.len())
}
pub fn members(f: impl Fn(&u32) -> Option<HashSet<u32>>) -> Nat { Nat::from(f(&5).map_or(0, |s| s.len())) }
"#;
    support::run(
        &format!("{rust}\n{}", only_in_functions()),
        r#"
        let round = || {
            assert_eq!(k_given(1), 9);
            assert_eq!(k_made(2), 5);
            assert_eq!(k_listed(1), 9);
            assert_eq!(k_chosen(1, 2), Nat::from((1u128 << 70) + 1));
            assert_eq!(k_chosen(2, 2), Nat::from(0u8));
            assert_eq!(k_sides("s"), "s3s");
            assert_eq!(k_counts("s"), Nat::from(2u8));
            assert_eq!((k_members(0), k_members(1)), (Nat::from(0u8), Nat::from(2u8)));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// A structure that carries a proof, only in the type of such a function: it is sealed, and the
/// block's functions rely on what Lean proved, so all of them are `unsafe`, one over numbers and the
/// function before a trusted one over numbers included.
#[test]
fn a_proof_only_in_a_function() {
    let snippet = "structure Half where\n  n : UInt32\n  h : n % 2 = 0\n\
                   @[extern \"made\"] def made (f : @& (UInt32 → Half)) : UInt32 := (f 10).n\n\
                   @[extern \"shown\"] def shown (f : @& (Half → UInt32)) : UInt32 := f ⟨2, rfl⟩\n\
                   @[extern \"plus\"] def plus (x : UInt32) : UInt32 := x + 1\n\
                   @[export k_made] def kMade (k : UInt32) : UInt32 := made fun x => if h : (x + k) % 2 = 0 then ⟨x + k, h⟩ else ⟨0, rfl⟩\n\
                   @[export k_shown] def kShown (k : UInt32) : UInt32 := shown fun e => e.n + k\n\
                   @[export k_plus] def kPlus (x : UInt32) : UInt32 := plus x * 2";
    let options = trusted(&[("made", "crate::made"), ("shown", "crate::shown"), ("plus", "crate::plus")]);
    let generated = code(snippet, &options);
    assert!(generated.contains("mod m_sealed {") && generated.contains("pub use m_sealed::Half;"), "{generated}");
    assert!(generated.contains("pub struct Half {\n    n: u32,\n}"), "{generated}");
    assert!(generated.contains("const ANY_SCALAR: bool = false;"), "{generated}");
    assert!(generated.contains("pub unsafe fn l_kPlus(") && !generated.contains("    pub fn l_"), "{generated}");
    assert!(shim(&generated, "plus").contains("unsafe fn m_l_plus(x_0: u32) -> u32 {"), "{generated}");
    // No Rust value of the type but the ones Lean made: here `made` keeps one for `shown`.
    let rust = "::std::thread_local! { static KEPT: ::std::cell::RefCell<Option<Half>> = const { ::std::cell::RefCell::new(None) }; }\n\
                pub fn made(f: impl Fn(&u32) -> Half) -> u32 { let half = f(&10); let n = half.n(); KEPT.set(Some(half)); n }\n\
                pub fn shown(f: impl Fn(&Half) -> u32) -> u32 { KEPT.with_borrow(|kept| f(kept.as_ref().unwrap())) }\n\
                pub fn plus(x: u32) -> u32 { x + 1 }\n";
    support::run(
        &format!("{rust}{generated}"),
        "let round = || assert_eq!((k_made(3), k_made(4), k_shown(5), k_plus(6)), (0, 14, 19, 14));\n\
         round();\nlet live = ::inlean_runtime::live_objects();\nround();\n\
         assert_eq!(::inlean_runtime::live_objects(), live);",
    );
    let forged = format!("{rust}{generated}").replace("let half = f(&10);", "let half = Half { n: 3 };");
    let errors = support::compile_errors(&forged, "");
    assert!(errors.contains("E0451"), "{errors}");
}

/// A type that is only in such a function is held to the rules of any other: a field that cannot
/// cross, a proof in a constructor, a map as a key. The error is inlean's.
#[test]
fn types_only_in_functions_that_are_rejected() {
    let options = trusted(&[("f", "crate::f")]);
    let cases = [
        (
            "structure Bad where\n  g : Nat → Nat\n@[extern \"f\"] def f (g : Bad → Nat) : Nat := 0\n@[export k] def k (n : Nat) : Nat := f (fun _ => n)",
            4,
            format!("`k` cannot be exported: the type `Bad` has a field `g : Nat → Nat`, a type that cannot cross into Rust yet (supported: {SUPPORTED})"),
        ),
        (
            "inductive Bad where\n  | mk (n : Nat) (h : 0 < n)\n  | none\n@[extern \"f\"] def f (g : Nat → Bad) : Nat := 0\n@[export k] def k (n : Nat) : Nat := f (fun _ => .none)",
            5,
            "`k` cannot be exported: the type `Bad` has a proof in its constructor `mk` (`h : 0 < n`), and a Rust enum cannot keep its \
             variants from being built without it; put the fields and the proof in a structure of the block, and give the \
             constructor a field of that type"
                .to_owned(),
        ),
        (
            "import Std.Data.HashMap\ninstance : Hashable Float := ⟨fun x => x.toUInt64⟩\n@[extern \"f\"] def f (g : Nat → Std.HashMap Float Nat) : Nat := 0\n@[export k] def k (n : Nat) : Nat := f (fun _ => ∅)",
            4,
            "`k` cannot be exported: a map or set at the boundary has a key type that holds a float or a map, which Rust cannot hash; \
             convert it to an array of entries in Lean"
                .to_owned(),
        ),
        (
            "import Std.Data.HashMap\nstructure Bad where\n  m : Std.HashMap Nat Nat\n@[extern \"f\"] def f (g : Bad → Nat) : Nat := 0\n@[export k] def k (n : Nat) : Nat := f (fun _ => n)",
            5,
            "`k` reaches `f`, which takes `g : Bad → Nat`, a function whose argument cannot cross: Rust cannot give a Lean function a \
             value that is or holds a `Std.HashMap`, which is rebuilt from its entries each time it crosses and may come back as \
             another Lean value"
                .to_owned(),
        ),
    ];
    for (snippet, line, expected) in cases {
        rejected_exactly(snippet, &options, line, &expected);
    }
}

/// `Unit` in the signature of a trusted function, given up, lent and returned, and in the type of a
/// Lean function that one takes: `()` each time.
#[test]
fn unit_in_trusted_functions() {
    let snippet = "structure Mark where\n  u : Unit\n\
                   @[extern \"takes\"] def takes (u : Unit) (n : Nat) : Nat := n + 1\n\
                   @[extern \"lent\"] def lent (u : @& Unit) (m : @& Mark) (n : Nat) : Nat := n + 2\n\
                   @[extern \"gives\"] def gives (n : Nat) : Unit := ()\n\
                   @[extern \"marks\"] def marks (m : Mark) : Mark := m\n\
                   @[extern \"calls\"] def calls (f : Unit → Nat) (g : @& (Nat → Unit)) (h : Mark → Mark) : Nat := f (g 1)\n\
                   @[export k_takes] def kTakes (u : Unit) (n : Nat) : Nat := takes u n\n\
                   @[export k_lent] def kLent (m : Mark) (n : Nat) : Nat := lent m.u m n\n\
                   @[export k_gives] def kGives (n : Nat) : Unit := gives n\n\
                   @[export k_marks] def kMarks (m : Mark) : Mark × Mark := (marks m, m)\n\
                   @[export k_calls] def kCalls (n : Nat) : Nat := calls (fun _ => n) (fun _ => ()) (fun m => m)";
    let names = ["takes", "lent", "gives", "marks", "calls"].map(|name| (name, format!("crate::{name}")));
    let generated = code(snippet, &trusted(&names.iter().map(|(name, path)| (*name, path.as_str())).collect::<Vec<_>>()));
    assert!(shim(&generated, "calls").contains("|p0: &()| -> ::inlean_runtime::Nat {"), "{generated}");
    assert!(shim(&generated, "calls").contains("|p0: &::inlean_runtime::Nat| -> () {"), "{generated}");
    let rust = "use ::inlean_runtime::Nat;\n\
                pub fn plus(n: Nat, k: u64) -> Nat { Nat::from(u64::try_from(n).unwrap() + k) }\n\
                pub fn takes(_u: (), n: Nat) -> Nat { plus(n, 1) }\n\
                pub fn lent(_u: &(), m: &Mark, n: Nat) -> Nat { assert_eq!(*m, Mark { u: () }); plus(n, 2) }\n\
                pub fn gives(_n: Nat) {}\n\
                pub fn marks(m: Mark) -> Mark { m }\n\
                pub fn calls(f: impl Fn(&()) -> Nat, g: impl Fn(&Nat), h: impl Fn(&Mark) -> Mark) -> Nat {\n    \
                g(&Nat::from(1u8)); assert_eq!(h(&Mark { u: () }), Mark { u: () }); f(&())\n}\n";
    support::run(
        &format!("{rust}{generated}"),
        "let round = || {\n\
         assert_eq!(k_takes((), 1u8), Nat::from(2u8));\n\
         assert_eq!((k_lent(Mark { u: () }, 1u8), k_lent(&Mark { u: () }, 2u8)), (Nat::from(3u8), Nat::from(4u8)));\n\
         assert_eq!(k_gives(u128::MAX), ());\n\
         assert_eq!(k_marks(Mark { u: () }), (Mark { u: () }, Mark { u: () }));\n\
         assert_eq!(k_calls(u128::MAX), Nat::from(u128::MAX));\n};\n\
         round();\nlet live = ::inlean_runtime::live_objects();\nround();\n\
         assert_eq!(::inlean_runtime::live_objects(), live);",
    );
}
