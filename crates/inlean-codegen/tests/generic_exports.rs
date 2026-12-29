//! Exported functions with type parameters, through `inlean_codegen::expand` with real Lean: the
//! generic Rust function that comes out, that it compiles and runs at types of the test's own,
//! and every rejection with its message.

use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

/// The generated code for `snippet`, which must be accepted.
fn code(snippet: &str, options: &Options) -> String {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// Checks that the only message for `snippet` is `expected`, at line `line`.
fn rejected(snippet: &str, line: u32, expected: &str) {
    match expand(snippet, "m", RT, &Options::default()) {
        Ok(expansion) => panic!("accepted:\n{snippet}\n---\n{}", expansion.code),
        Err(Failure::Rejected(diagnostics)) => {
            let found: Vec<_> = diagnostics.iter().map(|d| (d.line, d.message.as_str())).collect();
            assert_eq!(found, [(line, expected)], "{snippet}");
        }
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// The function `name` of the generated code, from the first line of its documentation.
fn function<'a>(code: &'a str, name: &str) -> &'a str {
    let at = code.find(&format!("pub fn {name}<")).unwrap_or_else(|| panic!("no generic function {name} in:\n{code}"));
    let start = code[..at].rfind("\n}\n").map_or(0, |i| i + 3);
    let end = code[at..].find("\n}\n").unwrap() + at;
    &code[start..end]
}

const SHAPES: &str = r#"
structure Pair (α β : Type) where
  first : α
  second : β

structure Wrap (α : Type) where
  val : α

/-- One of two values. -/
@[export k_pick] def pick {α : Type} (a b : α) (first : Bool) : α := if first then a else b
@[export k_lists] def lists {α : Type} (xs : Array α) (ys : List α) : Option α := xs[0]? <|> ys.head?
@[export k_swap] def swap {α β : Type} (p : Pair α β) : Pair β α := ⟨p.second, p.first⟩
@[export k_results] def results {ε α : Type} (e : Except ε α) (o : Option (α × Nat)) : Except ε α := o.elim e (.ok ·.1)
@[export k_wrap] def wrap {α : Type} (w : Wrap α) : Wrap (Wrap α) := ⟨w⟩
@[export k_nothing] def nothing {α : Type} : Option α := none
@[export k_mixed] def mixed (n : UInt8) (α : Type) (xs : Array α) (β : Type) (b : β) : Nat × Option α × β := (n.toNat, xs[0]?, b)
"#;

/// The signatures: a parameter of the type itself is taken by value, and any other type has the
/// form it has at a concrete type, with the type parameter in it.
#[test]
fn signatures() {
    let code = code(SHAPES, &Options::default());
    let clone = "::core::clone::Clone";
    let pass = "impl ::inlean_runtime::Pass";
    for signature in [
        format!("pub fn k_pick<T0: {clone}>(a: T0, b: T0, first: bool) -> T0 {{"),
        format!(
            "pub fn k_lists<T0: {clone}>(xs: {pass}<::std::vec::Vec<T0>>, ys: {pass}<::std::vec::Vec<T0>>) \
             -> ::core::option::Option<T0> {{"
        ),
        format!("pub fn k_swap<T0: {clone}, T1: {clone}>(p: {pass}<Pair<T0, T1>>) -> Pair<T1, T0> {{"),
        format!(
            "pub fn k_results<T0: {clone}, T1: {clone}>(e: {pass}<::core::result::Result<T1, T0>>, \
             o: {pass}<::core::option::Option<(T1, ::inlean_runtime::Nat)>>) -> ::core::result::Result<T1, T0> {{"
        ),
        format!("pub fn k_wrap<T0: {clone}>(w: {pass}<Wrap<T0>>) -> Wrap<Wrap<T0>> {{"),
        format!("pub fn k_nothing<T0: {clone}>() -> ::core::option::Option<T0> {{"),
        format!(
            "pub fn k_mixed<T0: {clone}, T1: {clone}>(n: u8, xs: {pass}<::std::vec::Vec<T0>>, b: T1) \
             -> (::inlean_runtime::Nat, (::core::option::Option<T0>, T1)) {{"
        ),
    ] {
        assert!(code.contains(&signature), "no `{signature}` in:\n{code}");
    }
    // Nothing is lent, and no value of the caller's type is one of the other kinds.
    assert!(!code.contains("Pass::lend"), "{code}");
    assert!(!code.contains("codec::Opaque"), "{code}");
    assert!(!code.contains("codec::Generic"), "{code}");
}

/// The documentation says which Lean type each type parameter is.
#[test]
fn documentation() {
    let code = code(SHAPES, &Options::default());
    let pick = function(&code, "k_pick");
    assert!(
        pick.starts_with(
            "#[doc = \" One of two values.\"]\n#[doc = \"\"]\n\
             #[doc = \" Lean: `pick (α : Type) (a : α) (b : α) (first : Bool) : α`\"]\n#[doc = \"\"]\n\
             #[doc = \" `T0` is `α`: a type the caller chooses, whose values Lean carries and does not look inside.\"]\n\
             #[allow("
        ),
        "{pick}"
    );
    let swap = function(&code, "k_swap");
    for (rust, lean) in [("T0", "α"), ("T1", "β")] {
        assert!(swap.contains(&format!("#[doc = \" `{rust}` is `{lean}`: a type the caller chooses")), "{swap}");
    }
}

#[test]
fn the_generated_code_runs() {
    let code = code(SHAPES, &Options::default());
    support::run_strict(
        &code,
        r#"
        use std::rc::Rc;
        let round = || {
        let (a, b) = (String::from("a"), String::from("b"));
        assert!(std::ptr::eq(k_pick(&a, &b, true), &a));
        assert!(std::ptr::eq(k_pick(&a, &b, false), &b));
        assert_eq!(k_pick(a.clone(), b.clone(), false), "b");
        assert_eq!(k_lists([1u8, 2], [3u8]), Some(1));
        assert_eq!(k_lists(&Vec::new(), &vec![Rc::new(3u8)]), Some(Rc::new(3)));
        assert_eq!(k_lists::<()>(vec![], vec![]), None);
        let pair = Pair { first: 1u8, second: "s" };
        assert_eq!(k_swap(&pair), Pair { first: "s", second: 1u8 });
        assert_eq!(k_swap(k_swap(pair.clone())), pair);
        assert_eq!(k_results(Err::<u8, _>("no"), None), Err("no"));
        assert_eq!(k_results(Err::<_, &str>("no"), Some((5u8, 1u8.into()))), Ok(5));
        assert_eq!(k_wrap(Wrap { val: 'x' }), Wrap { val: Wrap { val: 'x' } });
        assert_eq!(k_nothing::<Rc<u8>>(), None);
        assert_eq!(k_mixed(7, ["x"], 2.5f64), (7u8.into(), (Some("x"), 2.5)));
        };
        // The first round makes the constants of the block.
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// The bound is `Clone`, and the function cannot be called at a type without it.
#[test]
fn a_type_that_is_not_clone() {
    let snippet = "@[export k] def k {α : Type} (a : α) : α := a";
    let program = format!("pub struct Token;\n{}", code(snippet, &Options::default()));
    let errors = support::compile_errors(&program, "k(Token);");
    assert!(errors.contains("the trait bound `Token: Clone` is not satisfied"), "{errors}");
}

/// A trusted function that is generic in a type is reached from a generic export: it is given
/// the Lean value, which holds the caller's, and still cannot look inside or keep it.
#[test]
fn through_a_trusted_function() {
    let snippet = "@[extern \"second\"] def second {α : Type} (a b : α) : α := b\n\
                   @[export k] def k {α : Type} (a b : α) : α := second a b";
    let options = Options { trusted: vec![("second".to_owned(), "crate::second".to_owned())], ..Options::default() };
    let code = code(snippet, &options);
    let program = format!("pub fn second<A>(_a: A, b: A) -> A {{ b }}\n{code}");
    support::run(
        &program,
        r#"
        let live = ::inlean_runtime::live_objects();
        let (a, b) = (String::from("a"), String::from("b"));
        assert!(std::ptr::eq(k(&a, &b), &b));
        let at = b.as_ptr();
        let back = k(a, b);
        assert_eq!(back.as_ptr(), at);
        drop(back);
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

fn cannot_carry(what: &str, name: &str) -> String {
    format!(
        "`k` {what}, a type over a type parameter that cannot cross into Rust: a generic export can carry `{name}` itself, \
         and `Array`, `List`, `Option`, `Except`, pairs and the block's own structures and inductive types over it, but no \
         class instance, function, map or collection of `import Inlean`; export the function at concrete types for those"
    )
}

#[test]
fn types_that_cannot_be_generic() {
    let cases = [
        ("@[export k] def k {α : Type} [BEq α] (a b : α) : Bool := a == b", 1, cannot_carry("takes `inst : BEq α`", "α")),
        (
            "@[export k] def k {α : Type} [Inhabited α] (xs : Array α) : α := xs[0]!",
            1,
            cannot_carry("takes `inst : Inhabited α`", "α"),
        ),
        ("@[export k] def k {α β : Type} (a : α) (f : α → β) : β := f a", 1, cannot_carry("takes `f : α → β`", "α")),
        ("@[export k] def k {α β : Type} (a : α) (f : Nat → β) : α × β := (a, f 1)", 1, cannot_carry("takes `f : Nat → β`", "β")),
        (
            "import Std.Data.HashMap\n@[export k] def k {α : Type} (m : Std.HashMap String α) : Option α := m[\"a\"]?",
            2,
            cannot_carry("takes `m : Std.HashMap String α`", "α"),
        ),
        (
            "import Std.Data.HashMap\n@[export k] def k {α : Type} (a : α) : Array (Std.HashMap String α) := #[{(\"a\", a)}]",
            2,
            cannot_carry("returns `Array (Std.HashMap String α)`", "α"),
        ),
        ("@[export k] def k {α : Type} (t : Thunk α) : α := t.get", 1, cannot_carry("takes `t : Thunk α`", "α")),
    ];
    for (snippet, line, expected) in cases {
        rejected(snippet, line, &expected);
    }
}

#[test]
fn a_collection_over_a_type_parameter() {
    let reason = "a `Vec` of a type the declaration is generic in has no Rust type; \
                  export the function at the types the collection is instantiated at";
    rejected(
        "import Inlean\nopen Inlean\n@[export k] def k {α : Type} (v : Vec α) : UInt8 := 0",
        3,
        &format!("`k` takes `v : Inlean.Vec α`, but {reason}"),
    );
    rejected(
        "import Inlean\nopen Inlean\n@[export k] def k {α : Type} (v : Option (Vec α)) : Option (Vec α) := v",
        3,
        &format!("`k` takes `v : Option (Inlean.Vec α)`, but {reason}"),
    );
}

#[test]
fn a_type_parameter_that_nothing_mentions() {
    let unused = |name: &str| {
        format!(
            "`k` does not use its type parameter `{name}` in any parameter or in its result, so a Rust caller could not \
             choose it; remove the parameter"
        )
    };
    rejected("@[export k] def k {α : Type} (n : UInt8) : UInt8 := n", 1, &unused("α"));
    // Among others that are used, and in a type that comes to one without it.
    rejected("@[export k] def k {α β γ : Type} (a : α) (c : γ) : α × γ := (a, c)", 1, &unused("β"));
    rejected("abbrev Tagged (_ : Type) := Nat\n@[export k] def k {α : Type} (t : Tagged α) : Nat := t", 2, &unused("α"));
}

/// Proofs stay out, also one of a proposition that is a parameter itself.
#[test]
fn a_proof() {
    let proof = |what: &str| {
        format!(
            "`k` takes a proof (`{what}`), which a Rust caller cannot supply; export a function that is total on its \
             argument types, or one that takes a structure of the block that holds the argument with its proof"
        )
    };
    rejected("@[export k] def k {α : Type} (a b : α) (h : a = b) : α := a", 1, &proof("h : a = b"));
    rejected("@[export k] def k {p : Prop} (h : p) (n : UInt8) : UInt8 := n", 1, &proof("h : p"));
}

/// Type parameter `i` is `T{i}` in Rust and would hide a type of the block with that name, in a
/// parameter and in the result, also where the name is only that after conversion.
#[test]
fn a_type_named_like_a_type_parameter() {
    let hidden = |what: &str, ty: &str, param: &str, rust: &str| {
        format!(
            "`k` {what}, but the type `{ty}` and the type parameter `{param}` would both be `{rust}` in Rust; rename the type"
        )
    };
    let cases = [
        (
            "structure T0 where n : UInt8\n@[export k] def k {α : Type} (a : α) (t : T0) : α × T0 := (a, t)",
            hidden("takes `t : T0`", "T0", "α", "T0"),
        ),
        (
            "structure T0 where n : UInt8\n@[export k] def k {α : Type} (a : α) (n : UInt8) : α × Option T0 := (a, some ⟨n⟩)",
            hidden("returns `α × Option T0`", "T0", "α", "T0"),
        ),
        (
            "structure T1 where n : UInt8\n@[export k] def k {α β : Type} (a : α) (b : β) (t : T1) : α × β × T1 := (a, b, t)",
            hidden("takes `t : T1`", "T1", "β", "T1"),
        ),
        (
            "structure t_0 where n : UInt8\n@[export k] def k {α : Type} (a : α) (t : t_0) : α × t_0 := (a, t)",
            hidden("takes `t : t_0`", "t_0", "α", "T0"),
        ),
    ];
    for (snippet, expected) in cases {
        rejected(snippet, 2, &expected);
    }
}

/// Such a name is fine where nothing hides it: `T1` in a function with one type parameter, and
/// `T0` in one with none, also as the argument of a type whose own definition has a `T0`.
#[test]
fn a_type_named_like_a_type_parameter_that_is_not_there() {
    let snippet = "structure T0 where n : UInt8\n\
                   structure T1 where n : UInt8\n\
                   structure Wrap (α : Type) where val : α\n\
                   @[export j] def j {α : Type} (a : α) (t : T1) : α × T1 := (a, t)\n\
                   @[export k] def k (w : Wrap T0) : UInt8 := w.val.n";
    let code = code(snippet, &Options::default());
    let signature = "pub fn j<T0: ::core::clone::Clone>(a: T0, t: impl ::inlean_runtime::Pass<T1>) -> (T0, T1) {";
    assert!(code.contains(signature), "{code}");
    support::run(
        &code,
        r#"
        assert_eq!(j("a", T1 { n: 3 }), ("a", T1 { n: 3 }));
        assert_eq!(k(&Wrap { val: T0 { n: 7 } }), 7);
        "#,
    );
}
