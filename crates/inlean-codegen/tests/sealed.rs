//! Structures with a proof as a field, through `inlean_codegen::expand` with real Lean: the
//! struct with private fields that comes out, its methods and the module it is defined in, that
//! it compiles and runs, that code beside the block cannot make one, and every rejection with its
//! message.

use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

/// The generated code for `snippet`, which must be accepted.
fn code(snippet: &str) -> String {
    match expand(snippet, "m", RT, &Options::default()) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// Checks that the only message for `snippet` is `expected`, at line `line`.
fn rejected_with(options: &Options, snippet: &str, line: u32, expected: &str) {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => panic!("accepted:\n{snippet}\n---\n{}", expansion.code),
        Err(Failure::Rejected(diagnostics)) => {
            let found: Vec<_> = diagnostics.iter().map(|d| (d.line, d.message.as_str())).collect();
            assert_eq!(found, [(line, expected)], "{snippet}");
        }
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

fn rejected(snippet: &str, line: u32, expected: &str) {
    rejected_with(&Options::default(), snippet, line, expected);
}

/// The sealed module, and what follows it in the generated code.
fn split(code: &str) -> (&str, &str) {
    let start = code.find("mod m_sealed {").unwrap_or_else(|| panic!("no sealed module in:\n{code}"));
    let end = start + code[start..].find("\n}\n}\n").unwrap_or_else(|| panic!("no end of the module in:\n{code}")) + 5;
    (&code[start..end], &code[end..])
}

/// The lines from the first one that contains `from` to the first `}` line after it.
fn item<'a>(code: &'a str, from: &str) -> &'a str {
    let start = code.find(from).unwrap_or_else(|| panic!("no `{from}` in:\n{code}"));
    let end = start + code[start..].find("\n}\n").unwrap() + 3;
    &code[start..end]
}

const SORTED: &str = r#"
/-- A list in ascending order. -/
structure Sorted where
  items : Array UInt32
  sorted : items.toList.Pairwise (· ≤ ·)

@[export sorted] def Sorted.of? (items : Array UInt32) : Option Sorted :=
  if h : items.toList.Pairwise (· ≤ ·) then some ⟨items, h⟩ else none
@[export single] def Sorted.single (x : UInt32) : Sorted := ⟨#[x], by simp⟩
@[export len] def Sorted.len (s : Sorted) : Nat := s.items.size
"#;

#[test]
fn one_stored_field() {
    let code = code(SORTED);
    let (sealed, after) = split(&code);
    assert!(sealed.contains("mod m_sealed {\nuse super::*;\n"), "{code}");
    assert!(!sealed.contains("use super::m as _;"), "no other type of the block is named:\n{code}");
    assert!(!code.contains("pub mod m_sealed"), "{code}");
    // The documentation, the derives and the definition, in one piece.
    let definition = "#[doc = \" A list in ascending order.\"]\n\
                      #[doc = \"\"]\n\
                      #[doc = \" Lean proved `sorted : List.Pairwise (fun x1 x2 => x1 ≤ x2) items.toList`.\"]\n\
                      #[doc = \"\"]\n\
                      #[doc = \" Only Lean code makes a value of this type.\"]\n\
                      #[derive(Clone, Debug, PartialEq, Eq, Hash)]\n\
                      pub struct Sorted {\n    items: ::std::vec::Vec<u32>,\n}\n";
    assert!(sealed.contains(definition), "{code}");
    assert_eq!(
        item(sealed, "impl Sorted {"),
        "impl Sorted {\n\
         \x20   #[doc = \" The field `items`.\"]\n\
         \x20   pub fn items(&self) -> &::std::vec::Vec<u32> {\n        &self.items\n    }\n\
         \x20   #[doc = \" The field `items`, without the proof.\"]\n\
         \x20   pub fn into_parts(self) -> ::std::vec::Vec<u32> {\n        self.items\n    }\n}\n"
    );
    assert!(sealed.contains("::inlean_runtime::Codec for __SortedCodec {"), "{code}");
    // Both names are there again beside the module, and the functions use them.
    assert!(after.contains("\npub use m_sealed::Sorted;\n#[doc(hidden)]\n"), "{code}");
    assert!(after.contains("\npub use m_sealed::__SortedCodec;\n"), "{code}");
    assert!(after.contains("pub fn sorted(items: impl ::inlean_runtime::Pass<::std::vec::Vec<u32>>) -> ::core::option::Option<Sorted>"), "{code}");
    support::run_strict(
        &code,
        r#"
        // Makes the constants, which are kept.
        assert_eq!((sorted([3, 1]), len(sorted([1]).unwrap())), (None, 1u8.into()));
        let start = inlean_runtime::live_objects();
        let s = sorted(vec![1, 2, 3]).unwrap();
        assert_eq!(sorted([3, 1]), None);
        assert_eq!((s.items(), single(4).items()), (&vec![1, 2, 3], &vec![4]));
        assert_eq!(len(&s), 3u8.into());
        assert_eq!(s.clone(), s);
        assert_eq!(format!("{s:?}"), "Sorted { items: [1, 2, 3] }");
        let items: Vec<u32> = s.into_parts();
        assert_eq!(items, [1, 2, 3]);
        assert_eq!(inlean_runtime::live_objects(), start);
        "#,
    );
}

/// What a method returns by value is what an export takes by value; the rest is lent. A type
/// without a proof stays where it was, with public fields, and can hold a sealed one.
#[test]
fn several_fields_and_their_methods() {
    let code = code(
        r#"
inductive Color | red | green
structure Plain where
  x : UInt8
structure All where
  low : 1 ≤ 2
  a : UInt64
  b : Bool
  someChar : Char
  c : Float
  d : BitVec 64
  e : BitVec 256
  f : Nat
  g : String
  h : Color
  i : Plain
  type : Option UInt8
  high : a ≤ a
structure Holder where
  all : All
  n : UInt8
@[export mk] def mk (a : UInt64) (g : String) : All :=
  ⟨by decide, a, true, 'x', 0.5, 7, 9, 3, g, .green, ⟨8⟩, some 4, UInt64.le_refl a⟩
@[export hold] def hold (all : All) (n : UInt8) : Holder := ⟨all, n⟩
@[export held] def held (h : Holder) : All := h.all
"#,
    );
    let (sealed, after) = split(&code);
    let ty = item(sealed, "pub struct All {");
    assert!(!ty.contains("    pub "), "{ty}");
    assert!(!ty.contains("low") && !ty.contains("high"), "{ty}");
    let methods = item(sealed, "impl All {");
    for signature in [
        "pub fn a(&self) -> u64 {",
        "pub fn b(&self) -> bool {",
        "pub fn some_char(&self) -> char {",
        "pub fn c(&self) -> f64 {",
        "pub fn d(&self) -> u64 {",
        "pub fn e(&self) -> [u64; 4] {",
        "pub fn f(&self) -> &::inlean_runtime::Nat {",
        "pub fn g(&self) -> &::std::string::String {",
        "pub fn h(&self) -> &Color {",
        "pub fn i(&self) -> &Plain {",
        // A name Rust does not allow, by the field's place, which counts the proof before it.
        "pub fn field11(&self) -> &::core::option::Option<u8> {",
    ] {
        assert!(methods.contains(signature), "no `{signature}` in:\n{methods}");
    }
    assert!(methods.contains("(self.a, self.b, self.some_char, self.c, self.d, "), "{methods}");
    assert!(sealed.contains("Lean proved `low : 1 ≤ 2`.") && sealed.contains("Lean proved `high : a ≤ a`."), "{code}");
    assert!(!after.contains("struct All") && !sealed.contains("struct Plain") && !sealed.contains("struct Holder"), "{code}");
    assert!(code.contains("pub struct Holder {\n    pub all: All,\n    pub n: u8,\n}"), "{code}");
    // The module names `Plain`, so it checks that `super` has this block's types.
    assert!(sealed.contains("use super::m as _;"), "{code}");
    support::run_with(
        &code,
        r#"
        // Makes the constants, which are kept.
        mk(0, "");
        let start = inlean_runtime::live_objects();
        let all = mk(u64::MAX, "text");
        assert_eq!((all.a(), all.b(), all.some_char(), all.c(), all.d(), all.e()), (u64::MAX, true, 'x', 0.5, 7, [9, 0, 0, 0]));
        assert_eq!((all.g().as_str(), all.h(), all.i(), all.field11()), ("text", &Color::Green, &Plain { x: 8 }, &Some(4)));
        let holder = hold(&all, 3);
        assert_eq!((&holder.all, holder.n), (&all, 3));
        assert_eq!(held(Holder { n: 9, ..holder }), all);
        let (a, _, _, _, _, _, f, g, ..) = all.into_parts();
        assert_eq!((a, f, g.as_str()), (u64::MAX, 3u8.into(), "text"));
        assert_eq!(inlean_runtime::live_objects(), start);
        "#,
        &["-A", "unused_imports", "-A", "unused_parens"],
    );
}

/// Lean's index of the one stored field counts the proofs before it.
#[test]
fn a_proof_before_the_stored_field() {
    let code = code(
        r#"
structure P where
  h : 1 = 1
  n : Nat
structure Small where
  h : 1 = 1
  n : UInt32
  k : n < 10
@[export p] def p (n : Nat) : P := ⟨rfl, n⟩
@[export next] def next (p : P) : Nat := p.n + 1
@[export small] def small (n : UInt32) : Option Small := if h : n < 10 then some ⟨rfl, n, h⟩ else none
@[export after] def after (s : Small) : UInt32 := s.n + 1
"#,
    );
    // Passed as the field: a `u32` for `Small`.
    assert!(code.contains("type Repr = <::inlean_runtime::codec::UInt32 as ::inlean_runtime::Codec>::Repr;"), "{code}");
    support::run_strict(
        &code,
        r#"
        let start = inlean_runtime::live_objects();
        assert_eq!(p(u128::MAX).n(), &u128::MAX.into());
        assert_eq!(next(p(41u8)), 42u8.into());
        assert_eq!(small(10), None);
        assert_eq!((small(9).unwrap().n(), after(small(9).unwrap())), (9, 10));
        assert_eq!(inlean_runtime::live_objects(), start);
        "#,
    );
}

#[test]
fn no_stored_field() {
    let code = code(
        r#"
structure Witness : Type where
  h : 1 + 1 = 2
@[export witness] def witness (_n : UInt8) : Witness := ⟨rfl⟩
@[export spend] def spend (_w : Witness) (n : UInt32) : UInt32 := n
@[export many] def many (w : Witness) : Array Witness := #[w, w]
"#,
    );
    let (sealed, _) = split(&code);
    // No doc comment, so the lines about the proof come first.
    assert!(
        sealed.contains(
            "#[doc = \" Lean proved `h : 1 + 1 = 2`.\"]\n#[doc = \"\"]\n#[doc = \" Only Lean code makes a value of this type.\"]\n\
             #[derive(Clone, Debug, PartialEq, Eq, Hash)]\npub struct Witness {\n    proved: (),\n}\n"
        ),
        "{code}"
    );
    assert!(!sealed.contains("into_parts") && !sealed.contains("impl Witness"), "{code}");
    support::run_strict(
        &code,
        r#"
        let start = inlean_runtime::live_objects();
        let w = witness(0);
        assert_eq!(spend(&w, 7), 7);
        assert_eq!(many(w.clone()), [w.clone(), w]);
        assert_eq!(inlean_runtime::live_objects(), start);
        "#,
    );
    for literal in ["Witness {}", "Witness { proved: () }"] {
        let errors = support::compile_errors(&code, &format!("spend({literal}, 1);"));
        assert!(errors.contains("private field"), "{errors}");
    }
}

/// A structure that extends another, and types with type parameters used at a sealed one: a plain
/// structure of the block, and an export that is generic.
#[test]
fn extends_and_type_arguments() {
    let code = code(
        r#"
structure Pos where
  n : Nat
  h : 0 < n
structure Wider extends Pos where
  label : String
  short : label.length < 10
structure Pair (α β : Type) where
  first : α
  second : β
@[export one] def one (label : String) : Option Wider := if h : label.length < 10 then some ⟨⟨1, by decide⟩, label, h⟩ else none
@[export swap] def swap (p : Pair Pos Nat) : Pair Nat Pos := ⟨p.second, p.first⟩
@[export pick] def pick {α : Type} (a b : α) (first : Bool) : α := if first then a else b
"#,
    );
    let (sealed, _) = split(&code);
    let methods = item(sealed, "impl Wider {");
    assert!(methods.contains("pub fn to_pos(&self) -> &Pos {"), "{methods}");
    assert!(methods.contains("pub fn into_parts(self) -> (Pos, ::std::string::String) {"), "{methods}");
    support::run_with(
        &code,
        r#"
        let start = inlean_runtime::live_objects();
        assert_eq!(one("ten letters"), None);
        let (pos, label) = one("label").unwrap().into_parts();
        assert_eq!((pos.n(), label.as_str()), (&1u8.into(), "label"));
        let swapped = swap(Pair { first: pos.clone(), second: 7u8.into() });
        assert_eq!(swapped, Pair { first: 7u8.into(), second: pos.clone() });
        assert_eq!(pick(pos.clone(), one("").unwrap().to_pos().clone(), false), pos);
        assert_eq!(inlean_runtime::live_objects(), start);
        "#,
        &["-A", "unused_imports", "-A", "unused_parens"],
    );
}

/// What code of the module that has the block cannot do. The errors are rustc's.
#[test]
fn nothing_beside_the_block_makes_or_changes_a_value() {
    let code = code(SORTED);
    for (body, error) in [
        ("let _ = Sorted { items: vec![3, 1] };", "E0451"),
        ("let mut s = single(1); s.items = vec![3, 1];", "E0616"),
        ("let mut s = single(1); s.items.push(0);", "E0616"),
        ("let _ = Sorted { items: vec![3, 1], ..single(1) };", "E0451"),
        ("let _ = Sorted { ..single(1) };", "E0451"),
        ("let Sorted { items } = single(1); drop(items);", "E0451"),
        ("let _ = Sorted::default();", "E0599"),
    ] {
        let errors = support::compile_errors(&code, body);
        assert!(errors.contains(&format!("error[{error}]")), "{body}\n{errors}");
    }
}

/// In a block inside a function, `super` is the module around the function. Types of the block
/// without a proof are not there, and one of another block with the same name must not be taken
/// for one of them: here the two `Pt` would be laid out differently.
#[test]
fn another_type_of_the_same_name_around_a_function() {
    let outer = code("structure Pt where\n  x : String\n  y : String\n@[export o] def o (p : Pt) : String := p.x");
    let snippet = "structure Pt where\n  x : Nat\n  y : Nat\n\
                   structure Pos where\n  p : Pt\n  h : 0 < p.x\n\
                   @[export i] def i (p : Pos) : Nat := p.p.x";
    let inner = match expand(snippet, "n", RT, &Options::default()) {
        Ok(expansion) => expansion.code,
        Err(e) => panic!("{e:?}"),
    };
    let errors = support::compile_errors(&outer, &inner);
    assert!(errors.contains("error[E0432]"), "{errors}");
}

const ENUM: &str = "and a Rust enum cannot keep its variants from being built without it; put the fields and the proof in a \
                    structure of the block, and give the constructor a field of that type";

#[test]
fn a_proof_in_a_constructor() {
    rejected(
        "inductive Shape where\n  | circle (r : Nat) (h : 0 < r)\n  | dot\n\
         @[export k] def k (s : Shape) : Nat := match s with | .circle r _ => r | .dot => 0",
        4,
        &format!("`k` cannot be exported: the type `Shape` has a proof in its constructor `circle` (`h : 0 < r`), {ENUM}"),
    );
    // One constructor makes it no structure.
    rejected(
        "inductive Pos where\n  | of (n : Nat) (h : 0 < n)\n\
         @[export k] def k (p : Pos) : Nat := match p with | .of n _ => n",
        3,
        &format!("`k` cannot be exported: the type `Pos` has a proof in its constructor `of` (`h : 0 < n`), {ENUM}"),
    );
    // What the message says to do.
    let code = code(
        "structure Circle where\n  r : Nat\n  h : 0 < r\n\
         inductive Shape where\n  | circle (c : Circle)\n  | dot\n\
         @[export unit] def unit (_n : UInt8) : Shape := .circle ⟨1, by decide⟩",
    );
    support::run_with(
        &code,
        "let Shape::Circle { c } = unit(0) else { panic!() }; assert_eq!(c.r(), &1u8.into());",
        &["-A", "unused_imports", "-A", "unused_parens"],
    );
}

#[test]
fn a_field_named_like_a_method() {
    for (field, method) in [
        ("clone", "clone"),
        ("cloneFrom", "clone_from"),
        ("eq", "eq"),
        ("ne", "ne"),
        ("fmt", "fmt"),
        ("hash", "hash"),
        ("intoParts", "into_parts"),
    ] {
        rejected(
            &format!("structure S where\n  {field} : Nat\n  h : 1 = 1\n@[export k] def k (s : S) : Nat := s.{field}"),
            4,
            &format!(
                "`k` cannot be exported: the type `S` has a proof as a field, so its field `{field} : Nat` is read by a \
                 method, and `{method}` would hide a method the Rust type already has; rename the field"
            ),
        );
        // Without a proof there are no such methods.
        code(&format!("structure S where\n  {field} : Nat\n@[export k] def k (s : S) : Nat := s.{field}"));
    }
    // A proof has no method.
    code("structure S where\n  n : Nat\n  eq : n = n\n@[export k] def k (s : S) : Nat := s.n");
}

fn map_in(proof: &str, map: &str) -> String {
    format!(
        "it carries a proof (`{proof}`) about one Lean value, so it cannot hold a `{map}`, which is rebuilt from its \
         entries each time it crosses and may come back as another Lean value"
    )
}

#[test]
fn a_map_in_a_type_with_a_proof() {
    let import = "import Std.Data.HashMap\nimport Std.Data.HashSet\n";
    rejected(
        &format!(
            "{import}structure Counts where\n  m : Std.HashMap String Nat\n  h : 0 < m.size\n\
             @[export k] def k (c : Counts) : Nat := c.m.size"
        ),
        6,
        &format!(
            "`k` cannot be exported: the type `Counts` has a field `m : Std.HashMap String Nat`, but {}",
            map_in("h : 0 < m.size", "Std.HashMap")
        ),
    );
    // Deeper: in an array in a structure without a proof.
    rejected(
        &format!(
            "{import}structure Bag where\n  sets : Array (Std.HashSet Nat)\nstructure Bags where\n  b : Bag\n  h : 0 < b.sets.size\n\
             @[export k] def k (c : Bags) : Nat := c.b.sets.size"
        ),
        8,
        &format!(
            "`k` cannot be exported: the type `Bags` has a field `b : Bag`, but {}",
            map_in("h : 0 < b.sets.size", "Std.HashSet")
        ),
    );
    // The other way around is fine: the map is rebuilt, its values are what they were.
    code(&format!(
        "{import}structure Pos where\n  n : Nat\n  h : 0 < n\n\
         @[export k] def k (m : Std.HashMap Nat Pos) (_s : Std.HashSet Nat) : Nat := m.size"
    ));
}

/// A field of a type with type parameters is looked at with its arguments filled in.
#[test]
fn a_map_through_a_type_argument() {
    let types = |at: &str| {
        format!(
            "import Std.Data.HashMap\nstructure Wrap (α : Type) where\n  val : Array α\n\
             structure Full where\n  w : Wrap ({at})\n  h : 0 < w.val.size\n\
             @[export k] def k (f : Full) : Nat := f.w.val.size"
        )
    };
    rejected(
        &types("Option (Std.HashMap Nat Nat)"),
        7,
        &format!(
            "`k` cannot be exported: the type `Full` has a field `w : Wrap (Option (Std.HashMap Nat Nat))`, but {}",
            map_in("h : 0 < w.val.size", "Std.HashMap")
        ),
    );
    code(&types("Option (List String × Nat)"));
}

#[test]
fn a_type_of_the_crates_choice() {
    let options = Options { types: vec![("BitVec 256".into(), "crate::U256Primitive".into())], ..Options::default() };
    let pos = "structure Pos where\n  n : BitVec 256\n  h : 0 < n\n@[export k] def k (p : Pos) : BitVec 256 := p.n";
    rejected_with(
        &options,
        pos,
        4,
        "`k` cannot be exported: the type `Pos` has a field `n : BitVec 256`, but it carries a proof (`h : 0 < n`) about one \
         Lean value, so it cannot hold `BitVec 256`, whose Rust type the crate chose under \
         `[package.metadata.inlean.types]` in Cargo.toml: nothing checks its conversions, or that such a value stays as it \
         was while Rust holds it",
    );
    code(pos);
}

/// A collection of `import Inlean` that Lean holds unconverted stays as it was. One whose elements
/// are rebuilt on each read is rejected with a proof or without.
#[test]
fn collections_of_the_library() {
    let code = code(
        "import Inlean\nopen Inlean\ninstantiate Vec UInt64\n\
         structure Page where\n  words : Vec UInt64\n  h : 0 < words.size\n\
         @[export k] def k (p : Page) : Nat := p.words.size",
    );
    let methods = item(&code, "impl Page {");
    assert!(methods.contains("pub fn words(&self) -> &::std::vec::Vec<u64> {"), "{methods}");
    rejected(
        "import Inlean\nimport Std.Data.HashMap\nopen Inlean\ninstantiate Vec (Std.HashMap Nat Nat)\n\
         structure Maps where\n  maps : Vec (Std.HashMap Nat Nat)\n  h : 0 < maps.size\n\
         @[export k] def k (p : Maps) : Nat := p.maps.size",
        8,
        "`k` cannot be exported: the type `Maps` has a field `maps : Inlean.Vec (Std.HashMap Nat Nat)`, but a `Vec` cannot hold a \
         `Std.HashMap`, which is rebuilt from its entries each time it crosses and may come back as another Lean value: what is \
         read out of it would not be what was put in",
    );
}

/// A value of a type the crate names can change while Rust holds it, or have a clone that is
/// another value: it may be a counter, and then `h : a = b` holds until one of the two counts.
#[test]
fn a_value_whose_type_the_crate_names() {
    let options = Options {
        opaque: vec![("Tok".into(), "crate::Tok".into())],
        foreign: vec![("Counter".into(), "crate::Counter".into())],
        ..Options::default()
    };
    let types = "import Inlean\nopen Inlean\nopaque Tok : Type\n\
                 structure Counter where\n  count : Nat\n  name : String\n\
                 instantiate Vec Tok\ninstantiate Vec Counter\n\
                 structure Plain where\n  t : Tok\n  n : Nat\n";
    for (field, held) in [
        ("Tok", "Tok"),
        ("Counter", "Counter"),
        ("Array Tok", "Tok"),
        ("Option (Nat × Counter)", "Counter"),
        ("Plain", "Tok"),
        ("Inlean.Vec Tok", "Tok"),
        ("Inlean.Vec Counter", "Counter"),
    ] {
        rejected_with(
            &options,
            &format!("{types}structure Same where\n  a : {field}\n  b : {field}\n  h : a = b\n@[export k] def k (s : Same) : Same := s"),
            16,
            &format!(
                "`k` cannot be exported: the type `Same` has a field `a : {field}`, but it carries a proof (`h : a = b`) about \
                 one Lean value, so it cannot hold a `{held}`, whose Rust type the crate names in Cargo.toml: nothing says \
                 that such a value stays as it was while Rust holds it"
            ),
        );
    }
    // Beside a structure with a proof it is as it was.
    let beside = format!(
        "{types}structure Pos where\n  n : Nat\n  h : 0 < n\n@[export k] def k (t : Tok) (p : Pos) : Tok × Pos := (t, p)"
    );
    assert!(expand(&beside, "m", RT, &options).is_ok());
}

/// The proof of this structure says which type its parameter is, so that code can `cast` along it:
/// at a type it was not made at, a value would be read as an object of another kind.
const IS: &str = "structure Is (α : Type) where\n  a : α\n  h : α = Array Nat\n";

/// However it is used: at types, at a type parameter, or inside another type.
#[test]
fn a_type_parameter() {
    let expected = |ty: &str, params: &str, s: &str| {
        format!(
            "cannot be exported: the type `{ty}` has a proof as a field and takes type parameters ({params}); several Lean \
             types have one Rust type, as `Array` and `List` are both `Vec`, so the Rust type of `{ty}` would not say at \
             which type a proof was made; write the structure at the types it is used at, without the parameter{s}"
        )
    };
    for export in [
        "@[export k] def k (a : Array Nat) : Is (Array Nat) := ⟨a, rfl⟩",
        "@[export k] def k (s : Is (List Nat)) : Nat := (cast s.h s.a).size",
        "@[export k] def k {α : Type} (s : Is α) : Nat := (cast s.h s.a).size",
        "@[export k] def k (s : Array (Option (Is Nat))) : Nat := s.size",
    ] {
        rejected(&format!("{IS}{export}"), 4, &format!("`k` {}", expected("Is", "`α`", "")));
    }
    rejected(
        "structure Two (α β : Type) where\n  a : α\n  b : β\n  h : 1 = 1\n@[export k] def k (t : Two Nat Nat) : Nat := t.a",
        5,
        &format!("`k` {}", expected("Two", "`α`, `β`", "s")),
    );
    // A declaration bound to a Rust function crosses as well.
    let options = Options { trusted: vec![("peek".into(), "crate::peek".into())], ..Options::default() };
    rejected_with(
        &options,
        &format!(
            "{IS}@[extern \"peek\"] def peek {{α : Type}} (_s : Is α) : UInt8 := 0\n\
             @[export k] def k (n : Nat) : UInt8 := peek (⟨#[n], rfl⟩ : Is (Array Nat))"
        ),
        5,
        &format!("`k` {}", expected("Is", "`α`", "")),
    );
    // Inside the block it may have them.
    code(&format!("{IS}@[export k] def k (n : Nat) : Nat := (cast rfl (Is.mk #[n] rfl).a : Array Nat).size"));
}

const EVEN: &str = "structure Even where\n  n : UInt32\n  h : n % 2 = 0\n";

/// A block of numbers. The codec of a type that carries a proof does not take every number, and
/// neither does that of a structure Lean represents as a field of such a type.
#[test]
fn numbers_with_a_proof() {
    let options = Options { trusted: vec![("log".into(), "crate::log".into())], ..Options::default() };
    let snippet = format!(
        "{EVEN}structure Plain where\n  e : Even\nstructure Any (α : Type) where\n  val : α\n\
         @[extern \"log\"] def log (e : Even) : UInt32 := e.n\n\
         @[export zero] def zero (n : UInt32) : Even := ⟨0 * n, by simp⟩\n\
         @[export half] def half (p : Plain) : UInt32 := log p.e / 2\n\
         @[export any] def any (a : Any Even) : UInt32 := a.val.n"
    );
    let code = match expand(&snippet, "m", RT, &options) {
        Ok(expansion) => expansion.code,
        Err(e) => panic!("{e:?}"),
    };
    let codec = |name: &str| item(&code, &format!("::inlean_runtime::Codec for {name} {{"));
    assert!(codec("__EvenCodec").contains("const ANY_SCALAR: bool = false;"), "{code}");
    let of = |codec: &str| format!("const ANY_SCALAR: bool = <{codec} as ::inlean_runtime::Codec>::ANY_SCALAR;");
    assert!(codec("__PlainCodec").contains(&of("__EvenCodec")), "{code}");
    assert!(codec("__AnyCodec<C0>").contains(&of("C0")), "{code}");
    assert!(!code.contains("Value::<__EvenCodec>::from_scalar"), "{code}");
    let program = format!("pub fn log(e: Even) -> u32 {{ e.n() }}\n{code}");
    support::run_with(
        &program,
        "assert_eq!(half(Plain { e: zero(5) }), 0); assert_eq!(any(Any { val: zero(1) }), 0);",
        &["-A", "unused_imports", "-A", "unused_parens"],
    );
    // Every function of the block takes numbers for values Lean proved something of, the one that
    // calls the trusted function included.
    for call in ["m::l_half(3);", "m_l_log(3);"] {
        let errors = support::compile_errors(&program, call);
        assert!(errors.contains("error[E0133]"), "{call}\n{errors}");
    }
    for codec in ["__EvenCodec", "__PlainCodec", "__AnyCodec<__EvenCodec>", "::inlean_runtime::codec::Boxed<__PlainCodec>"] {
        let forged = format!("<{codec} as inlean_runtime::Codec>::from_lean(inlean_runtime::Value::from_scalar(3));");
        let errors = support::compile_errors(&program, &forged);
        assert!(errors.contains("only Lean code makes a value of a type that carries a proof"), "{codec}\n{errors}");
    }
}

/// Without a proof in the block, the constant is written only for a type represented as its type
/// parameter, whose codec can be that of another block's type.
#[test]
fn numbers_without_a_proof() {
    let plain = code("structure Cents where\n  n : UInt32\nstructure Many (α : Type) where\n  items : Array α\n\
                      @[export k] def k (c : Cents) (m : Many Nat) : UInt32 := c.n");
    assert!(!plain.contains("ANY_SCALAR"), "{plain}");
    let any = code("structure Any (α : Type) where\n  val : α\n@[export k] def k (a : Any UInt32) : UInt32 := a.val");
    assert_eq!(any.matches("ANY_SCALAR").count(), 2, "{any}");
    assert!(any.contains("from_scalar(m::l_k("), "{any}");
}

/// Beside a proof, a `Unit` is a stored field, and the structure is represented as it. Its method
/// returns `()`, and only Lean makes a value.
#[test]
fn a_unit_beside_a_proof() {
    let code = code(
        "structure Done where\n  u : Unit\n  h : 1 + 1 = 2\n\
         structure Outer where\n  done : Done\n\
         @[export done] def done (_n : UInt8) : Done := ⟨(), rfl⟩\n\
         @[export after] def after (_d : Done) (n : UInt8) : UInt8 := n + 1\n\
         @[export wrapped] def wrapped (d : Done) : Outer := ⟨d⟩",
    );
    let (sealed, after) = split(&code);
    assert!(sealed.contains("pub struct Done {\n    u: (),\n}"), "{code}");
    assert!(sealed.contains("pub fn u(&self) -> () {\n        self.u\n    }"), "{code}");
    assert!(sealed.contains("pub fn into_parts(self) -> () {"), "{code}");
    assert!(after.contains("pub fn after(") || code.contains("pub fn after("), "{code}");
    support::run(
        &code,
        "let round = || {\nlet d = done(0);\nassert_eq!((after(&d, 1), after(d.clone(), 2), d.u()), (2, 3, ()));\n\
         assert_eq!(wrapped(&d).done, d);\nassert_eq!(d.into_parts(), ());\n};\n\
         round();\nlet live = inlean_runtime::live_objects();\nround();\nassert_eq!(inlean_runtime::live_objects(), live);",
    );
    let errors = support::compile_errors(&format!("mod block {{\n{code}\n}}"), "let _ = block::Done { u: () };");
    assert!(errors.contains("E0451"), "{errors}");
}
