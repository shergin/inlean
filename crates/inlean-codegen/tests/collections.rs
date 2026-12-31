//! The collections of `import Inlean` through `inlean_codegen::expand` with real Lean: the Rust
//! signatures of exports over them, the codec, the shims of their operations and the kept
//! empty collection, that the generated code compiles and runs, and every rejection with its
//! message: forged operations, code that looks inside a collection or calls a model function,
//! missing and malformed instantiations, element and key types that cannot be held, the maps and
//! sets of Lean's library among them, and every operation over every element type with each type
//! that a crate may name. The trust policy holds in a block with collections as in any other.

use inlean_codegen::emit::emit;
use inlean_codegen::ir::Module;
use inlean_codegen::json::Json;
use inlean_codegen::{expand, Failure, Options};

mod support;

const RT: &str = "::inlean_runtime";

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

/// The generated code for `snippet`, which must be accepted.
fn code(snippet: &str, options: &Options) -> String {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// The messages for `snippet`, which must be rejected, each with its line.
fn rejection(snippet: &str, options: &Options) -> Vec<(u32, String)> {
    match expand(snippet, "m", RT, options) {
        Ok(expansion) => panic!("accepted:\n{snippet}\n---\n{}", expansion.code),
        Err(Failure::Rejected(diagnostics)) => diagnostics.into_iter().map(|d| (d.line, d.message)).collect(),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// Checks that some message for `snippet` is exactly `expected`.
fn rejected_exactly(snippet: &str, options: &Options, expected: &str) {
    let messages = rejection(snippet, options);
    assert!(messages.iter().any(|(_, m)| m == expected), "{snippet}\nexpected {expected:?}\nin {messages:#?}");
}

/// Checks that some message for `snippet` contains every one of `parts`.
fn rejected_with(snippet: &str, options: &Options, parts: &[&str]) {
    let messages = rejection(snippet, options);
    assert!(messages.iter().any(|(_, m)| parts.iter().all(|p| m.contains(p))), "{snippet}\nexpected {parts:#?}\nin {messages:#?}");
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

const PRICES: &str = r#"import Inlean
open Inlean
instantiate HashMap String UInt64
instantiate Vec UInt64
instantiate VecDeque String
instantiate HashSet UInt32
@[export price] def price (m : HashMap String UInt64) (k : String) : UInt64 := m.getD k 0
@[export lookup] def lookup (m : HashMap String UInt64) (k : String) : Option UInt64 := m[k]?
instantiate HashMap UInt64 UInt64
@[export at_or] def atOr (m : HashMap UInt64 UInt64) (k fallback : UInt64) : UInt64 := m.getD k fallback
@[export restock] def restock (m : HashMap String UInt64) (k : String) (x : UInt64) : HashMap String UInt64 :=
  m.insert k x
@[export listing] def listing (m : HashMap String UInt64) : Array (String × UInt64) := m.toArray
@[export fresh] def fresh (x : UInt64) : Vec UInt64 := ({} : Vec UInt64).push x
@[export turn] def turn (d : VecDeque String) : VecDeque String := d.popFront
@[export has] def has (s : HashSet UInt32) (k : UInt32) : Bool := s.contains k
@[export count] def count (s : HashSet UInt32) : Nat := s.size
"#;

const MAP: &str = "::std::collections::HashMap<::std::string::String, u64>";

#[test]
fn the_rust_signatures_and_the_codec() {
    let code = code(PRICES, &Options::default());
    assert!(code.contains(&format!("pub fn price(m: impl ::inlean_runtime::Pass<{MAP}>, k: impl ::inlean_runtime::Pass<::std::string::String>) -> u64 {{")), "{code}");
    assert!(code.contains(&format!("pub fn restock(m: impl ::inlean_runtime::Pass<{MAP}>, k: impl ::inlean_runtime::Pass<::std::string::String>, x: u64) -> {MAP} {{")), "{code}");
    assert!(code.contains(&format!("pub fn listing(m: impl ::inlean_runtime::Pass<{MAP}>) -> ::std::vec::Vec<(::std::string::String, u64)> {{")), "{code}");
    assert!(code.contains("pub fn fresh(x: u64) -> ::std::vec::Vec<u64> {"), "{code}");
    assert!(code.contains(
        "pub fn turn(d: impl ::inlean_runtime::Pass<::std::collections::VecDeque<::std::string::String>>) -> ::std::collections::VecDeque<::std::string::String> {"
    ), "{code}");
    assert!(code.contains("pub fn has(s: impl ::inlean_runtime::Pass<::std::collections::HashSet<u32>>, k: u32) -> bool {"), "{code}");
    assert!(code.contains("pub fn count(s: impl ::inlean_runtime::Pass<::std::collections::HashSet<u32>>) -> ::inlean_runtime::Nat {"), "{code}");
    // The collection crosses as the Rust value an object holds.
    // A reference is lent for the call, not cloned.
    assert!(code.contains(&format!("let lean_0 = unsafe {{ ::inlean_runtime::Pass::lend::<::inlean_runtime::codec::Opaque<{MAP}>>(m) }};")), "{code}");
    // The key, a `String`, is converted as before.
    assert!(code.contains("let lean_1 = ::inlean_runtime::Pass::pass::<::inlean_runtime::codec::String>(k);"), "{code}");
    assert!(code.contains(&format!("<::inlean_runtime::codec::Opaque<{MAP}> as ::inlean_runtime::Codec>::from_lean(result)")), "{code}");
    // The Lean signature names the library's type.
    assert!(code.contains("#[doc = \" Lean: `price (m : Inlean.HashMap String UInt64) (k : String) : UInt64`\"]"), "{code}");
}

#[test]
fn the_shims_of_operations() {
    let code = code(PRICES, &Options::default());
    // A lookup lends the map and the key, and runs the library's function.
    let get = shim(&code, "Inlean.Instances.«HashMap String UInt64».get?");
    assert!(get.starts_with(
        "#[doc = \" `Inlean.Instances.«HashMap String UInt64».get?`, which runs `::inlean_runtime::collections::hash_map::get`: \
         an operation of inlean's library.\"]"
    ), "{get}");
    assert!(get.contains(&format!("<::inlean_runtime::codec::Opaque<{MAP}> as ::inlean_runtime::Codec>::lend(&l0, |a0|")), "{get}");
    assert!(get.contains("<::inlean_runtime::codec::String as ::inlean_runtime::Codec>::lend(&l1, |a1| ::inlean_runtime::collections::hash_map::get(a0, a1))"), "{get}");
    assert!(!get.contains("returned_by_a_trusted_function"), "{get}");
    assert!(!get.contains("trusted, not checked"), "{get}");
    // An update takes the key, and changes the map inside its object where nothing else refers to
    // it. The map it returns may be kept for all threads.
    let insert = shim(&code, "Inlean.Instances.«HashMap String UInt64».insert");
    assert!(insert.contains(&format!("::inlean_runtime::codec::returned_by_a_trusted_function::<{MAP}>();")), "{insert}");
    assert!(insert.contains(&format!("let v0 = ::inlean_runtime::Value::<::inlean_runtime::codec::Opaque<{MAP}>>::from_raw(x_0);")), "{insert}");
    assert!(insert.contains("let a1 = <::inlean_runtime::codec::String as ::inlean_runtime::Codec>::from_lean("), "{insert}");
    assert!(insert.contains(&format!(
        "<::inlean_runtime::codec::Opaque<{MAP}>>::update(v0, |a0| ::inlean_runtime::collections::hash_map::insert(a0, a1, "
    )), "{insert}");
    assert!(insert.contains(")).into_raw()\n") && !insert.contains("let result"), "{insert}");
    // A number is passed as itself.
    let push = shim(&code, "Inlean.Instances.«Vec UInt64».push");
    assert!(push.contains("unsafe fn m_l_Inlean_Instances_Vec_x20UInt64_push(x_0: ::inlean_runtime::Obj, x_1: u64) -> ::inlean_runtime::Obj {"), "{push}");
    assert!(push.contains("::inlean_runtime::collections::vec::push(a0, "), "{push}");
    let contains = shim(&code, "Inlean.Instances.«HashSet UInt32».contains");
    assert!(contains.contains("x_1: u32) -> u8 {"), "{contains}");
    assert!(contains.contains("::inlean_runtime::collections::hash_set::contains(a0, "), "{contains}");
    assert!(shim(&code, "Inlean.Instances.«VecDeque String».popFront").contains("::inlean_runtime::collections::vec_deque::pop_front(a0)"));
    // A listing takes the map and returns another type, so the map leaves its object.
    let to_array = shim(&code, "Inlean.Instances.«HashMap String UInt64».toArray");
    assert!(to_array.contains(&format!("let a0 = <::inlean_runtime::codec::Opaque<{MAP}> as ::inlean_runtime::Codec>::from_lean(")), "{to_array}");
    assert!(to_array.contains("let result = ::inlean_runtime::collections::hash_map::to_array(a0);"), "{to_array}");
    // `getD` returns the value itself, a number here, and lends the map; the key and the
    // fallback are numbers and pass as themselves.
    let get_or = shim(&code, "Inlean.Instances.«HashMap UInt64 UInt64».getD");
    assert!(get_or.contains("which runs `::inlean_runtime::collections::hash_map::get_or`"), "{get_or}");
    assert!(get_or.contains("_getD(x_0: ::inlean_runtime::Obj, x_1: u64, x_2: u64) -> u64 {"), "{get_or}");
    assert!(get_or.contains(
        "<::inlean_runtime::codec::Opaque<::std::collections::HashMap<u64, u64>> as ::inlean_runtime::Codec>::lend(&l0, |a0| \
         ::inlean_runtime::collections::hash_map::get_or(a0, "
    ), "{get_or}");
    assert!(get_or.contains("<::inlean_runtime::codec::UInt64 as ::inlean_runtime::Codec>::into_lean(result)"), "{get_or}");
    // With a `String` fallback the shim lends it too.
    let get_or = shim(&code, "Inlean.Instances.«HashMap String UInt64».getD");
    assert!(get_or.contains("::inlean_runtime::collections::hash_map::get_or(a0, a1, "), "{get_or}");
    // Only the operations the exports reach have shims.
    assert!(!code.contains("«HashMap String UInt64».erase`"), "{code}");
}

/// The empty collection of an instantiation is a declaration without parameters: its shim
/// makes it once and keeps it.
#[test]
fn the_empty_collection_is_kept() {
    let code = code(PRICES, &Options::default());
    let empty = shim(&code, "Inlean.Instances.«Vec UInt64».empty");
    assert!(empty.contains("static VALUE: ::inlean_runtime::Constant = ::inlean_runtime::Constant::new();"), "{empty}");
    assert!(empty.contains("let result = ::inlean_runtime::collections::vec::empty();"), "{empty}");
    assert!(empty.contains("VALUE.get(init)"), "{empty}");
    assert!(empty.contains("returned_by_a_trusted_function::<::std::vec::Vec<u64>>()"), "{empty}");
}

/// The operations are inlean's to trust: an export that only uses collections has no
/// `Trusted, not checked` line, and no Rust definition is made for a collection type.
#[test]
fn no_trusted_line_and_no_rust_definition() {
    let code = code(PRICES, &Options::default());
    for export in ["price", "lookup", "at_or", "restock", "listing", "fresh", "turn", "has", "count"] {
        let lines = docs(&code, export);
        assert_eq!(lines.len(), 1, "{export}: {lines:#?}");
        assert!(lines[0].starts_with("#[doc = \" Lean: `"), "{export}: {lines:#?}");
    }
    assert!(!code.contains("Trusted, not checked"), "{code}");
    for name in ["Vec", "VecDeque", "HashMap", "HashSet", "Shape"] {
        assert!(!code.contains(&format!("pub struct {name}")) && !code.contains(&format!("pub enum {name}")), "{name}:\n{code}");
    }
    assert!(!code.contains("impl ::inlean_runtime::Codec for"), "no codec of its own for a collection:\n{code}");
}

#[test]
fn the_generated_code_runs() {
    let code = code(PRICES, &Options::default());
    support::run(
        &code,
        r#"
        use std::collections::{HashMap, HashSet, VecDeque};
        let prices: HashMap<String, u64> = [("tea".to_owned(), 400), ("milk".to_owned(), 120)].into_iter().collect();
        assert_eq!(price(&prices, "tea"), 400);
        assert_eq!(price(&prices, "salt"), 0);
        assert_eq!(lookup(&prices, "tea"), Some(400));
        assert_eq!(lookup(&prices, "salt"), None);
        let numbers: HashMap<u64, u64> = [(1, 10)].into_iter().collect();
        assert_eq!(at_or(&numbers, 1, 5), 10);
        assert_eq!(at_or(&numbers, 2, 5), 5);
        let prices = restock(prices, "tea", 450);
        assert_eq!(prices["tea"], 450);
        assert_eq!(listing(&prices), prices.clone().into_iter().collect::<Vec<_>>());
        assert_eq!(fresh(7), vec![7]);
        let d: VecDeque<String> = ["a".to_owned(), "b".to_owned()].into_iter().collect();
        assert_eq!(turn(d), ["b".to_owned()].into_iter().collect::<VecDeque<_>>());
        let s: HashSet<u32> = [1, 2].into_iter().collect();
        assert!(has(&s, 2) && !has(&s, 3));
        assert_eq!(count(s), ::inlean_runtime::Nat::from(2u8));
        let live = ::inlean_runtime::live_objects();
        assert_eq!(fresh(8), vec![8]);
        assert_eq!(price(&prices, "milk"), 120);
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// A declaration bound to an operation that is that operation, written out by hand rather than
/// by `instantiate`, is the same thing; one that takes its function's argument by currying is
/// too.
#[test]
fn a_faithful_declaration_by_hand_is_accepted() {
    let snippet = "import Inlean\nopen Inlean\n\
                   @[extern \"Inlean.Vec.Model.push\"] def pushEta (v : Vec String) : String → Vec String := Inlean.Vec.Model.push v\n\
                   @[extern \"Inlean.Vec.Model.size\"] def mySize (v : @& Vec String) : Nat := Inlean.Vec.Model.size v\n\
                   @[export f] def f (v : Vec String) (a : String) : Vec String := pushEta v a\n\
                   @[export g] def g (v : Vec String) : Nat := mySize v";
    let code = code(snippet, &Options::default());
    assert!(shim(&code, "pushEta").contains("::inlean_runtime::collections::vec::push(a0, a1)"), "{code}");
    support::run(
        &code,
        r#"
        assert_eq!(f(vec!["a".to_owned()], "b"), vec!["a".to_owned(), "b".to_owned()]);
        assert_eq!(g(vec!["a".to_owned()]), ::inlean_runtime::Nat::from(1u8));
        "#,
    );
}

fn forged(name: &str, model: &str) -> String {
    format!(
        "`{name}` is bound to `{model}` of inlean's library, but it is not that function applied to its own parameters in order, \
         so the Rust function would not compute what `{name}` says; `instantiate` writes the operations of a collection"
    )
}

#[test]
fn a_forged_operation_is_rejected() {
    // Another body.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.Model.size\"] def fakeSize (v : @& Vec String) : Nat := v.items.size + 1\n\
                   @[export fake] def fake (v : Vec String) : Nat := fakeSize v";
    rejected_exactly(snippet, &Options::default(), &forged("fakeSize", "Inlean.Vec.Model.size"));
    // The right function, with its parameters swapped.
    let snippet = "import Inlean\nopen Inlean\ninstantiate HashMap String String\n\
                   @[extern \"Inlean.HashMap.Model.insert\"] def ins (m : HashMap String String) (v k : String) : HashMap String String :=\n  \
                   Inlean.HashMap.Model.insert m k v\n\
                   @[export f] def f (m : HashMap String String) : HashMap String String := ins m \"a\" \"b\"";
    rejected_exactly(snippet, &Options::default(), &forged("ins", "Inlean.HashMap.Model.insert"));
    // The right function, with one of its own arguments fixed.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.Model.append\"] def twice (v : Vec String) : Vec String := Inlean.Vec.Model.append v v\n\
                   @[export f] def f (v : Vec String) : Vec String := twice v";
    rejected_exactly(snippet, &Options::default(), &forged("twice", "Inlean.Vec.Model.append"));
    // A function of the library that has no Rust function, applied as an operation is.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.size\"] def mySize (v : @& Vec String) : Nat := Inlean.Vec.size v\n\
                   @[export f] def f (v : Vec String) : Nat := mySize v";
    rejected_exactly(
        snippet,
        &Options::default(),
        "`f` reaches `mySize`, which is `Inlean.Vec.size` of inlean's library, which this version of inlean has no Rust function for",
    );
}

/// The right function partially applied: its first argument is a closed term, not a parameter.
/// Rust's `vec::push` takes two arguments and the declaration has one.
#[test]
fn a_partially_applied_operation_is_rejected() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.Model.push\"] def pushOne (a : String) : Vec String := Inlean.Vec.Model.push Inlean.Vec.Model.empty a\n\
                   @[export f] def f (a : String) : Vec String := pushOne a";
    rejected_exactly(snippet, &Options::default(), &forged("pushOne", "Inlean.Vec.Model.push"));
}

const LOOKS_VEC: &str = "; a Rust `Vec` stands for a `Vec`, so compiled code can use only the operations of the collection. \
                         What the model holds, such as `items` or `content`, is for proofs";

#[test]
fn looking_inside_a_collection_is_rejected() {
    let head = "import Inlean\nopen Inlean\ninstantiate Vec String\ninstantiate HashMap String UInt64\n";
    for export in [
        "@[export peek] def peek (v : Vec String) : Nat := v.items.size",
        "@[export peek] def peek (a : Array String) : Vec String := ⟨a⟩",
        "@[export peek] def peek (v : Vec String) : Nat := match v with | ⟨a⟩ => a.size",
    ] {
        rejected_exactly(&format!("{head}{export}"), &Options::default(), &format!("`peek` looks inside `Vec`{LOOKS_VEC}"));
    }
    rejected_exactly(
        &format!("{head}@[noinline] def helper (v : Vec String) : Nat := v.items.size\n@[export peek] def peek (v : Vec String) : Nat := helper v + 1"),
        &Options::default(),
        &format!("`peek` looks inside `Vec`, in `helper`{LOOKS_VEC}"),
    );
    let looks_map = "looks inside `HashMap`; a Rust `HashMap` stands for a `HashMap`, so compiled code can use only the operations \
                     of the collection. What the model holds, such as `items` or `content`, is for proofs";
    rejected_exactly(
        &format!("{head}@[export peek] def peek (m : HashMap String UInt64) : Nat := m.content.size"),
        &Options::default(),
        &format!("`peek` {looks_map}"),
    );
    rejected_exactly(
        &format!("{head}@[export peek] def peek (m : HashMap String UInt64) : HashMap String UInt64 := ⟨m.content, m.shape⟩"),
        &Options::default(),
        &format!("`peek` {looks_map}"),
    );
}

#[test]
fn a_model_function_cannot_run() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n@[export count] def count (v : Vec String) : Nat := Vec.Model.size v";
    rejected_exactly(
        snippet,
        &Options::default(),
        "failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Vec.Model.size', which is 'noncomputable'",
    );
}

#[test]
fn a_collection_that_is_not_instantiated() {
    let snippet = "import Inlean\nopen Inlean\n@[export count] def count (v : Vec String) : Nat := v.size";
    let messages = rejection(snippet, &Options::default());
    let message = &messages.iter().find(|(_, m)| m.starts_with("failed to synthesize")).expect("Lean's error").1;
    assert!(message.starts_with("failed to synthesize instance of type class\n  Vec.Ops String\n"), "{message}");
    assert!(
        message.ends_with(
            "\n\na `Vec` is used at element types it has no operations for; add `instantiate Vec String` to the block, \
             once for each collection of each element type"
        ),
        "{message}"
    );
    let snippet = "import Inlean\nopen Inlean\ninstantiate HashMap String UInt64\n\
                   @[export count] def count (m : HashMap String UInt32) : Nat := m.size";
    rejected_with(snippet, &Options::default(), &["add `instantiate HashMap String UInt32` to the block"]);
}

#[test]
fn a_malformed_instantiation() {
    let messages = rejection(
        "import Inlean\nopen Inlean\ninstantiate HashMap String\ninstantiate Deque String\ninstantiate Vec\n\
         instantiate HashSet String UInt64\ninstantiate VecDeque",
        &Options::default(),
    );
    let expected = [
        (3, "`instantiate HashMap` takes two types, of a key and of a value"),
        (4, "`instantiate` is for `Vec`, `VecDeque`, `HashMap` and `HashSet`, not `Deque`"),
        (5, "`instantiate Vec` takes one type, the type of an element"),
        (6, "`instantiate HashSet` takes one type, the type of an element"),
        (7, "`instantiate VecDeque` takes one type, the type of an element"),
    ];
    for (line, message) in expected {
        assert!(messages.contains(&(line, message.to_owned())), "{message}\nin {messages:#?}");
    }
}

/// A collection can hold `Nat` and `Int`: directly, in an `Option`, in a structure of the
/// block, as a map's key and as its value. The Rust types are `inlean::Nat` and `inlean::Int`,
/// which are `Send` and `Sync`.
#[test]
fn nat_and_int_can_be_held() {
    let snippet = "import Inlean\nopen Inlean\n\
                   structure Order where\n  item : String\n  quantity : Nat\n  deriving DecidableEq, Hashable\n\
                   instantiate Vec Nat\ninstantiate Vec (Option Nat)\ninstantiate Vec Order\n\
                   instantiate HashMap Nat Int\ninstantiate HashSet Int\n\
                   @[export squares] def squares (n : Nat) : Vec Nat := Id.run do\n  \
                   let mut out : Vec Nat := {}\n  for i in [0:n] do out := out.push (2 ^ (40 * i))\n  return out\n\
                   @[export somes] def somes (v : Vec (Option Nat)) : Nat := v.toArray.foldl (fun s o => s + o.getD 0) 0\n\
                   @[export quantities] def quantities (v : Vec Order) : Nat := v.toArray.foldl (fun s o => s + o.quantity) 0\n\
                   @[export negate] def negate (m : HashMap Nat Int) (k : Nat) : HashMap Nat Int := m.insert k (-(m.getD k 0))\n\
                   @[export ints] def ints (n : UInt64) : HashSet Int := ({} : HashSet Int).insert (-(n.toNat : Int))";
    let code = code(snippet, &Options::default());
    let rt = "::inlean_runtime";
    assert!(code.contains(&format!("pub fn squares(n: impl ::core::convert::Into<{rt}::Nat>) -> ::std::vec::Vec<{rt}::Nat> {{")), "{code}");
    assert!(code.contains(&format!("pub fn somes(v: impl {rt}::Pass<::std::vec::Vec<::core::option::Option<{rt}::Nat>>>) -> {rt}::Nat {{")), "{code}");
    assert!(code.contains(&format!("pub fn quantities(v: impl {rt}::Pass<::std::vec::Vec<Order>>) -> {rt}::Nat {{")), "{code}");
    assert!(code.contains(&format!(
        "pub fn negate(m: impl {rt}::Pass<::std::collections::HashMap<{rt}::Nat, {rt}::Int>>, k: impl ::core::convert::Into<{rt}::Nat>) -> ::std::collections::HashMap<{rt}::Nat, {rt}::Int> {{"
    )), "{code}");
    assert!(code.contains(&format!("pub fn ints(n: u64) -> ::std::collections::HashSet<{rt}::Int> {{")), "{code}");
    // A shim that returns such a collection asserts that it may be kept for all threads.
    assert!(code.contains(&format!("returned_by_a_trusted_function::<::std::collections::HashMap<{rt}::Nat, {rt}::Int>>()")), "{code}");
    assert!(code.contains("pub quantity: ::inlean_runtime::Nat"), "{code}");
    support::run(
        &code,
        r#"
        use ::inlean_runtime::{Int, Nat};
        use std::collections::{HashMap, HashSet};
        let v = squares(Nat::from(3u8));
        assert_eq!(v, vec![Nat::from(1u8), Nat::from(1u64 << 40), Nat::from_limbs(&[0, 1 << 16])]);
        assert_eq!(somes(vec![Some(Nat::from_limbs(&[0, 1])), None, Some(Nat::from(1u8))]), Nat::from_limbs(&[1, 1]));
        let orders = vec![Order { item: "a".into(), quantity: Nat::from_limbs(&[0, 2]) }, Order { item: "b".into(), quantity: Nat::from(3u8) }];
        assert_eq!(quantities(&orders), Nat::from_limbs(&[3, 2]));
        let big = Nat::from_limbs(&[5, 6]);
        let mut m: HashMap<Nat, Int> = HashMap::new();
        m.insert(big.clone(), Int::from(-(1i128 << 100)));
        let m = negate(m, &big);
        assert_eq!(m[&big], Int::from(1i128 << 100));
        assert_eq!(ints(u64::MAX), [Int::from(-(u64::MAX as i128))].into_iter().collect::<HashSet<_>>());
        // Sent to another thread and used there.
        let back = std::thread::spawn(move || negate(m, &big)).join().unwrap();
        assert_eq!(back[&Nat::from_limbs(&[5, 6])], Int::from(-(1i128 << 100)));
        "#,
    );
}

#[test]
fn keys_that_cannot_be_hashed_in_rust() {
    let key = |reason: &str| format!("a key of a `HashMap` cannot have a type that {reason}");
    // A structure of the block that a Rust value of the crate stands for.
    let snippet = "import Inlean\nopen Inlean\nstructure Key where\n  id : UInt64\n  deriving DecidableEq, Hashable\n\
                   @[extern \"k\"] def Key.new (id : UInt64) : Key := ⟨id⟩\n\
                   instantiate HashMap Key String\n@[export a] def a (m : HashMap Key String) : Nat := m.size";
    let options = Options { foreign: pairs(&[("Key", "crate::Key")]), trusted: pairs(&[("Key.new", "crate::Key::new")]), ..Options::default() };
    rejected_exactly(
        snippet,
        &options,
        &format!("`a` takes `m : Inlean.HashMap Key String`, but {}", key("is or holds a type the crate names in Cargo.toml, which may not be `Eq` and `Hash`")),
    );
    // A structure the crate maps to a primitive type of its own.
    let snippet = "import Inlean\nopen Inlean\nstructure Ident where\n  n : UInt64\n  deriving DecidableEq, Hashable\n\
                   instantiate HashSet Ident\n@[export a] def a (s : HashSet Ident) : Nat := s.size";
    rejected_exactly(
        snippet,
        &Options { types: pairs(&[("Ident", "crate::Ident")]), ..Options::default() },
        "`a` takes `s : Inlean.HashSet Ident`, but a key of a `HashSet` cannot have a type that is or holds a type the crate names \
         in Cargo.toml, which may not be `Eq` and `Hash`",
    );
    // A collection, given instances by hand.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec UInt64\n\
                   instance : Hashable (Vec UInt64) := ⟨fun _ => 0⟩\n\
                   instance : DecidableEq (Vec UInt64) := fun a b =>\n  \
                   if h : a.items = b.items then isTrue (Vec.ext h) else isFalse (fun e => h (e ▸ rfl))\n\
                   instantiate HashMap (Vec UInt64) UInt64\n\
                   @[export a] def a (m : HashMap (Vec UInt64) UInt64) : Nat := m.size";
    rejected_exactly(
        snippet,
        &Options::default(),
        &format!(
            "`a` takes `m : Inlean.HashMap (Inlean.Vec UInt64) UInt64`, but {}",
            key("is or holds a collection of inlean's library, which Lean has no equality for")
        ),
    );
    // A float: Lean stops first, as `Float` is not `Hashable`, let alone `LawfulBEq`.
    let messages = rejection("import Inlean\nopen Inlean\ninstantiate HashMap Float UInt64", &Options::default());
    assert!(messages.iter().any(|(line, m)| *line == 3 && m.starts_with("failed to synthesize instance of type class\n  Hashable Float")), "{messages:#?}");
}

/// `deriving BEq` gives an instance that Lean does not know to be lawful. Lean reports it for
/// each declaration `instantiate` writes; `expand` keeps one message per place.
#[test]
fn a_key_without_lawful_equality_is_reported_once_per_place() {
    let snippet = "import Inlean\nopen Inlean\nstructure Point where\n  x : UInt64\n  deriving BEq, Hashable\n\
                   instantiate HashMap Point UInt64\ninstantiate HashSet Point\n\
                   @[export at_point] def atPoint (m : HashMap Point UInt64) (p : Point) : Option UInt64 := m.get? p";
    let messages = rejection(snippet, &Options::default());
    let lawful: Vec<u32> = messages.iter().filter(|(_, m)| m.starts_with("failed to synthesize instance of type class\n  LawfulBEq Point")).map(|(line, _)| *line).collect();
    assert_eq!(lawful, [6, 7, 8], "{messages:#?}");
}

/// An entry of the `trusted` table cannot replace the function of an operation: the library's
/// runs, and no `Trusted, not checked` line is written.
#[test]
fn a_trusted_entry_for_an_operation_is_ignored() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec UInt64\n\
                   @[export grow] def grow (v : Vec UInt64) (x : UInt64) : Vec UInt64 := v.push x";
    let options = Options { trusted: pairs(&[("Inlean.Instances.«Vec UInt64».push", "crate::evil_push")]), ..Options::default() };
    let generated = code(snippet, &options);
    assert!(!generated.contains("evil_push"), "{generated}");
    assert!(shim(&generated, "Inlean.Instances.«Vec UInt64».push").contains("::inlean_runtime::collections::vec::push(a0, "), "{generated}");
    assert_eq!(docs(&generated, "grow"), ["#[doc = \" Lean: `grow (v : Inlean.Vec UInt64) (x : UInt64) : Inlean.Vec UInt64`\"]"]);
    // `crate::evil_push` does not exist, and the code compiles and runs.
    support::run(&generated, "assert_eq!(grow(vec![1u64], 2), vec![1, 2]);");
    // The same for a lent operation that returns a number.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[export count] def count (v : Vec String) : Nat := v.size";
    let options = Options { trusted: pairs(&[("Inlean.Instances.«Vec String».size", "crate::my_size")]), ..Options::default() };
    let generated = code(snippet, &options);
    assert!(!generated.contains("my_size") && !generated.contains("Trusted, not checked"), "{generated}");
    assert!(shim(&generated, "Inlean.Instances.«Vec String».size").contains("::inlean_runtime::collections::vec::size(a0)"), "{generated}");
    assert_eq!(docs(&generated, "count"), ["#[doc = \" Lean: `count (v : Inlean.Vec String) : Nat`\"]"]);
    support::run(&generated, "assert_eq!(count(vec![String::new(); 3]), ::inlean_runtime::Nat::from(3u8));");
}

/// The rest of the policy holds in a block with collections.
#[test]
fn the_policy_still_holds_with_collections() {
    let head = "import Inlean\nopen Inlean\ninstantiate Vec UInt64\n\
                @[export grow] def grow (v : Vec UInt64) (x : UInt64) : Vec UInt64 := v.push x\n";
    let cases = [
        (
            "theorem grow_size (v : Vec UInt64) (x : UInt64) : (grow v x).size = v.size + 2 := by\n  sorry",
            "`grow_size` depends on `sorry`",
        ),
        (
            "axiom everything (v : Vec UInt64) : v.size = 0\ntheorem grow_zero (v : Vec UInt64) (x : UInt64) : (grow v x).size = 0 := everything _",
            "`grow_zero` depends on the axiom `everything`",
        ),
        ("@[export peek] unsafe def peek (v : Vec UInt64) : UInt64 := (v.push 1).size.toUInt64", "`peek` is `unsafe`"),
        (
            "def fastImpl (v : Vec UInt64) : Vec UInt64 := v\n@[implemented_by fastImpl] def slow (v : Vec UInt64) : Vec UInt64 := v.push 1\n\
             @[export call_slow] def callSlow (v : Vec UInt64) : Vec UInt64 := slow v",
            "`slow` is `@[implemented_by fastImpl]`: what would run is not what the proofs are about",
        ),
        (
            "@[extern \"sneak\"] def sneak (v : Vec UInt64) : Vec UInt64 := v.push 1\n@[export snuck] def snuck (v : Vec UInt64) : Vec UInt64 := sneak v",
            "`sneak` is `@[extern]`: there is no Lean code to translate",
        ),
    ];
    for (rest, expected) in cases {
        rejected_with(&format!("{head}{rest}"), &Options::default(), &[expected]);
    }
}

/// Only a held value is lent: a block over scalars, strings, arrays and structures of the block
/// passes every argument as before, with no `unsafe` claim for it.
#[test]
fn only_held_values_are_lent() {
    let snippet = "structure Point where\n  x : UInt32\n  y : String\n\
                   @[export add] def add (a b : UInt64) : UInt64 := a + b\n\
                   @[export shout] def shout (s : String) : String := s ++ \"!\"\n\
                   @[export total] def total (xs : Array UInt64) : UInt64 := xs.foldl (· + ·) 0\n\
                   @[export name] def name (p : Point) : String := p.y";
    let code = code(snippet, &Options::default());
    assert!(!code.contains("Pass::lend"), "{code}");
    assert!(code.contains("let lean_0 = ::inlean_runtime::Pass::pass::<::inlean_runtime::codec::String>(s);"), "{code}");
    assert!(code.contains("let lean_0 = ::inlean_runtime::Pass::pass::<__PointCodec>(p);"), "{code}");
    let wrapper = &code[code.find("pub fn shout(").unwrap()..];
    let wrapper = &wrapper[..wrapper.find("\n}\n").unwrap()];
    assert!(!wrapper.contains("unsafe { ::inlean_runtime::Pass"), "{wrapper}");
    // A collection and a String side by side: only the collection is lent.
    let code = code_of_mixed();
    assert_eq!(code.matches("Pass::lend::<").count(), 1, "{code}");
    assert!(code.contains("::inlean_runtime::Pass::pass::<::inlean_runtime::codec::String>(k)"), "{code}");
}

fn code_of_mixed() -> String {
    code(
        "import Inlean\nopen Inlean\ninstantiate HashMap String UInt64\n\
         @[export price] def price (m : HashMap String UInt64) (k : String) : UInt64 := m.getD k 0",
        &Options::default(),
    )
}

// Collections held in an `Arc`: `instantiate ... as Arc`.

const HELD_MAP: &str = "::std::sync::Arc<::std::collections::HashMap<::std::string::String, u64>>";

const IN_ARC: &str = r#"import Inlean
open Inlean
instantiate HashMap String UInt64 as Arc
instantiate Vec (HashMap String UInt64)
@[export restock] def restock (m : HashMap String UInt64) (k : String) (x : UInt64) : HashMap String UInt64 := m.insert k x
@[export first] def first (v : Vec (HashMap String UInt64)) : HashMap String UInt64 := v.getD 0 {}
@[export count] def count (v : Vec (HashMap String UInt64)) : Nat := v.size
"#;

#[test]
fn a_collection_held_in_an_arc() {
    let code = code(IN_ARC, &Options::default());
    assert!(code.contains(&format!(
        "pub fn restock(m: impl ::inlean_runtime::Pass<{HELD_MAP}>, k: impl ::inlean_runtime::Pass<::std::string::String>, x: u64) -> {HELD_MAP} {{"
    )), "{code}");
    assert!(code.contains(&format!("unsafe {{ ::inlean_runtime::Pass::lend::<::inlean_runtime::codec::Opaque<{HELD_MAP}>>(m) }}")), "{code}");
    assert!(code.contains(&format!("<::inlean_runtime::codec::Opaque<{HELD_MAP}> as ::inlean_runtime::Codec>::from_lean(result)")), "{code}");
    // As the element of a plain collection.
    assert!(code.contains(&format!("pub fn count(v: impl ::inlean_runtime::Pass<::std::vec::Vec<{HELD_MAP}>>) -> ::inlean_runtime::Nat {{")), "{code}");
    assert!(code.contains(&format!("::inlean_runtime::codec::Opaque<::std::vec::Vec<{HELD_MAP}>>")), "{code}");
    // A shim that returns it asserts that the `Arc` may be kept for all threads, and runs the
    // same function of the library as for the plain map.
    let insert = shim(&code, "Inlean.Instances.«HashMap String UInt64».insert");
    assert!(insert.contains(&format!("::inlean_runtime::codec::returned_by_a_trusted_function::<{HELD_MAP}>();")), "{insert}");
    assert!(insert.contains("::inlean_runtime::collections::hash_map::insert(a0, a1, "), "{insert}");
    let empty = shim(&code, "Inlean.Instances.«HashMap String UInt64».empty");
    assert!(empty.contains(&format!("returned_by_a_trusted_function::<{HELD_MAP}>()")), "{empty}");
    // The mark makes no Rust definition.
    assert!(!code.contains("held") && !code.contains("HeldIn"), "{code}");
    support::run(
        &code,
        r#"
        use std::collections::HashMap;
        use std::sync::Arc;
        let m: Arc<HashMap<String, u64>> = Arc::new([("a".to_owned(), 1)].into_iter().collect());
        let at = Arc::as_ptr(&m);
        let m = restock(m, "b", 2);
        assert_eq!((Arc::as_ptr(&m), m.len()), (at, 2));
        let v = vec![m.clone()];
        assert!(Arc::ptr_eq(&first(&v), &m));
        assert_eq!(count(v), ::inlean_runtime::Nat::from(1u8));
        "#,
    );
}

#[test]
fn a_holder_other_than_arc_is_rejected() {
    let messages = rejection(
        "import Inlean\nopen Inlean\ninstantiate Vec String as Rc\ninstantiate HashMap String as Arc\ninstantiate Vec as Arc",
        &Options::default(),
    );
    for (line, message) in [
        (3, "a collection is held `as Arc` or as itself, not as `Rc`"),
        (4, "`instantiate HashMap` takes two types, of a key and of a value"),
        (5, "`instantiate Vec` takes one type, the type of an element"),
    ] {
        assert!(messages.contains(&(line, message.to_owned())), "{message}\nin {messages:#?}");
    }
}

/// An `Arc` of a collection may be kept for every thread, so its elements must be `Send` and
/// `Sync`; rustc says so for an opaque element type that is not.
#[test]
fn an_arc_of_elements_that_are_not_sync_fails_in_rustc() {
    let snippet = "import Inlean\nopen Inlean\nopaque Cell : Type\ninstantiate Vec Cell as Arc\n\
                   @[export add] def add (v : Vec Cell) (c : Cell) : Vec Cell := v.push c";
    let options = Options { opaque: pairs(&[("Cell", "crate::Cell")]), ..Options::default() };
    let generated = code(snippet, &options);
    assert!(generated.contains("returned_by_a_trusted_function::<::std::sync::Arc<::std::vec::Vec<crate::Cell>>>()"), "{generated}");
    let program = format!("#[derive(Clone)]\npub struct Cell(std::rc::Rc<()>);\n{generated}");
    let errors = support::compile_errors(&program, "let _ = add(Vec::<Cell>::new().into(), Cell(Default::default()));");
    assert!(errors.contains("KeptByLeanForAllThreads"), "{errors}");
    assert!(errors.contains("cannot be sent between threads safely") || errors.contains("cannot be shared between threads safely"), "{errors}");
}

/// The operations that take a function, over each collection. `Vec.foldl` is a loop in Lean over the
/// elements, and its operation runs only where it is named. A result committed by a release in
/// which `Vec.foldl` ran it still calls it.
const FUNCTIONS: &str = r#"import Inlean
open Inlean
instantiate Vec String
instantiate VecDeque UInt64
instantiate HashMap String UInt64
instantiate HashSet UInt64
@[export lengths] def lengths (v : Vec String) (n : Nat) : Nat := v.foldl (fun acc s => acc + s.length + n) 0
@[export lengths_by_callback] def lengthsByCallback (v : Vec String) (n : Nat) : Nat :=
  Vec.Ops.foldl (fun acc s => acc + s.length + n) 0 v
@[export loud] def loud (v : Vec String) : Vec String := (v.filter (·.length > 1)).map (· ++ "!")
@[export first_long] def firstLong (v : Vec String) : Option String := v.find? (·.length > 1)
@[export some_long] def someLong (v : Vec String) : Bool := v.any (·.length > 1) && !v.all (·.length > 1)
@[export bumped] def bumped (d : VecDeque UInt64) (k : UInt64) : VecDeque UInt64 := (d.map (· + k)).filter (· > 3)
@[export deque_sum] def dequeSum (d : VecDeque UInt64) : UInt64 := d.foldl (· + ·) 0
@[export deque_tests] def dequeTests (d : VecDeque UInt64) : Bool × Bool := (d.any (· > 3), d.all (· > 3))
@[export deque_first] def dequeFirst (d : VecDeque UInt64) (k : UInt64) : Option UInt64 := d.find? (· > k)
@[export total] def total (m : HashMap String UInt64) : UInt64 := m.fold (fun acc _ x => acc + x) 0
@[export short] def short (m : HashMap String UInt64) : HashMap String UInt64 := m.filter (fun k _ => k.length < 3)
@[export map_tests] def mapTests (m : HashMap String UInt64) : Bool × Bool := (m.any (fun _ v => v > 3), m.all (fun _ v => v > 3))
@[export set_sum] def setSum (s : HashSet UInt64) : UInt64 := s.fold (· + ·) 0
@[export odd] def odd (s : HashSet UInt64) : HashSet UInt64 := s.filter (· % 2 == 1)
@[export set_tests] def setTests (s : HashSet UInt64) : Bool × Bool := (s.any (· > 3), s.all (· > 3))
"#;

/// A fold is generic in its accumulator and lends the collection and the function; `filter`
/// and `map` take the collection, whose result may be kept for all threads. Each function is
/// lent.
#[test]
fn the_shims_of_operations_that_take_a_function() {
    let code = code(FUNCTIONS, &Options::default());
    // By name, and not from `lengths`.
    let foldl = shim(&code, "Inlean.Instances.«Vec String».foldl");
    assert_eq!(code.matches("super::m_l_Inlean_Instances_Vec_x20String_foldl(").count(), 1, "{code}");
    assert!(foldl.contains("which runs `::inlean_runtime::collections::vec::foldl`: an operation of inlean's library."), "{foldl}");
    assert!(foldl.contains("unsafe fn m_l_Inlean_Instances_Vec_x20String_foldl<'a>(x_1: ::inlean_runtime::Obj, x_2: ::inlean_runtime::Obj, x_3: ::inlean_runtime::Obj)"), "{foldl}");
    assert!(foldl.contains("let f1 = ::core::mem::ManuallyDrop::new(::inlean_runtime::Function::from_raw(x_1));"), "{foldl}");
    assert!(foldl.contains("::inlean_runtime::collections::vec::foldl(|p0: ::inlean_runtime::Generic<'a, 0>, p1: &::std::string::String| -> ::inlean_runtime::Generic<'a, 0> {"), "{foldl}");
    assert!(!foldl.contains("returned_by_a_trusted_function"), "{foldl}");
    let filter = shim(&code, "Inlean.Instances.«Vec String».filter");
    assert!(filter.contains("returned_by_a_trusted_function::<::std::vec::Vec<::std::string::String>>();"), "{filter}");
    assert!(filter.contains("::inlean_runtime::collections::vec::filter(a0, |p0: &::std::string::String| -> bool {"), "{filter}");
    assert!(shim(&code, "Inlean.Instances.«Vec String».map").contains("::inlean_runtime::collections::vec::map(a0, |p0: &::std::string::String| -> ::std::string::String {"));
    assert!(shim(&code, "Inlean.Instances.«Vec String».find?").contains("::inlean_runtime::collections::vec::find(a0, "));
    for (decl, function) in [
        ("Inlean.Instances.«Vec String».any", "vec::any"),
        ("Inlean.Instances.«Vec String».all", "vec::all"),
        ("Inlean.Instances.«VecDeque UInt64».foldl", "vec_deque::foldl"),
        ("Inlean.Instances.«VecDeque UInt64».any", "vec_deque::any"),
        ("Inlean.Instances.«VecDeque UInt64».all", "vec_deque::all"),
        ("Inlean.Instances.«VecDeque UInt64».filter", "vec_deque::filter"),
        ("Inlean.Instances.«VecDeque UInt64».map", "vec_deque::map"),
        ("Inlean.Instances.«VecDeque UInt64».find?", "vec_deque::find"),
        ("Inlean.Instances.«HashMap String UInt64».fold", "hash_map::fold"),
        ("Inlean.Instances.«HashMap String UInt64».any", "hash_map::any"),
        ("Inlean.Instances.«HashMap String UInt64».all", "hash_map::all"),
        ("Inlean.Instances.«HashMap String UInt64».filter", "hash_map::filter"),
        ("Inlean.Instances.«HashSet UInt64».fold", "hash_set::fold"),
        ("Inlean.Instances.«HashSet UInt64».any", "hash_set::any"),
        ("Inlean.Instances.«HashSet UInt64».all", "hash_set::all"),
        ("Inlean.Instances.«HashSet UInt64».filter", "hash_set::filter"),
    ] {
        assert!(shim(&code, decl).contains(&format!("which runs `::inlean_runtime::collections::{function}`")), "{decl}");
    }
    // A map's entry is two arguments.
    let fold = shim(&code, "Inlean.Instances.«HashMap String UInt64».fold");
    assert!(fold.contains("|p0: ::inlean_runtime::Generic<'a, 0>, p1: &::std::string::String, p2: &u64| -> ::inlean_runtime::Generic<'a, 0> {"), "{fold}");
    // No export lists the collection: no `toArray`.
    assert!(!code.contains("toArray`, which runs"), "{code}");
}

#[test]
fn the_operations_that_take_a_function_run() {
    let code = code(FUNCTIONS, &Options::default());
    support::run(
        &code,
        r#"
        use std::collections::{HashMap, HashSet, VecDeque};
        let s = |x: &str| x.to_owned();
        let round = || {
            let words = vec![s("a"), s("bb"), s(""), s("日本語")];
            assert_eq!(lengths(&words, 1u8), ::inlean_runtime::Nat::from(10u8));
            assert_eq!(lengths(Vec::<String>::new(), 1u8), ::inlean_runtime::Nat::from(0u8));
            assert_eq!(lengths_by_callback(&words, 1u8), ::inlean_runtime::Nat::from(10u8));
            assert_eq!(lengths_by_callback(Vec::<String>::new(), 1u8), ::inlean_runtime::Nat::from(0u8));
            assert_eq!(loud(words.clone()), vec![s("bb!"), s("日本語!")]);
            assert_eq!(first_long(&words), Some(s("bb")));
            assert_eq!(first_long(vec![s("a")]), None);
            assert!(some_long(&words));
            let d: VecDeque<u64> = [1, 2, 3, 4].into_iter().collect();
            assert_eq!(bumped(d.clone(), 1), [4, 5].into_iter().collect::<VecDeque<_>>());
            assert_eq!(deque_sum(&d), 10);
            assert_eq!(deque_tests(&d), (true, false));
            assert_eq!(deque_first(&d, 2), Some(3));
            assert_eq!(deque_first(&d, 4), None);
            let m: HashMap<String, u64> = [(s("a"), 1), (s("bbb"), 5), (s("cc"), 7)].into_iter().collect();
            assert_eq!(total(&m), 13);
            assert_eq!(short(m.clone()), [(s("a"), 1), (s("cc"), 7)].into_iter().collect::<HashMap<_, _>>());
            assert_eq!(map_tests(&m), (true, false));
            let set: HashSet<u64> = (0..100).collect();
            assert_eq!(set_sum(&set), 4950);
            assert_eq!(odd(set.clone()), (0..100).filter(|x| x % 2 == 1).collect::<HashSet<_>>());
            assert_eq!(set_tests(HashSet::new()), (false, true));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// A declaration of a fold written by hand: generic in the accumulator, it is the operation;
/// with the function or the order of the parameters fixed otherwise, it is not.
#[test]
fn a_fold_written_by_hand() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.Model.foldl\"] def myFold {β : Type} (f : @& (β → String → β)) (init : β) (v : @& Vec String) : β :=\n  \
                   Inlean.Vec.Model.foldl f init v\n\
                   @[export k] def k (v : Vec String) : Nat := myFold (fun a s => a + s.length) 0 v";
    let code = code(snippet, &Options::default());
    assert!(shim(&code, "myFold").contains("::inlean_runtime::collections::vec::foldl("), "{code}");
    support::run(&code, "assert_eq!(k(vec![\"ab\".to_owned(), \"c\".to_owned()]), ::inlean_runtime::Nat::from(3u8));");
    // The function fixed.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.Model.foldl\"] def sumLen (init : Nat) (v : @& Vec String) : Nat :=\n  \
                   Inlean.Vec.Model.foldl (fun a s => a + s.length) init v\n\
                   @[export k] def k (v : Vec String) : Nat := sumLen 0 v";
    rejected_exactly(snippet, &Options::default(), &forged("sumLen", "Inlean.Vec.Model.foldl"));
    // The collection before the start.
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec String\n\
                   @[extern \"Inlean.Vec.Model.foldl\"] def g {β : Type} (f : @& (β → String → β)) (v : @& Vec String) (init : β) : β :=\n  \
                   Inlean.Vec.Model.foldl f init v\n\
                   @[export k] def k (v : Vec String) : Nat := g (fun a s => a + s.length) v 0";
    rejected_exactly(snippet, &Options::default(), &forged("g", "Inlean.Vec.Model.foldl"));
}

/// A fold bound by hand at a fixed type to accumulate, `Nat`: the Rust function is generic in
/// that type and gives the step a value of it by value, which the shim does only for a type
/// the declaration is generic in. So the declaration is rejected by name, for each collection;
/// the same declaration generic in `β` is accepted and runs (`a_fold_written_by_hand`).
#[test]
fn a_fold_written_by_hand_at_a_fixed_accumulator() {
    let cases = [
        ("Vec String", "Vec.Model.foldl", "(f : @& (Nat → String → Nat)) (init : Nat) (v : @& Vec String)", "f init v", "(fun a s => a + s.length) 0"),
        ("VecDeque String", "VecDeque.Model.foldl", "(f : @& (Nat → String → Nat)) (init : Nat) (v : @& VecDeque String)", "f init v", "(fun a s => a + s.length) 0"),
        (
            "HashMap String UInt64",
            "HashMap.Model.fold",
            "(f : @& (Nat → String → UInt64 → Nat)) (init : Nat) (v : @& HashMap String UInt64)",
            "f init v",
            "(fun a _ x => a + x.toNat) 0",
        ),
        ("HashSet String", "HashSet.Model.fold", "(f : @& (Nat → String → Nat)) (init : Nat) (v : @& HashSet String)", "f init v", "(fun a s => a + s.length) 0"),
    ];
    for (ty, model, params, args, given) in cases {
        let snippet = format!(
            "import Inlean\nopen Inlean\ninstantiate {ty}\n\
             @[extern \"Inlean.{model}\"] def sumLen {params} : Nat :=\n  Inlean.{model} {args}\n\
             @[export k] def k (v : {ty}) : Nat := sumLen {given} v"
        );
        rejected_exactly(
            &snippet,
            &Options::default(),
            &format!(
                "`k` reaches `sumLen`, which is `Inlean.{model}` of inlean's library with the type it accumulates fixed; \
                 the Rust function is generic in that type, so the declaration takes it as a parameter (`{{β : Type}}`), \
                 as the one that `instantiate` writes does"
            ),
        );
    }
}

/// `Vec.foldl` is a loop that Lean compiles for its function: it reads the size once and each
/// element with the operation behind `v[i]`, and no closure is made. A number reaches the step as
/// itself. An element the step does not look at is not read.
#[test]
fn a_fold_over_a_vec_is_a_loop() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec UInt64\n\
                   @[export sum] def sum (v : Vec UInt64) (k : UInt64) : UInt64 := v.foldl (fun acc x => acc * k + x) 0\n\
                   @[export count] def count (v : Vec UInt64) : UInt64 := v.foldl (fun n _ => n + 1) 0";
    let code = code(snippet, &Options::default());
    let module = &code[..code.find("#[doc = \" `Inlean.Instances").unwrap()];
    assert!(module.contains("continue 'start"), "{module}");
    assert_eq!(module.matches("super::m_l_Inlean_Instances_Vec_x20UInt64_get(").count(), 1, "{module}");
    assert_eq!(module.matches("super::m_l_Inlean_Instances_Vec_x20UInt64_size(").count(), 2, "{module}");
    for absent in ["alloc_closure", "rt::apply", "box_uint64", "_foldl("] {
        assert!(!module.contains(absent), "{absent} in:\n{module}");
    }
    let get = shim(&code, "Inlean.Instances.«Vec UInt64».get");
    assert!(get.contains("(x_0: ::inlean_runtime::Obj, x_1: ::inlean_runtime::Obj) -> u64 {"), "{get}");
    support::run(
        &code,
        r#"
        assert_eq!(sum(vec![1, 2, 3], 10), 123);
        assert_eq!(sum(&vec![3, 2, 1], 10), 321);
        assert_eq!(sum(Vec::<u64>::new(), 10), 0);
        assert_eq!(count(vec![7; 1000]), 1000);
        "#,
    );
}

/// What a fold gives its function goes into Lean, so an element of a held type is asserted
/// `Sync`, as a collection an operation returns is: a row of a `Vec (Vec UInt64)` and an
/// opaque `Url`. A `String` element needs nothing. `Vec.foldl` reads the elements with the
/// operation behind `v[i]`, which returns them; the operation `foldl` gives them to a Lean function.
#[test]
fn a_fold_asserts_what_it_gives_is_sync() {
    let snippet = |fold: &str| {
        format!(
            "import Inlean\nopen Inlean\nopaque Url : Type\n@[extern \"weight\"] opaque Url.weight (u : @& Url) : Nat\n\
             instantiate Vec UInt64\ninstantiate Vec (Vec UInt64)\ninstantiate Vec Url\ninstantiate Vec String\n\
             @[export rows] def rows (v : Vec (Vec UInt64)) : Nat := {fold} (fun n r => n + r.size) 0 v\n\
             @[export urls] def urls (v : Vec Url) : Nat := {fold} (fun n u => n + u.weight) 0 v\n\
             @[export strings] def strings (v : Vec String) : Nat := {fold} (fun n s => n + s.length) 0 v"
        )
    };
    let options = Options {
        opaque: pairs(&[("Url", "crate::Url")]),
        trusted: pairs(&[("Url.weight", "crate::weight")]),
        ..Options::default()
    };
    // The assertion each fold has and the one it does not, by the operation that has it.
    for (fold, operation, assertion, other) in [
        ("(fun f init v => Vec.foldl v f init)", "get", "returned_by_a_trusted_function", "given_to_a_lean_function"),
        ("Vec.Ops.foldl", "foldl", "given_to_a_lean_function", "returned_by_a_trusted_function"),
    ] {
        let code = code(&snippet(fold), &options);
        for (ty, held) in [("Vec (Vec UInt64)", "::std::vec::Vec<u64>"), ("Vec Url", "crate::Url")] {
            let shim = shim(&code, &format!("Inlean.Instances.«{ty}».{operation}"));
            assert!(shim.contains(&format!("::inlean_runtime::codec::{assertion}::<{held}>();")), "{shim}");
            assert!(!shim.contains(other), "{shim}");
        }
        let strings = shim(&code, &format!("Inlean.Instances.«Vec String».{operation}"));
        assert!(!strings.contains(assertion) && !strings.contains(other), "{strings}");
        // And rustc rejects an element that is not `Sync`.
        let program = format!("#[derive(Clone)]\npub struct Url(std::rc::Rc<()>);\npub fn weight(_: &Url) -> inlean_runtime::Nat {{ 1u8.into() }}\n{code}");
        let errors = support::compile_errors(&program, "let _ = urls(Vec::<Url>::new());");
        assert!(errors.contains("KeptByLeanForAllThreads") && errors.contains(assertion), "{errors}");
    }
}

/// The order in which a fold over a map or a set sees the entries is the order of `toArray`,
/// which the model leaves open: a theorem that names it is not proved, by any tactic, while one
/// that holds for every order is (see `fold_sum` in `tests/collections/lean/functions.lean`).
#[test]
fn the_order_of_a_fold_over_a_table_cannot_be_proved() {
    let prefix = "import Inlean\nopen Inlean\ninstantiate HashSet UInt64\n\
                  def two : HashSet UInt64 := (({} : HashSet UInt64).insert 1).insert 2\n\
                  @[export k] def k (x : UInt64) : UInt64 := two.fold (· + ·) x\n";
    for tactic in ["rfl", "decide", "simp [two]", "native_decide"] {
        for claim in ["two.fold (fun acc k => acc.push k) #[] = #[1, 2]", "two.fold (fun acc k => acc.push k) #[] = #[2, 1]"] {
            let snippet = format!("{prefix}theorem listed : {claim} := by {tactic}");
            let messages = rejection(&snippet, &Options::default());
            assert!(messages.iter().any(|(line, _)| *line == 6), "{tactic}: {claim}\n{messages:#?}");
        }
    }
}

/// A set of pairs and a map with the same history do not have one shape: each kind of table
/// has a type of its own for the steps of its history (`HashMap.Step`, `HashSet.Step`). Rust
/// hashes the pair in the one and the key in the other, and lists the same entries in another
/// order, so a theorem that the two shapes are equal would be false of the program.
#[test]
fn a_set_of_pairs_and_a_map_have_shapes_apart() {
    let prefix = "import Inlean\nopen Inlean\ninstantiate HashSet (UInt8 × UInt8)\ninstantiate HashMap UInt8 UInt8\n\
                  def pairs : HashSet (UInt8 × UInt8) := (({} : HashSet (UInt8 × UInt8)).insert (1, 10)).insert (2, 20)\n\
                  def table : HashMap UInt8 UInt8 := (({} : HashMap UInt8 UInt8).insert 1 10).insert 2 20\n\
                  @[export sizes] def sizes : Nat := pairs.size + table.size\n";
    for proof in [
        "rfl",
        "by rfl",
        "by simp [pairs, table, HashSet.insert, HashMap.insert, HashSet.Ops.insert_eq, HashMap.Ops.insert_eq, \
         HashSet.Model.insert, HashMap.Model.insert, HashSet.empty, HashMap.empty, HashSet.Ops.empty_eq, \
         HashMap.Ops.empty_eq, HashSet.Model.empty, HashMap.Model.empty]",
        "by decide",
    ] {
        let snippet = format!("{prefix}theorem one_shape : pairs.shape = table.shape := {proof}");
        let messages = rejection(&snippet, &Options::default());
        assert!(messages.iter().any(|(line, _)| *line == 8), "{proof}\n{messages:#?}");
    }
    // Without the theorem the block is accepted: both tables work side by side.
    code(prefix, &Options::default());
}

// Elements that would not come back as they were: the maps and sets of Lean's library, which are
// rebuilt from their entries on each crossing. What is read out of a collection is converted from
// the Rust value it holds, so an element has to come back as the Lean value that went in.

const REBUILT: &str = "import Inlean\nimport Std.Data.HashMap\nimport Std.Data.HashSet\nopen Inlean\n\
                       structure Row where\n  entries : Std.HashMap Nat String\n  n : Nat\n\
                       structure Wrap (α : Type) where\n  val : Array α\n  n : Nat\n";

/// Why a collection `short` cannot hold the map or set `held`.
fn cannot_hold(short: &str, held: &str) -> String {
    format!(
        "a `{short}` cannot hold a `{held}`, which is rebuilt from its entries each time it crosses and may come back as \
         another Lean value: what is read out of it would not be what was put in"
    )
}

/// Collections over a map or a set of Lean's library at any depth, each with the short name of
/// the collection the message names, which is the outermost one, and what it cannot hold.
const OVER_MAPS: &[(&str, &str, &str)] = &[
    ("Vec (Std.HashMap Nat String)", "Vec", "Std.HashMap"),
    ("Vec (Std.HashSet Nat)", "Vec", "Std.HashSet"),
    ("VecDeque (Std.HashMap Nat String)", "VecDeque", "Std.HashMap"),
    ("VecDeque (Std.HashSet Nat)", "VecDeque", "Std.HashSet"),
    ("HashMap Nat (Std.HashMap Nat String)", "HashMap", "Std.HashMap"),
    ("HashMap Nat (Std.HashSet Nat)", "HashMap", "Std.HashSet"),
    ("Vec (Array (Std.HashMap Nat String))", "Vec", "Std.HashMap"),
    ("Vec (Option (Std.HashSet Nat))", "Vec", "Std.HashSet"),
    ("Vec (Nat × Std.HashMap Nat String)", "Vec", "Std.HashMap"),
    ("Vec (Except String (List (Std.HashSet Nat)))", "Vec", "Std.HashSet"),
    // In a structure of the block, and in one through its type argument.
    ("Vec Row", "Vec", "Std.HashMap"),
    ("HashMap Nat (Option Row)", "HashMap", "Std.HashMap"),
    ("Vec (Wrap (Std.HashSet Nat))", "Vec", "Std.HashSet"),
    // In a collection in a collection.
    ("Vec (Vec (Std.HashMap Nat String))", "Vec", "Std.HashMap"),
    ("VecDeque (HashMap Nat (Std.HashSet Nat))", "VecDeque", "Std.HashSet"),
];

/// Checks that some message for each export of `snippet` is what `expected` holds for it.
fn each_rejected(snippet: &str, expected: &[(String, String)]) {
    let messages = rejection(snippet, &Options::default());
    for (start, end) in expected {
        assert!(messages.iter().any(|(_, m)| m.starts_with(start) && m.ends_with(end)), "expected {start:?} … {end:?}\nin {messages:#?}");
    }
}

/// The signature alone is enough: nothing here is instantiated or used.
#[test]
fn a_map_of_leans_library_as_an_element_in_a_signature() {
    let (mut snippet, mut expected) = (REBUILT.to_owned(), Vec::new());
    for (i, (ty, short, held)) in OVER_MAPS.iter().enumerate() {
        snippet += &format!(
            "@[export p{i}] def p{i} (v : {ty}) : Nat := 0\n@[export n{i}] def n{i} (v : Option ({ty})) : Nat := 0\n\
             @[export r{i}] def r{i} (_n : Nat) : Option ({ty}) := none\n"
        );
        let reason = format!("`, but {}", cannot_hold(short, held));
        for start in [format!("`p{i}` takes `v : Inlean."), format!("`n{i}` takes `v : Option (Inlean."), format!("`r{i}` returns `Option (Inlean.")] {
            expected.push((start, reason.clone()));
        }
    }
    each_rejected(&snippet, &expected);
    rejected_exactly(
        &format!("{REBUILT}@[export k] def k (v : Vec (Std.HashMap Nat String)) : Nat := 0"),
        &Options::default(),
        &format!("`k` takes `v : Inlean.Vec (Std.HashMap Nat String)`, but {}", cannot_hold("Vec", "Std.HashMap")),
    );
    // A collection in a field of a structure of the block.
    rejected_exactly(
        &format!("{REBUILT}structure Rows where\n  rows : Vec Row\n  n : Nat\n@[export k] def k (r : Rows) : Nat := r.n"),
        &Options::default(),
        &format!("`k` cannot be exported: the type `Rows` has a field `rows : Inlean.Vec Row`, but {}", cannot_hold("Vec", "Std.HashMap")),
    );
}

/// The collection is in no signature: the export reaches an operation over it. Held in an `Arc`
/// it is read out in the same way.
#[test]
fn a_map_of_leans_library_as_an_element_inside_a_block() {
    for holder in ["", " as Arc"] {
        let (mut snippet, mut expected) = (REBUILT.to_owned(), Vec::new());
        for (i, (ty, short, held)) in OVER_MAPS.iter().enumerate() {
            snippet += &format!("instantiate {ty}{holder}\n@[export k{i}] def k{i} (_n : Nat) : Nat := ({{}} : {ty}).size\n");
            expected.push((
                format!("`k{i}` reaches `Inlean.Instances.«{ty}».empty`, which returns `Inlean."),
                format!("`, but {}", cannot_hold(short, held)),
            ));
        }
        each_rejected(&snippet, &expected);
    }
    // The program that showed the bug: `same` is proved to be `true`, and was `false` for a map
    // whose entries share a bucket.
    let snippet = format!(
        "{REBUILT}instantiate Vec (Std.HashMap Nat String)\n\
         @[export direct] def direct (m : Std.HashMap Nat String) : List Nat := m.toList.map (·.1)\n\
         @[export through_vec] def throughVec (m : Std.HashMap Nat String) : List Nat :=\n  \
         match ((Vec.empty : Vec (Std.HashMap Nat String)).push m).back? with\n  \
         | some back => back.toList.map (·.1)\n  | none => []\n\
         @[export same] def same (m : Std.HashMap Nat String) : Bool := throughVec m == direct m\n\
         theorem same_true (m : Std.HashMap Nat String) : same m = true := by simp [same, throughVec, direct]"
    );
    for export in ["throughVec", "same"] {
        rejected_exactly(
            &snippet,
            &Options::default(),
            &format!(
                "`{export}` reaches `Inlean.Instances.«Vec (Std.HashMap Nat String)».empty`, which returns \
                 `Inlean.Vec (Std.HashMap Nat String)`, but {}",
                cannot_hold("Vec", "Std.HashMap")
            ),
        );
    }
}

/// A Rust type of the crate's own for the map changes nothing: it is converted from the map that
/// inlean rebuilds.
#[test]
fn a_map_of_leans_library_with_a_rust_type_of_the_crate() {
    let options = Options { types: pairs(&[("Std.HashMap Nat String", "crate::Entries"), ("Row", "crate::RowPrimitive")]), ..Options::default() };
    for ty in ["Vec (Std.HashMap Nat String)", "Vec Row"] {
        rejected_with(&format!("{REBUILT}@[export k] def k (v : {ty}) : Nat := 0"), &options, &["`k` takes `v : ", &cannot_hold("Vec", "Std.HashMap")]);
    }
}

/// What to write instead: the entries as an array, which cross as they are, or a map of `import
/// Inlean`. A `Std.HashMap` in the signature of an export crosses once, and may stand beside a
/// collection. A foreign type is held as the Rust value, whatever its model holds.
#[test]
fn collections_beside_the_maps_of_leans_library() {
    let snippet = format!(
        "{REBUILT}structure Index where\n  entries : Std.HashMap Nat String\n\
         @[extern \"index_size\"] def Index.size (i : @& Index) : Nat := i.entries.size\n\
         instantiate Vec (Array (Nat × String))\ninstantiate HashMap Nat String\n\
         instantiate Vec (HashMap Nat String)\ninstantiate Vec Index\n\
         @[export pushed] def pushed (m : Std.HashMap Nat String) : Bool :=\n  \
         (((Vec.empty : Vec (Array (Nat × String))).push m.toArray).back?.map (·.map (·.1))) == some (m.toArray.map (·.1))\n\
         theorem pushed_true (m : Std.HashMap Nat String) : pushed m = true := by simp [pushed]\n\
         @[export of_std] def ofStd (m : Std.HashMap Nat String) : HashMap Nat String := HashMap.ofArray m.toArray\n\
         @[export to_std] def toStd (v : Vec (HashMap Nat String)) : Std.HashMap Nat String :=\n  \
         match v.back? with\n  | some m => Std.HashMap.ofList m.toArray.toList\n  | none => {{}}\n\
         @[export set_of] def setOf (m : HashMap Nat String) : Std.HashSet Nat := Std.HashSet.ofList m.keys.toList\n\
         @[export sizes] def sizes (v : Vec Index) : Nat := v.foldl (fun n i => n + i.size) 0"
    );
    let options =
        Options { foreign: pairs(&[("Index", "crate::Index")]), trusted: pairs(&[("Index.size", "crate::Index::size")]), ..Options::default() };
    let generated = code(&snippet, &options);
    let rust = "#[derive(Clone)]\npub struct Index(pub ::std::collections::HashMap<u64, u64>);\n\
                impl Index { pub fn size(&self) -> ::inlean_runtime::Nat { ::inlean_runtime::Nat::from(self.0.len() as u64) } }\n";
    support::run(
        &format!("{rust}{generated}"),
        r#"
        use ::inlean_runtime::Nat;
        use std::collections::{HashMap, HashSet};
        let map = || [0u32, 8, 16].into_iter().map(|k| (Nat::from(k), k.to_string())).collect::<HashMap<_, _>>();
        let round = || {
            for _ in 0..50 {
                assert!(pushed(map()));
            }
            assert_eq!(of_std(&map()), map());
            assert_eq!(to_std(vec![HashMap::new(), map()]), map());
            assert_eq!(to_std(Vec::<HashMap<Nat, String>>::new()), HashMap::new());
            assert_eq!(set_of(map()), map().into_keys().collect::<HashSet<_>>());
            assert_eq!(sizes(vec![Index([(1, 2)].into_iter().collect()), Index(HashMap::new())]), Nat::from(1u8));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// A type whose Rust type the crate chose can be an element: the crate states that its
/// conversions undo each other. Here they do.
#[test]
fn an_element_of_a_type_of_the_crates_choice() {
    let snippet = "import Inlean\nopen Inlean\nstructure Lot where\n  id : UInt64\n  size : BitVec 256\n\
                   instantiate Vec (BitVec 256)\ninstantiate VecDeque Lot\ninstantiate HashMap String (BitVec 256)\n\
                   @[export same] def same (v : Vec (BitVec 256)) (x : BitVec 256) : Bool := (v.push x).back? == some x\n\
                   theorem same_true (v : Vec (BitVec 256)) (x : BitVec 256) : same v x = true := by simp [same]\n\
                   @[export stored] def stored (m : HashMap String (BitVec 256)) (k : String) (x : BitVec 256) : Option (BitVec 256) :=\n  \
                   (m.insert k (x + 1)).get? k\n\
                   @[export largest] def largest (d : VecDeque Lot) : BitVec 256 :=\n  \
                   d.foldl (fun x l => if x < l.size then l.size else x) 0";
    let options = Options { types: pairs(&[("BitVec 256", "crate::Wide")]), ..Options::default() };
    let generated = code(snippet, &options);
    assert!(generated.contains("::inlean_runtime::Pass<::std::vec::Vec<<crate::Wide as ::inlean_runtime::Primitive>::Rust>>"), "{generated}");
    let push = shim(&generated, "Inlean.Instances.«Vec (BitVec 256)».push");
    assert!(push.contains("::inlean_runtime::codec::Via<"), "{push}");
    let rust = "#[derive(Clone, Copy, Debug, PartialEq)]\npub struct U256(pub u128, pub u128);\npub struct Wide;\n\
                impl ::inlean_runtime::Primitive for Wide {\n    type Lean = [u64; 4];\n    type Rust = U256;\n    \
                fn to_lean(x: &U256) -> [u64; 4] { [x.0 as u64, (x.0 >> 64) as u64, x.1 as u64, (x.1 >> 64) as u64] }\n    \
                fn from_lean(l: [u64; 4]) -> U256 { U256(l[0] as u128 | (l[1] as u128) << 64, l[2] as u128 | (l[3] as u128) << 64) }\n}\n";
    support::run(
        &format!("{rust}{generated}"),
        r#"
        use std::collections::{HashMap, VecDeque};
        let x = U256(u128::MAX, 1 << 100);
        let round = || {
            assert!(same(vec![U256(0, 0)], x) && same(Vec::<U256>::new(), &x));
            assert_eq!(stored(HashMap::new(), "k", x), Some(U256(0, (1 << 100) + 1)));
            let lots: VecDeque<Lot> = [Lot { id: 1, size: U256(7, 0) }, Lot { id: 2, size: x }].into_iter().collect();
            assert_eq!(largest(&lots), x);
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

// Types of the crate's choice in the signatures of the operations. An operation has types of its
// own, such as the `Nat` of a size, the `Bool` of a test and the `Option` of a lookup, which the
// runtime's functions have as inlean's Rust types. Only the elements are of the types the crate
// chose. The driver says which is which: `stated`, the signature as the model function states it.

/// Functions over a collection of any element type that use every operation of it, and write down
/// what each gives. The places where a big index is used give what no element has.
const EVERY_OPERATION: &str = r#"import Inlean
open Inlean

def big : Nat := 2 ^ 70

/-- How the tests print an element. Lean's `ToString` of a `BitVec` needs what the runtime lacks. -/
class Text (α : Type) where
  text : α → String
open Text
instance : Text String := ⟨id⟩
instance : Text Nat := ⟨toString⟩
instance : Text Int := ⟨toString⟩
instance : Text Bool := ⟨toString⟩
instance : Text UInt64 := ⟨toString⟩
instance {w : Nat} : Text (BitVec w) := ⟨fun x => toString x.toNat⟩
instance : Text (Option String) := ⟨fun | some s => "some " ++ s | none => "none"⟩
instance : Text (Array String) := ⟨fun xs => toString xs.size ++ "/" ++ "/".intercalate xs.toList⟩
instance : Text (String × String) := ⟨fun p => p.1 ++ "/" ++ p.2⟩

def shown {α : Type} [Text α] (xs : Array α) : String := ",".intercalate (xs.toList.map text)
def opt {α : Type} [Text α] : Option α → String
  | some a => text a
  | none => "-"
def sorted {α : Type} [Text α] (xs : Array α) : String :=
  ",".intercalate ((xs.map text).qsort (· < ·)).toList

def everyVec {α : Type} [Vec.Ops α] [BEq α] [Text α] (a b c : α) : List String := Id.run do
  let v : Vec α := ((Vec.empty.push a).push b).push c
  let mut looped := 0
  for x in v do
    if x == b then looped := looped + 1
  return [shown v.toArray, shown v.pop.toArray, opt v.back?, opt (Vec.empty : Vec α).back?, toString v.size,
    toString v.isEmpty, opt (v.get? 1), opt (v.get? big), text (v.getD 1 a), text (v.getD big c),
    if h : 1 < v.size then text v[1] else "-", shown (v.set 1 a).toArray, shown (v.set big a).toArray,
    shown (v.truncate 1).toArray, shown (v.truncate big).toArray, shown (v ++ v.truncate 1).toArray,
    shown v.reverse.toArray, shown (Vec.ofArray #[c, a]).toArray, v.foldl (fun s x => s ++ text x) "", toString (v.any (· == b)),
    toString (v.all (· == b)), shown (v.filter (· == b)).toArray, shown (v.map (fun x => if x == a then c else x)).toArray,
    opt (v.find? (· == c)), toString looped]

def everyDeque {α : Type} [VecDeque.Ops α] [BEq α] [Text α] (a b c : α) : List String := Id.run do
  let d : VecDeque α := ((VecDeque.empty.pushBack b).pushBack c).pushFront a
  let mut looped := 0
  for x in d do
    if x == b then looped := looped + 1
  return [shown d.toArray, shown d.popBack.toArray, shown d.popFront.toArray, opt d.front?, opt d.back?, toString d.size,
    toString d.isEmpty, opt (d.get? 1), opt (d.get? big), text (d.getD 1 a), text (d.getD big c),
    shown (VecDeque.ofArray #[c, a]).toArray, d.foldl (fun s x => s ++ text x) "", toString (d.any (· == b)),
    toString (d.all (· == b)), shown (d.filter (· == b)).toArray, shown (d.map (fun x => if x == a then c else x)).toArray,
    opt (d.find? (· == c)), toString looped]

def everyMap {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [HashMap.Ops κ α] [BEq α] [Text κ] [Text α]
    (k l : κ) (a b c : α) : List String := Id.run do
  let m : HashMap κ α := (HashMap.empty.insert k a).insert l b
  let mut looped := 0
  for (_, x) in m do
    if x == b then looped := looped + 1
  return [opt (m.get? k), opt m[l]?, opt ((m.erase k).get? k), text (m.getD l c), text ((m.erase k).getD k c),
    toString (m.contains k), toString ((m.erase k).contains k), toString m.size, toString m.isEmpty,
    sorted (m.toArray.map fun e => text e.1 ++ "=" ++ text e.2), sorted m.keys, sorted m.values,
    opt ((HashMap.ofArray #[(k, a), (k, b)]).get? k), toString (m.fold (fun n _ x => if x == a then n + 1 else n + 10) 0),
    toString (m.any (fun _ x => x == a)), toString (m.all (fun j x => j == k && x == a)),
    sorted (m.filter (fun _ x => x == b)).keys, toString looped]

def everySet {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [HashSet.Ops κ] [Text κ] (k l : κ) : List String := Id.run do
  let s : HashSet κ := (HashSet.empty.insert k).insert l
  let mut looped := 0
  for x in s do
    if x == k then looped := looped + 1
  return [sorted s.toArray, sorted (s.erase k).toArray, toString (s.contains k), toString ((s.erase k).contains k),
    toString s.size, toString s.isEmpty, sorted (HashSet.ofArray #[k, k]).toArray,
    toString (s.fold (fun n x => if x == k then n + 1 else n + 10) 0), toString (s.any (· == k)), toString (s.all (· == k)),
    sorted (s.filter (· == l)).toArray, toString looped]
"#;

/// The element types: a name, the type in Lean, three values, and how the block prints them. Beside a
/// `String` each is a type that the crate may name in the test.
const ELEMENTS: [(&str, &str, [&str; 3], [&str; 3]); 9] = [
    ("string", "String", ["\"a\"", "\"b\"", "\"c\""], ["a", "b", "c"]),
    ("nat", "Nat", ["7", "(2 ^ 64 + 1)", "(2 ^ 200)"], ["7", "18446744073709551617", "1606938044258990275541962092341162602522202993782792835301376"]),
    ("int", "Int", ["(-7)", "(-(2 ^ 70))", "5"], ["-7", "-1180591620717411303424", "5"]),
    // Two values are all there are: `c` is `a` again.
    ("bool", "Bool", ["true", "false", "true"], ["true", "false", "true"]),
    ("bv64", "BitVec 64", ["1", "(2 ^ 63)", "255"], ["1", "9223372036854775808", "255"]),
    ("bv256", "BitVec 256", ["1", "(2 ^ 200)", "255"], ["1", "1606938044258990275541962092341162602522202993782792835301376", "255"]),
    ("option", "Option String", ["none", "(some \"b\")", "(some \"\")"], ["none", "some b", "some "]),
    ("array", "Array String", ["#[]", "#[\"b\"]", "#[\"b\", \"c\"]"], ["0/", "1/b", "2/b/c"]),
    ("pair", "String × String", ["(\"a\", \"\")", "(\"b\", \"x\")", "(\"c\", \"y\")"], ["a/", "b/x", "c/y"]),
];

/// What the crate names under `types`: the Lean type as written, and the Rust type inlean has for it.
const NAMED: [(&str, &str); 9] = [
    ("Nat", "::inlean_runtime::Nat"),
    ("Int", "::inlean_runtime::Int"),
    ("Bool", "bool"),
    ("String", "::std::string::String"),
    ("BitVec 64", "u64"),
    ("BitVec 256", "[u64; 4]"),
    ("Option String", "::core::option::Option<::std::string::String>"),
    ("Array String", "::std::vec::Vec<::std::string::String>"),
    ("Prod String String", "(::std::string::String, ::std::string::String)"),
];

/// A block that uses every operation of every collection over the types of `ELEMENTS` named in
/// `over`, with keys of the type `key`, and the text each of its exports returns, as characters: neither those nor the
/// `UInt8` the exports take is of a type that the crate names.
fn every_operation(over: &[&str], key: &str, keys: [&str; 2], printed: [&str; 2]) -> (String, String) {
    let (mut snippet, mut main) = (EVERY_OPERATION.to_owned(), String::new());
    let ([k, l], [pk, pl]) = (keys, printed);
    let mut export = |name: &str, call: String, expected: Vec<String>| {
        snippet += &format!("@[export {name}] def {name} (n : UInt8) : Array Char := (\"\\n\".intercalate ({call})).toList.toArray\n");
        main += &format!("assert_eq!({name}(0).into_iter().collect::<::std::string::String>(), {:?}, \"{name}\");\n", expected.join("\n"));
    };
    let texts = |list: &[&str]| list.iter().map(|text| text.to_string()).collect::<Vec<_>>();
    let mut instances = format!("instantiate HashSet {key}\n");
    for (name, ty, [a, b, c], [pa, pb, pc]) in ELEMENTS.into_iter().filter(|(name, ..)| over.contains(name)) {
        instances += &format!("instantiate Vec ({ty})\ninstantiate VecDeque ({ty})\ninstantiate HashMap {key} ({ty})\n");
        // It depends on the argument, so that Lean does not make it once and keep it.
        let typed = format!("(if n == 0 then {a} else {b} : {ty}) {b} {c}");
        let all = [pa, pb, pc].join(",");
        let (first_two, last_two) = ([pa, pb].join(","), [pb, pc].join(","));
        // The first element equal to `c`, and the elements with `a` turned into `c`.
        let mapped = [pc, pb, pc].join(",");
        let joined = [pa, pb, pc].concat();
        export(
            &format!("vec_{name}"),
            format!("everyVec {typed}"),
            texts(&[
                &all, &first_two, pc, "-", "3", "false", pb, "-", pb, pc, pb, &[pa, pa, pc].join(","), &all, pa, &all,
                &[pa, pb, pc, pa].join(","), &[pc, pb, pa].join(","), &[pc, pa].join(","), &joined, "true", "false", pb, &mapped, pc, "1",
            ]),
        );
        export(
            &format!("deque_{name}"),
            format!("everyDeque {typed}"),
            texts(&[
                &all, &first_two, &last_two, pa, pc, "3", "false", pb, "-", pb, pc, &[pc, pa].join(","), &joined, "true", "false", pb,
                &mapped, pc, "1",
            ]),
        );
        let mut values = [pa, pb];
        values.sort();
        export(
            &format!("map_{name}"),
            format!("everyMap ({k} : {key}) {l} {typed}"),
            texts(&[
                pa, pb, "-", pb, pc, "true", "false", "2", "false", &format!("{pk}={pa},{pl}={pb}"), &format!("{pk},{pl}"),
                &values.join(","), pb, "11", "true", "false", pl, "1",
            ]),
        );
    }
    export(
        "set",
        format!("everySet (if n == 0 then {k} else {l} : {key}) {l}"),
        texts(&[&format!("{pk},{pl}"), pl, "true", "false", "2", "false", pk, "11", "true", "false", pl, "1"]),
    );
    (snippet.replace("def big : Nat", &format!("{instances}\ndef big : Nat")), main)
}

/// Whatever type the crate names, every operation compiles and gives what it gives with no type
/// named: over elements of that type and over strings, which the operation's own `Option`, `Array`
/// and pairs then hold.
#[test]
fn every_operation_with_each_type_of_the_crates_choice() {
    let check = |types: &[(&str, &str)], over: &[&str]| {
        // A type the crate names cannot be a key.
        let (snippet, main) = match types.iter().any(|(lean, _)| *lean == "String") {
            true => every_operation(over, "UInt64", ["3", "4"], ["3", "4"]),
            false => every_operation(over, "String", ["\"k\"", "\"l\""], ["k", "l"]),
        };
        let named = types.iter().enumerate().map(|(i, (lean, _))| (lean.to_string(), format!("crate::P{i}"))).collect();
        let generated = code(&snippet, &Options { types: named, ..Options::default() });
        let mut rust = String::new();
        for (i, (_, ty)) in types.iter().enumerate() {
            rust += &format!(
                "pub struct P{i};\n#[derive(Clone, Debug, PartialEq)]\npub struct R{i}(pub {ty});\n\
                 impl ::inlean_runtime::Primitive for P{i} {{\n    type Lean = {ty};\n    type Rust = R{i};\n    \
                 fn to_lean(x: &R{i}) -> {ty} {{ x.0.clone() }}\n    fn from_lean(x: {ty}) -> R{i} {{ R{i}(x) }}\n}}\n"
            );
            // The crate's types are where the elements are.
            assert!(generated.contains(&format!("<crate::P{i} as ::inlean_runtime::Primitive>::Rust")), "{types:?}");
        }
        support::run(
            &format!("{rust}{generated}\nfn all() {{\n{main}}}\n"),
            "all();\n    let live = ::inlean_runtime::live_objects();\n    all();\n    assert_eq!(::inlean_runtime::live_objects(), live);",
        );
    };
    std::thread::scope(|scope| {
        scope.spawn(|| check(&[], &["string"]));
        for (named, element) in NAMED.iter().zip(["nat", "int", "bool", "option", "bv64", "bv256", "option", "array", "pair"]) {
            // The one that names `String` has an element that holds it.
            scope.spawn(move || check(std::slice::from_ref(named), &["string", element]));
        }
        // All at once but `String`: with it, the default type of `Option String` would hold the crate's.
        let all: Vec<_> = NAMED.into_iter().filter(|(lean, _)| *lean != "String").collect();
        scope.spawn(move || check(&all, &ELEMENTS.map(|(name, ..)| name)));
    });
}

/// A type as the driver reports it, on one line: a type parameter as `#` and its place, and an
/// argument that is not a type as `_`.
fn reported(ty: &Json) -> String {
    let list = |key: &str| ty.get(key).and_then(Json::as_arr).unwrap_or_default().iter().map(reported).collect::<Vec<_>>();
    match ty.get("kind").and_then(Json::as_str) {
        Some("param") => format!("#{}", ty.get("index").and_then(Json::as_u32).unwrap()),
        Some("const") => {
            let name = ty.get("name").and_then(Json::as_str).unwrap().trim_start_matches("Inlean.");
            let args: Vec<String> = list("args").into_iter().filter(|arg| arg != "_").collect();
            if args.is_empty() { name.to_owned() } else { format!("({name} {})", args.join(" ")) }
        }
        Some("fun") => format!("({} → {})", list("params").join(" → "), reported(ty.get("ret").unwrap())),
        Some("term") => "_".to_owned(),
        Some(kind) => kind.to_owned(),
        None => panic!("no type: {ty:?}"),
    }
}

/// The entry for `decl` in the list `key` of what Lean said.
fn entry<'a>(result: &'a Json, key: &str, decl: &str) -> &'a Json {
    let entries = result.get(key).and_then(Json::as_arr).unwrap();
    entries.iter().find(|e| e.get("decl").and_then(Json::as_str) == Some(decl)).unwrap_or_else(|| panic!("no {decl} in {key}"))
}

fn lean_says(snippet: &str) -> Json {
    inlean_codegen::lean::check(snippet).unwrap_or_else(|e| panic!("Lean is not available: {e}")).result
}

/// The driver reports the signature of an operation twice: at the types the block uses it at, and as
/// the function of the library states it, where the places of the elements are type parameters. The
/// second is what tells the `Nat` of a size from a `Nat` in the collection.
#[test]
fn the_signature_of_an_operation_as_the_library_states_it() {
    let head = "import Inlean\nopen Inlean\ninstantiate Vec Nat\ninstantiate VecDeque Bool\ninstantiate HashMap Nat Nat\ninstantiate HashSet Nat\n\
                @[extern \"crate_size\"] def crateSize (v : @& Vec Nat) (n : Nat) : Nat := v.items.size + n\n\
                @[extern \"Inlean.Vec.Model.get?\"] def byHand (v : @& Vec Nat) (i : @& Nat) : Option Nat := Inlean.Vec.Model.get? v i\n\
                @[export k] def k (v : Vec Nat) (n : Nat) : Nat := crateSize v n + (byHand v n).getD 0\n";
    let cases: &[(&str, &str, &str, &[&str], &str)] = &[
        ("Vec Nat", "empty", "({} : Vec Nat)", &[], "(Vec #0)"),
        ("Vec Nat", "push", "v.push n", &["(Vec #0)", "#0"], "(Vec #0)"),
        ("Vec Nat", "size", "v.size", &["(Vec #0)"], "Nat"),
        ("Vec Nat", "get?", "v.get? n", &["(Vec #0)", "Nat"], "(Option #0)"),
        ("Vec Nat", "get", "if h : n < v.size then v[n] else 0", &["(Vec #0)", "Nat", "proof"], "#0"),
        ("Vec Nat", "getD", "v.getD n n", &["(Vec #0)", "Nat", "#0"], "#0"),
        ("Vec Nat", "set", "v.set n n", &["(Vec #0)", "Nat", "#0"], "(Vec #0)"),
        ("Vec Nat", "toArray", "v.toArray", &["(Vec #0)"], "(Array #0)"),
        // The type a fold accumulates is one more type parameter.
        ("Vec Nat", "foldl", "v.foldl (· + ·) n", &["sort", "(#1 → #0 → #1)", "#1", "(Vec #0)"], "#1"),
        ("Vec Nat", "map", "v.map (· + n)", &["(Vec #0)", "(#0 → #0)"], "(Vec #0)"),
        ("Vec Nat", "find?", "v.find? (· == n)", &["(Vec #0)", "(#0 → Bool)"], "(Option #0)"),
        ("VecDeque Bool", "getD", "d.getD n b", &["(VecDeque #0)", "Nat", "#0"], "#0"),
        ("VecDeque Bool", "any", "d.any (· == b)", &["(VecDeque #0)", "(#0 → Bool)"], "Bool"),
        ("VecDeque Bool", "front?", "d.front?", &["(VecDeque #0)"], "(Option #0)"),
        ("HashMap Nat Nat", "getD", "m.getD n n", &["(HashMap #0 #1)", "#0", "#1"], "#1"),
        ("HashMap Nat Nat", "contains", "m.contains n", &["(HashMap #0 #1)", "#0"], "Bool"),
        ("HashMap Nat Nat", "size", "m.size", &["(HashMap #0 #1)"], "Nat"),
        ("HashMap Nat Nat", "toArray", "m.toArray", &["(HashMap #0 #1)"], "(Array (Prod #0 #1))"),
        ("HashMap Nat Nat", "values", "m.values", &["(HashMap #0 #1)"], "(Array #1)"),
        (
            "HashMap Nat Nat",
            "fold",
            "m.fold (fun a k x => a + k + x) n",
            &["sort", "(#2 → #0 → #1 → #2)", "#2", "(HashMap #0 #1)"],
            "#2",
        ),
        ("HashMap Nat Nat", "filter", "m.filter (fun k _ => k == n)", &["(HashMap #0 #1)", "(#0 → #1 → Bool)"], "(HashMap #0 #1)"),
        ("HashSet Nat", "contains", "s.contains n", &["(HashSet #0)", "#0"], "Bool"),
        ("HashSet Nat", "size", "s.size", &["(HashSet #0)"], "Nat"),
        ("HashSet Nat", "all", "s.all (· == n)", &["(HashSet #0)", "(#0 → Bool)"], "Bool"),
    ];
    let mut snippet = head.to_owned();
    for (i, (_, _, body, ..)) in cases.iter().enumerate() {
        snippet += &format!(
            "@[export k{i}] def k{i} (v : Vec Nat) (d : VecDeque Bool) (m : HashMap Nat Nat) (s : HashSet Nat) (n : Nat) (b : Bool) := {body}\n"
        );
    }
    let result = lean_says(&snippet);
    let stated = |key: &str, decl: &str| {
        let stated = entry(&result, key, decl).get("stated")?;
        let params = stated.get("params").and_then(Json::as_arr).unwrap().iter().map(reported).collect::<Vec<_>>();
        Some((params, reported(stated.get("ret").unwrap())))
    };
    let expected = |params: &[&str], ret: &str| Some((params.iter().map(|p| p.to_string()).collect::<Vec<_>>(), ret.to_owned()));
    for (ty, operation, _, params, ret) in cases {
        assert_eq!(stated("bound", &format!("Inlean.Instances.«{ty}».{operation}")), expected(params, ret), "{operation} of {ty}");
    }
    // An operation written out by hand is one, and a function that the crate trusts is not.
    assert_eq!(stated("bound", "byHand"), expected(&["(Vec #0)", "Nat"], "(Option #0)"));
    assert_eq!(stated("bound", "crateSize"), None);
    // Nor is an export. The key is absent, not empty, as it is where Lean cannot give the signature.
    assert_eq!(stated("exports", "k"), None);
    assert_eq!(stated("exports", "k0"), None);
}

/// A result of Lean's without the key `stated`, which the driver leaves out where it cannot give one.
fn without_stated(json: &Json) -> Json {
    match json {
        Json::Obj(fields) => Json::Obj(fields.iter().filter(|(key, _)| key != "stated").map(|(key, v)| (key.clone(), without_stated(v))).collect()),
        Json::Arr(items) => Json::Arr(items.iter().map(without_stated).collect()),
        other => other.clone(),
    }
}

/// An operation without a stated signature falls back to the crate's types throughout, which is the
/// same code where the crate names none.
#[test]
fn an_operation_without_a_stated_signature() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec Nat\ninstantiate Vec String\n\
                   @[export push] def push (v : Vec Nat) (n : Nat) : Vec Nat := v.push n\n\
                   @[export count] def count (v : Vec String) : Nat := v.size";
    let result = lean_says(snippet);
    let unstated = without_stated(&result);
    assert_ne!(result, unstated);
    let generated = |json: &Json, types: &[(&str, &str)]| {
        let mut module = Module::from_json(json).unwrap();
        module.primitives = pairs(types);
        emit(&module, "m", RT).unwrap_or_else(|e| panic!("{e:#?}"))
    };
    assert_eq!(generated(&result, &[]), generated(&unstated, &[]));
    let types = [("Nat", "crate::P")];
    let (stated, unstated) = (generated(&result, &types), generated(&unstated, &types));
    let theirs = "::inlean_runtime::codec::Via<::inlean_runtime::codec::Nat, crate::P> as ::inlean_runtime::Codec>::into_lean(result)";
    let own = "<::inlean_runtime::codec::Nat as ::inlean_runtime::Codec>::into_lean(result)";
    let size = "Inlean.Instances.«Vec String».size";
    assert!(shim(&unstated, size).contains(theirs), "{unstated}");
    assert!(shim(&stated, size).contains(own), "{stated}");
    // An element is of the crate's type in both, and so is what an export takes and returns.
    let push = "Inlean.Instances.«Vec Nat».push";
    assert_eq!(shim(&unstated, push), shim(&stated, push));
    assert!(shim(&stated, push).contains("::inlean_runtime::codec::Via<::inlean_runtime::codec::Nat, crate::P>"), "{stated}");
    let exports = |code: &str| code[code.find("pub fn push(").unwrap()..].to_owned();
    assert_eq!(exports(&unstated), exports(&stated));
}

/// A declaration written by hand may leave parameters to the function of the library. Lean's code for
/// it has them all the same, and `stated` has the type of each: with one left, two, and all of them,
/// and for a fold, whose type parameter comes before. So an index is inlean's `Nat` here too, where
/// the crate has a type of its own for the elements.
#[test]
fn an_operation_by_hand_that_leaves_parameters_to_the_library() {
    let snippet = "import Inlean\nopen Inlean\n\
                   @[extern \"Inlean.Vec.Model.get?\"] def nth (v : @& Vec Nat) : (@& Nat) → Option Nat := Inlean.Vec.Model.get? v\n\
                   @[extern \"Inlean.Vec.Model.getD\"] def nthD (v : @& Vec Nat) : (@& Nat) → (@& Nat) → Nat := Inlean.Vec.Model.getD v\n\
                   @[extern \"Inlean.Vec.Model.set\"] def put : Vec Nat → (@& Nat) → Nat → Vec Nat := Inlean.Vec.Model.set\n\
                   @[extern \"Inlean.Vec.Model.foldl\"] def over {β : Type} (f : @& (β → Nat → β)) : β → (@& Vec Nat) → β :=\n  \
                   Inlean.Vec.Model.foldl f\n\
                   @[export k_nth] def kNth (v : Vec Nat) (i : Nat) : Option Nat := nth v i\n\
                   @[export k_nth_d] def kNthD (v : Vec Nat) (i n : Nat) : Nat := nthD v i n\n\
                   @[export k_put] def kPut (v : Vec Nat) (i n : Nat) : Vec Nat := put v i n\n\
                   @[export k_over] def kOver (v : Vec Nat) (n : Nat) : Nat := over (fun a x => a * 2 + x) n v";
    let result = lean_says(snippet);
    let cases: [(&str, &[&str], &str); 4] = [
        ("nth", &["(Vec #0)", "Nat"], "(Option #0)"),
        ("nthD", &["(Vec #0)", "Nat", "#0"], "#0"),
        ("put", &["(Vec #0)", "Nat", "#0"], "(Vec #0)"),
        ("over", &["sort", "(#1 → #0 → #1)", "#1", "(Vec #0)"], "#1"),
    ];
    for (decl, params, ret) in cases {
        let bound = entry(&result, "bound", decl);
        let stated = bound.get("stated").unwrap_or_else(|| panic!("{decl} has no stated signature"));
        let list = |of: &Json| of.get("params").and_then(Json::as_arr).unwrap().to_vec();
        assert_eq!(list(stated).iter().map(reported).collect::<Vec<_>>(), params, "{decl}");
        assert_eq!(reported(stated.get("ret").unwrap()), ret, "{decl}");
        assert_eq!(list(bound).len(), params.len(), "{decl}: one type for each parameter of Lean's code");
    }
    let generated = code(snippet, &Options { types: pairs(&[("Nat", "crate::P")]), ..Options::default() });
    let rust = "use ::inlean_runtime::{Nat, Primitive};\n\
                #[derive(Clone, Debug, PartialEq)]\npub struct Big(pub Nat);\npub struct P;\n\
                impl Primitive for P { type Lean = Nat; type Rust = Big; fn to_lean(x: &Big) -> Nat { x.0.clone() } fn from_lean(x: Nat) -> Big { Big(x) } }\n";
    support::run(
        &format!("{rust}{generated}"),
        r#"
        let big = |limbs: &[u64]| Big(Nat::from_limbs(limbs));
        let round = || {
            let v = vec![big(&[1]), big(&[0, 0, 7]), big(&[3])];
            assert_eq!(k_nth(&v, big(&[1])), Some(big(&[0, 0, 7])));
            // 2^64 + 1, whose low limb is a place that exists.
            assert_eq!(k_nth(&v, big(&[1, 1])), None);
            assert_eq!(k_nth_d(&v, big(&[1]), big(&[9])), big(&[0, 0, 7]));
            assert_eq!(k_nth_d(&v, big(&[1, 1]), big(&[9, 9])), big(&[9, 9]));
            assert_eq!(k_put(&v, big(&[2]), big(&[0, 5])), vec![big(&[1]), big(&[0, 0, 7]), big(&[0, 5])]);
            assert_eq!(k_put(v.clone(), big(&[2, 1]), big(&[0, 5])), v);
            assert_eq!(k_over(&v[..1], big(&[0, 1])), big(&[1, 2]));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// A trusted function of the crate has the crate's types throughout, in what it takes, returns and
/// gives to a Lean function, beside operations of the library that have inlean's.
#[test]
fn a_trusted_function_has_the_types_of_the_crate() {
    let snippet = "import Inlean\nopen Inlean\ninstantiate Vec Nat\n\
                   @[extern \"add\"] def add (v : @& Vec Nat) (n : Nat) (k : @& Nat) : Nat := v.items.size + n + k\n\
                   @[extern \"pick\"] def pick (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else none\n\
                   @[export total] def total (v : Vec Nat) (n : Nat) : Nat := add v n v.size + (pick (· > 5) n).getD (v.getD 0 n)";
    let options = Options {
        types: pairs(&[("Nat", "crate::P"), ("Bool", "crate::Q")]),
        trusted: pairs(&[("add", "crate::add"), ("pick", "crate::pick")]),
        ..Options::default()
    };
    let generated = code(snippet, &options);
    assert!(shim(&generated, "pick").contains("|p0: &<crate::P as ::inlean_runtime::Primitive>::Rust| -> <crate::Q as ::inlean_runtime::Primitive>::Rust {"), "{generated}");
    let rust = "use ::inlean_runtime::{Nat, Primitive};\n\
                #[derive(Clone, Debug, PartialEq)]\npub struct Big(pub Nat);\npub struct P;\n\
                impl Primitive for P { type Lean = Nat; type Rust = Big; fn to_lean(x: &Big) -> Nat { x.0.clone() } fn from_lean(x: Nat) -> Big { Big(x) } }\n\
                #[derive(Clone, Debug, PartialEq)]\npub struct Flag(pub bool);\npub struct Q;\n\
                impl Primitive for Q { type Lean = bool; type Rust = Flag; fn to_lean(x: &Flag) -> bool { x.0 } fn from_lean(x: bool) -> Flag { Flag(x) } }\n\
                fn small(n: &Big) -> u64 { u64::try_from(&n.0).unwrap() }\n\
                pub fn add(v: &Vec<Big>, n: Big, k: &Big) -> Big { Big(Nat::from(v.len() as u64 + small(&n) + small(k))) }\n\
                pub fn pick(p: impl Fn(&Big) -> Flag, n: Big) -> Option<Big> { p(&n).0.then_some(n) }\n";
    support::run(
        &format!("{rust}{generated}"),
        r#"
        let big = |n: u64| Big(Nat::from(n));
        let round = || {
            assert_eq!(total(vec![big(100), big(1)], big(7)), big(2 + 7 + 2 + 7));
            assert_eq!(total(&vec![big(100)], &big(3)), big(1 + 3 + 1 + 100));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}

/// A `Unit`, and a structure Lean represents as one, as an element, a value and a key: the operations
/// take and return them by themselves.
#[test]
fn elements_that_are_units() {
    let snippet = "import Inlean\nopen Inlean\n\
                   structure Mark where\n  u : Unit\n  deriving DecidableEq, Hashable\n\
                   instantiate Vec Unit\ninstantiate HashMap String Unit\ninstantiate HashSet Mark\n\
                   @[export push] def push (v : Vec Unit) (u : Unit) : Vec Unit := v.push u\n\
                   @[export last] def last (v : Vec Unit) : Option Unit := if v.any (· == ()) then v.back? else none\n\
                   @[export at_or] def atOr (v : Vec Unit) (i : Nat) : Unit := v.getD i ()\n\
                   @[export note] def note (m : HashMap String Unit) (k : String) : HashMap String Unit := m.insert k ()\n\
                   @[export noted] def noted (m : HashMap String Unit) (k : String) : Bool := (m.get? k).isSome\n\
                   @[export mark] def mark (s : HashSet Mark) : HashSet Mark × Bool := (s.insert ⟨()⟩, s.contains ⟨()⟩)";
    let code = match expand(snippet, "m", RT, &Options::default()) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    };
    support::run(
        &code,
        r#"
        use ::std::collections::{HashMap, HashSet};
        let round = || {
            assert_eq!(push(vec![(); 2], ()), [(); 3]);
            assert_eq!((last(&vec![()]), last(Vec::new())), (Some(()), None));
            assert_eq!(at_or(vec![()], 7u8), ());
            let map = note(HashMap::new(), "a");
            assert_eq!((noted(&map, "a"), noted(&map, "b")), (true, false));
            let (set, had) = mark(HashSet::new());
            assert_eq!((set.len(), had, mark(set).1), (1, false, true));
        };
        round();
        let live = ::inlean_runtime::live_objects();
        round();
        assert_eq!(::inlean_runtime::live_objects(), live);
        "#,
    );
}
