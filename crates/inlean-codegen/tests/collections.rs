//! The collections of `import Inlean` through `inlean_codegen::expand` with real Lean: the Rust
//! signatures of exports over them, the codec, the shims of their operations and the kept
//! empty collection, that the generated code compiles and runs, and every rejection with its
//! message: forged operations, code that looks inside a collection or calls a model function,
//! missing and malformed instantiations, element and key types that cannot be held, the maps and
//! sets of Lean's library among them. The trust policy holds in a block with collections as in any
//! other.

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
    // An update takes the map and the key, and the map it returns may be kept for all threads.
    let insert = shim(&code, "Inlean.Instances.«HashMap String UInt64».insert");
    assert!(insert.contains(&format!("::inlean_runtime::codec::returned_by_a_trusted_function::<{MAP}>();")), "{insert}");
    assert!(insert.contains(&format!("let a0 = <::inlean_runtime::codec::Opaque<{MAP}> as ::inlean_runtime::Codec>::from_lean(")), "{insert}");
    assert!(insert.contains("let result = ::inlean_runtime::collections::hash_map::insert(a0, a1, "), "{insert}");
    // A number is passed as itself.
    let push = shim(&code, "Inlean.Instances.«Vec UInt64».push");
    assert!(push.contains("unsafe fn m_l_Inlean_Instances_Vec_x20UInt64_push(x_0: ::inlean_runtime::Obj, x_1: u64) -> ::inlean_runtime::Obj {"), "{push}");
    assert!(push.contains("::inlean_runtime::collections::vec::push(a0, "), "{push}");
    let contains = shim(&code, "Inlean.Instances.«HashSet UInt32».contains");
    assert!(contains.contains("x_1: u32) -> u8 {"), "{contains}");
    assert!(contains.contains("::inlean_runtime::collections::hash_set::contains(a0, "), "{contains}");
    assert!(shim(&code, "Inlean.Instances.«VecDeque String».popFront").contains("::inlean_runtime::collections::vec_deque::pop_front(a0)"));
    assert!(shim(&code, "Inlean.Instances.«HashMap String UInt64».toArray").contains("::inlean_runtime::collections::hash_map::to_array(a0)"));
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

/// The operations that take a function, over each collection.
const FUNCTIONS: &str = r#"import Inlean
open Inlean
instantiate Vec String
instantiate VecDeque UInt64
instantiate HashMap String UInt64
instantiate HashSet UInt64
@[export lengths] def lengths (v : Vec String) (n : Nat) : Nat := v.foldl (fun acc s => acc + s.length + n) 0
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
    let foldl = shim(&code, "Inlean.Instances.«Vec String».foldl");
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

/// What a fold gives its function goes into Lean, so an element of a held type is asserted
/// `Sync`, as a collection an operation returns is: a row of a `Vec (Vec UInt64)` and an
/// opaque `Url`. A `String` element needs nothing.
#[test]
fn a_fold_asserts_what_it_gives_is_sync() {
    let snippet = "import Inlean\nopen Inlean\nopaque Url : Type\n\
                   instantiate Vec UInt64\ninstantiate Vec (Vec UInt64)\ninstantiate Vec Url\ninstantiate Vec String\n\
                   @[export rows] def rows (v : Vec (Vec UInt64)) : Nat := v.foldl (fun n r => n + r.size) 0\n\
                   @[export urls] def urls (v : Vec Url) : Nat := v.foldl (fun n _ => n + 1) 0\n\
                   @[export strings] def strings (v : Vec String) : Nat := v.foldl (fun n s => n + s.length) 0";
    let options = Options { opaque: pairs(&[("Url", "crate::Url")]), ..Options::default() };
    let code = code(snippet, &options);
    let rows = shim(&code, "Inlean.Instances.«Vec (Vec UInt64)».foldl");
    assert!(rows.contains("::inlean_runtime::codec::given_to_a_lean_function::<::std::vec::Vec<u64>>();"), "{rows}");
    assert!(!rows.contains("returned_by_a_trusted_function"), "{rows}");
    let urls = shim(&code, "Inlean.Instances.«Vec Url».foldl");
    assert!(urls.contains("::inlean_runtime::codec::given_to_a_lean_function::<crate::Url>();"), "{urls}");
    let strings = shim(&code, "Inlean.Instances.«Vec String».foldl");
    assert!(!strings.contains("given_to_a_lean_function"), "{strings}");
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
