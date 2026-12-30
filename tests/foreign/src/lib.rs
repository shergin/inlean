//! End-to-end tests of the foreign level: Lean declarations bound to Rust functions of this
//! crate (`[package.metadata.inlean.trusted]` in `Cargo.toml`), and structures and inductive
//! types of the block that Rust values stand for (`[package.metadata.inlean.foreign]`). The
//! trusted functions are here, with the Rust types; the blocks are in `lean/foreign.lean` and
//! in [`threads`]. The assertions are in `tests/`.
//!
//! Each trusted function that has a model computes what the model says for the arguments the
//! tests give it, and the tests compare the two. The held types count the values made, cloned
//! and dropped on the current thread, so that the tests can check which calls clone a value.

use inlean::{Int, Nat};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

/// What the counted types of this crate did on the current thread.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Values made, by a constructor or by `clone`.
    pub creates: usize,
    /// Values made by `clone`.
    pub clones: usize,
    pub drops: usize,
}

thread_local! {
    static COUNTS: Cell<Counts> = const { Cell::new(Counts { creates: 0, clones: 0, drops: 0 }) };
}

/// The counts so far on this thread.
pub fn counts() -> Counts {
    COUNTS.with(Cell::get)
}

fn update(f: impl FnOnce(&mut Counts)) {
    COUNTS.with(|c| {
        let mut counts = c.get();
        f(&mut counts);
        c.set(counts);
    });
}

fn created() {
    update(|c| c.creates += 1);
}

fn cloned() {
    update(|c| {
        c.creates += 1;
        c.clones += 1;
    });
}

fn dropped() {
    update(|c| c.drops += 1);
}

/// The counts since `start`.
pub fn since(start: Counts) -> Counts {
    let now = counts();
    Counts { creates: now.creates - start.creates, clones: now.clones - start.clones, drops: now.drops - start.drops }
}

/// Implements `Clone` and `Drop` for a type so that they count.
macro_rules! counted {
    ($ty:ident { $($field:ident),* }) => {
        impl Clone for $ty {
            fn clone(&self) -> $ty {
                cloned();
                $ty { $($field: self.$field.clone()),* }
            }
        }

        impl Drop for $ty {
            fn drop(&mut self) {
                dropped();
            }
        }
    };
}

/// The low 64 bits of a natural number, as Lean's `Nat.toUInt64` takes them.
fn low_word(n: &Nat) -> u64 {
    n.to_limbs().first().copied().unwrap_or(0)
}

/// A natural number that the tests keep below 2^64.
fn small(n: &Nat) -> u64 {
    u64::try_from(n).expect("the tests keep this number below 2^64")
}

// Scalars.

pub fn mix(a: u32, b: u8, flip: bool, c: char) -> u64 {
    let base = a as u64 * 256 + b as u64;
    (if flip { base ^ 0xFFFF } else { base }).wrapping_add(c as u64)
}

pub fn halve(x: f64) -> f64 {
    x / 2.0
}

/// `a * b / c` in 128 bits.
pub fn mul_div(a: u64, b: u64, c: u64) -> Option<u64> {
    if c == 0 {
        return None;
    }
    u64::try_from(a as u128 * b as u128 / c as u128).ok()
}

/// A lent `BitVec 64` arrives as a reference to a copy of the number.
pub fn high_half(a: &u64) -> u32 {
    (*a >> 32) as u32
}

// `Nat` and `Int`.

/// `n * 2^64`: one more limb, at the bottom.
pub fn shift_word(n: Nat) -> Nat {
    let limbs = n.to_limbs();
    if limbs.is_empty() {
        return n;
    }
    let mut shifted = vec![0];
    shifted.extend(limbs);
    Nat::from_limbs(&shifted)
}

pub fn digit_count(n: &Nat) -> Nat {
    Nat::from(n.to_string().len() as u128)
}

pub fn int_abs(i: &Int) -> Nat {
    i.to_string().trim_start_matches('-').parse().expect("the digits of an integer")
}

// Strings, byte arrays, float arrays and arrays.

pub fn reverse(s: String) -> String {
    s.chars().rev().collect()
}

/// Lean's `String.toUpper` changes only ASCII letters, so this does too.
pub fn shout(text: &str, times: u8) -> String {
    text.to_ascii_uppercase().repeat(times as usize)
}

pub fn checksum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(7u32, |acc, b| acc.wrapping_mul(31).wrapping_add(*b as u32))
}

/// From the left, in the order Lean's `foldl` adds.
pub fn float_sum(xs: &[f64]) -> f64 {
    xs.iter().fold(0.0, |acc, x| acc + x)
}

pub fn double_all(mut xs: Vec<u64>) -> Vec<u64> {
    for x in &mut xs {
        *x = x.wrapping_mul(2);
    }
    xs
}

pub fn longest(xs: &[String]) -> Nat {
    Nat::from(xs.iter().map(|s| s.chars().count()).max().unwrap_or(0) as u128)
}

// `Except` and `Option` results.

pub fn checked_sub(a: u64, b: u64) -> Result<u64, String> {
    if b <= a {
        Ok(a - b)
    } else {
        Err(format!("{a} < {b}"))
    }
}

// A structure of the block, as the generated Rust type.

pub fn point_swap(p: lean::Point) -> lean::Point {
    lean::Point { x: p.y, y: p.x }
}

pub fn point_dot(p: &lean::Point, q: &lean::Point) -> i32 {
    p.x.wrapping_mul(q.x).wrapping_add(p.y.wrapping_mul(q.y))
}

// A proof parameter, which this function does not receive.

pub fn scale(x: u64, k: &Nat) -> u64 {
    x.wrapping_mul(low_word(k))
}

// No parameters, and a function that Lean passes as a closure.

pub fn answer() -> Nat {
    Nat::from(42u8)
}

pub fn step(acc: u64, x: u64) -> u64 {
    acc.wrapping_mul(31).wrapping_add(x)
}

/// The Rust value of `opaque Url : Type`.
#[derive(Debug, PartialEq)]
pub struct Url {
    pub text: String,
}

counted!(Url { text });

impl Url {
    /// Where this value lives: a Rust function bound to a lent parameter sees the caller's own
    /// value when the caller lent it.
    pub fn address(&self) -> u64 {
        std::ptr::from_ref(self) as usize as u64
    }

    pub fn new(text: &str) -> Url {
        created();
        Url { text: text.to_owned() }
    }

    /// What follows `scheme://`, up to the next `/`.
    pub fn host(&self) -> String {
        self.text.split('/').nth(2).unwrap_or("").to_owned()
    }

    /// The text, taken out of the value given up.
    pub fn into_text(mut self) -> String {
        std::mem::take(&mut self.text)
    }

    pub fn hosts(urls: &[Url]) -> Vec<String> {
        urls.iter().map(Url::host).collect()
    }
}

/// The Rust value of `Token`, an opaque type that Rust functions return.
#[derive(Debug, PartialEq)]
pub struct Token {
    pub text: String,
}

counted!(Token { text });

impl Token {
    pub fn new(text: &str) -> Token {
        created();
        Token { text: text.to_owned() }
    }

    pub fn parse(text: &str) -> Token {
        Token::new(text.trim())
    }

    pub fn text(&self) -> String {
        self.text.clone()
    }

    /// The same token with `more` appended, in place.
    pub fn append(mut self, more: &str) -> Token {
        self.text.push_str(more);
        self
    }
}

/// The Rust value of `Shared`, an opaque type that a Rust function with no parameters returns.
#[derive(Clone, Debug, PartialEq)]
pub struct Shared(pub String);

impl Shared {
    pub fn make() -> Shared {
        Shared("made in Rust".to_owned())
    }

    pub fn name(&self) -> String {
        self.0.clone()
    }
}

/// The text of a trusted function's panic: [`Counter::incr`] at the largest count, and
/// [`Counter::add`] past it.
pub const OVERFLOW: &str = "the counter overflows";

/// The Rust value that stands for the structure `Counter` of the block, whose model is a
/// structure over a `Nat`. It agrees with the model below 2^64 and panics at 2^64.
#[derive(Debug, PartialEq)]
pub struct Counter {
    pub n: u64,
}

counted!(Counter { n });

impl Counter {
    /// Where this value lives, as [`Url::address`] says.
    pub fn address(&self) -> u64 {
        std::ptr::from_ref(self) as usize as u64
    }

    pub fn new(n: u64) -> Counter {
        created();
        Counter { n }
    }

    pub fn zero() -> Counter {
        Counter::new(0)
    }

    /// In place: the value given up is the value returned.
    pub fn incr(mut self) -> Counter {
        self.n = self.n.checked_add(1).expect(OVERFLOW);
        self
    }

    pub fn add(mut self, k: &Nat) -> Counter {
        let k = u64::try_from(k).expect(OVERFLOW);
        self.n = self.n.checked_add(k).expect(OVERFLOW);
        self
    }

    pub fn value(&self) -> Nat {
        Nat::from(self.n as u128)
    }

    pub fn same(&self, other: &Counter) -> bool {
        self.n == other.n
    }
}

/// The Rust value of the structure `Account`, whose model has two fields.
#[derive(Debug, PartialEq)]
pub struct Account {
    pub owner: String,
    pub cents: u64,
}

counted!(Account { owner, cents });

impl Account {
    pub fn new(owner: &str, cents: u64) -> Account {
        created();
        Account { owner: owner.to_owned(), cents }
    }

    pub fn open(owner: String) -> Account {
        created();
        Account { owner, cents: 0 }
    }

    pub fn deposit(mut self, cents: u64) -> Account {
        self.cents = self.cents.checked_add(cents).expect("the tests keep balances below 2^64");
        self
    }

    pub fn balance(&self) -> Nat {
        Nat::from(self.cents as u128)
    }

    pub fn holder(&self) -> String {
        self.owner.clone()
    }
}

/// The Rust value of the inductive type `Shape`, whose constructors carry fields.
#[derive(Clone, Debug, PartialEq)]
pub enum Shape {
    Circle(u64),
    Rect(u64, u64),
}

impl Shape {
    pub fn circle(r: Nat) -> Shape {
        Shape::Circle(small(&r))
    }

    pub fn rect(w: Nat, h: Nat) -> Shape {
        Shape::Rect(small(&w), small(&h))
    }

    pub fn size(&self) -> Nat {
        Nat::from(match *self {
            Shape::Circle(r) => r as u128,
            Shape::Rect(w, h) => w as u128 + h as u128,
        })
    }

    pub fn scale(self, k: Nat) -> Shape {
        let k = small(&k);
        let times = |x: u64| x.checked_mul(k).expect("the tests keep sizes below 2^64");
        match self {
            Shape::Circle(r) => Shape::Circle(times(r)),
            Shape::Rect(w, h) => Shape::Rect(times(w), times(h)),
        }
    }
}

/// The Rust value of the structure `Name`, whose model is one `String`.
#[derive(Clone, Debug, PartialEq)]
pub struct Name(pub String);

impl Name {
    pub fn of_string(s: String) -> Name {
        Name(s)
    }

    pub fn length(&self) -> Nat {
        Nat::from(self.0.chars().count() as u128)
    }

    pub fn greet(&self) -> String {
        format!("hello, {}", self.0)
    }
}

/// The Rust value of `Memo`, whose model holds a function and another structure.
#[derive(Clone, Debug, PartialEq)]
pub struct Memo(pub u64);

impl Memo {
    pub fn new(seed: u64) -> Memo {
        Memo(seed)
    }

    /// `seed + k`, wrapping as `UInt64` does.
    pub fn get(&self, k: u64) -> u64 {
        self.0.wrapping_add(k)
    }
}

/// The Rust value of `Registry`, whose model holds a map of functions and a list of names.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Registry(pub HashMap<String, u64>);

impl Registry {
    pub fn empty() -> Registry {
        Registry::default()
    }

    pub fn add(mut self, name: &str, v: u64) -> Registry {
        self.0.insert(name.to_owned(), v);
        self
    }

    /// The number of names, each counted once.
    pub fn count(&self) -> Nat {
        Nat::from(self.0.len() as u128)
    }
}

/// The Rust value of the recursive `Tree`, whose subtrees are shared.
#[derive(Clone, Debug, PartialEq)]
pub enum Tree {
    Leaf(u64),
    Node(Arc<Tree>, Arc<Tree>),
}

impl Tree {
    pub fn leaf(v: u64) -> Tree {
        Tree::Leaf(v)
    }

    pub fn join(a: Tree, b: Tree) -> Tree {
        Tree::Node(Arc::new(a), Arc::new(b))
    }

    /// The number of leaves, counted one by one. A tree of shared subtrees could have 2^128
    /// leaves, which the model counts and this would not: it would panic there.
    fn leaves(&self) -> u128 {
        match self {
            Tree::Leaf(_) => 1,
            Tree::Node(a, b) => a.leaves().checked_add(b.leaves()).expect("the tree has too many leaves"),
        }
    }

    pub fn size(&self) -> Nat {
        Nat::from(self.leaves())
    }
}

/// The Rust value of `Key`, which a model hashes with an instance of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Key(pub u64);

impl Key {
    pub fn new(id: u64) -> Key {
        Key(id)
    }
}

/// The Rust value of `Index`, whose model is a map keyed by `Key`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Index(pub HashMap<Key, u64>);

impl Index {
    pub fn empty() -> Index {
        Index::default()
    }

    pub fn bump(mut self, key: &Key) -> Index {
        let count = self.0.entry(*key).or_insert(0);
        *count = count.checked_add(1).expect("the tests count below 2^64");
        self
    }

    pub fn get(&self, key: &Key) -> Nat {
        Nat::from(self.0.get(key).copied().unwrap_or(0) as u128)
    }
}

/// The Rust value of `BigCounter`, whose model is a structure over a `Nat`: a counter that
/// does not overflow, since it holds a `Nat` itself. A `Nat` is `Send` and `Sync`, so a value
/// that holds one may be kept for every thread.
#[derive(Clone, Debug, PartialEq)]
pub struct BigCounter(pub Nat);

impl BigCounter {
    pub fn zero() -> BigCounter {
        BigCounter(Nat::from(0u8))
    }

    pub fn add(self, k: &Nat) -> BigCounter {
        let (a, b) = (self.0.to_limbs(), k.to_limbs());
        let mut sum = Vec::with_capacity(a.len().max(b.len()) + 1);
        let mut carry = 0u128;
        for i in 0..a.len().max(b.len()) {
            let total = *a.get(i).unwrap_or(&0) as u128 + *b.get(i).unwrap_or(&0) as u128 + carry;
            sum.push(total as u64);
            carry = total >> 64;
        }
        sum.push(carry as u64);
        BigCounter(Nat::from_limbs(&sum))
    }

    pub fn value(&self) -> Nat {
        self.0.clone()
    }
}

pub mod lean {
    inlean::lean_file!("lean/foreign.lean");
}

/// Bound declarations that take Lean functions: the block of `lean/functions.lean`.
pub mod functions {
    inlean::lean_file!("lean/functions.lean");
}

thread_local! {
    static CALLBACKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many times the Rust functions below called the Lean function they were given, on this
/// thread.
pub fn callbacks() -> usize {
    CALLBACKS.with(std::cell::Cell::get)
}

fn callback() {
    CALLBACKS.with(|c| c.set(c.get() + 1));
}

/// The Rust function behind `applyTwice`.
pub fn apply_twice(mut f: impl FnMut(&u64) -> u64, x: u64) -> u64 {
    callback();
    let y = f(&x);
    callback();
    f(&y)
}

/// The Rust function behind `countWhere`, which Lean lends the function and the array.
pub fn count_where(mut p: impl FnMut(&String) -> bool, xs: &Vec<String>) -> Nat {
    Nat::from(xs.iter().filter(|x| {
        callback();
        p(x)
    }).count() as u64)
}

/// The Rust function behind `iterate`, generic in what it accumulates as the declaration is.
pub fn iterate<B>(mut f: impl FnMut(B, &Nat) -> B, init: B, n: &Nat) -> B {
    let n = u64::try_from(n).expect("a count below 2^64");
    (0..n).fold(init, |acc, i| {
        callback();
        f(acc, &Nat::from(i))
    })
}

/// The Rust function behind `both`.
pub fn both(mut f: impl FnMut(&Nat) -> String, p: (Nat, Nat)) -> (String, String) {
    callback();
    let a = f(&p.0);
    callback();
    (a, f(&p.1))
}

/// The Rust function behind `tryAll`: the first error ends it, as `Array.mapM` in `Except` does.
pub fn try_all(mut f: impl FnMut(&u64) -> Result<u64, String>, xs: Vec<u64>) -> Result<Vec<u64>, String> {
    xs.iter()
        .map(|x| {
            callback();
            f(x)
        })
        .collect()
}

/// The Rust function behind `swap`, generic in both types.
pub fn swap<A, B>(p: (A, B)) -> (B, A) {
    (p.1, p.0)
}

/// Exports that read a constant Lean keeps for every thread, which holds a Rust value.
pub mod threads {
    inlean::lean!(r#"
structure Counter where
  n : Nat

@[extern "counter_zero"] def Counter.zero : Counter := ⟨0⟩
@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n

/-- A closed term: Lean computes it once and keeps it. -/
def ten : Counter := (List.range 10).foldl (fun c _ => c.incr) Counter.zero

@[export shared_ten] def sharedTen (_u : UInt8) : Counter := ten
@[export shared_ten_value] def sharedTenValue (k : Nat) : Nat := ten.value + k
@[export shared_ten_plus] def sharedTenPlus (k : Nat) : Counter := k.fold (fun _ _ c => c.incr) ten
"#);
}

/// Models that hold what never crosses into Rust: a function, a map of functions, a list, a
/// recursive type, and a map keyed by another foreign type through instances of the model's
/// own. Only the bound declarations' bodies use them.
pub mod models {
    inlean::lean!(r#"
import Std.Data.HashMap

structure Inner where
  bias : UInt64

structure Memo where
  f : UInt64 → UInt64
  inner : Inner

@[extern "memo_new"] def Memo.new (seed : UInt64) : Memo := ⟨fun k => seed + k, ⟨seed⟩⟩
@[extern "memo_get"] def Memo.get (m : @& Memo) (k : UInt64) : UInt64 := m.f k

structure Registry where
  entries : Std.HashMap String (UInt64 → UInt64)
  names : List String

@[extern "registry_empty"] def Registry.empty : Registry := ⟨{}, []⟩
@[extern "registry_add"] def Registry.add (r : Registry) (name : @& String) (v : UInt64) : Registry :=
  ⟨r.entries.insert name (fun _ => v), if r.names.contains name then r.names else name :: r.names⟩
@[extern "registry_count"] def Registry.count (r : @& Registry) : Nat := r.names.length

inductive Tree where
  | leaf (v : UInt64)
  | node (l r : Tree)

@[extern "tree_leaf"] def Tree.mkLeaf (v : UInt64) : Tree := .leaf v
@[extern "tree_join"] def Tree.join (a b : Tree) : Tree := .node a b
@[extern "tree_size"] def Tree.size : (@& Tree) → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size

structure Key where
  id : Nat

instance : BEq Key := ⟨fun a b => a.id == b.id⟩
instance : Hashable Key := ⟨fun k => hash k.id⟩

structure Index where
  counts : Std.HashMap Key Nat

@[extern "key_new"] def Key.new (id : UInt64) : Key := ⟨id.toNat⟩
@[extern "index_empty"] def Index.empty : Index := ⟨{}⟩
@[extern "index_bump"] def Index.bump (i : Index) (k : @& Key) : Index :=
  ⟨i.counts.insert k (i.counts.getD k 0 + 1)⟩
@[extern "index_get"] def Index.get (i : @& Index) (k : @& Key) : Nat := i.counts.getD k 0

@[export memo_at] def memoAt (seed k : UInt64) : UInt64 := (Memo.new seed).get k
@[export memo_make] def memoMake (seed : UInt64) : Memo := Memo.new seed
@[export memo_get] def memoGet (m : Memo) (k : UInt64) : UInt64 := m.get k
@[export registry_count_names] def countNames (names : Array String) : Nat :=
  (names.foldl (fun r n => r.add n 1) Registry.empty).count
@[export registry_of] def registryOf (names : Array String) : Registry :=
  names.foldl (fun r n => r.add n names.size.toUInt64) Registry.empty
@[export tree_grow] def grow (t : Tree) (n : Nat) : Tree := n.fold (fun _ _ acc => Tree.join acc acc) t
@[export tree_size] def treeSize (t : Tree) : Nat := t.size
@[export tree_leaf] def treeLeaf (v : UInt64) : Tree := Tree.mkLeaf v
@[export index_count] def indexCount (ids : Array UInt64) (id : UInt64) : Nat :=
  (ids.foldl (fun i k => i.bump (Key.new k)) Index.empty).get (Key.new id)

theorem memo_at_eq (seed k : UInt64) : memoAt seed k = seed + k := rfl
theorem join_size (a b : Tree) : (Tree.join a b).size = a.size + b.size := rfl
"#);
}

/// How many times [`Counter::origin`] has run, on any thread.
pub static ORIGIN_CALLS: AtomicUsize = AtomicUsize::new(0);

impl Counter {
    /// The Rust function behind `Counter.origin`, a bound declaration with no parameters,
    /// which counts its calls.
    pub fn origin() -> Counter {
        ORIGIN_CALLS.fetch_add(1, Ordering::SeqCst);
        Counter::new(100)
    }
}

/// The Rust function behind `limit`, a bound declaration with no parameters that returns a
/// scalar.
pub fn limit() -> u64 {
    1000
}

/// Declarations with no parameters bound to Rust functions. Lean takes the value of such a
/// declaration for a constant: it is made once and kept, and Lean's code stores it in several
/// places and lends it without counting references to it.
pub mod constants {
    inlean::lean!(r#"
structure Counter where
  n : Nat
@[extern "counter_origin"] def Counter.origin : Counter := ⟨100⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n
@[extern "limit"] def limit : UInt64 := 1000
instance : Inhabited Counter := ⟨Counter.origin⟩

@[export constants_with_origins] def withOrigins (c : Counter) : Array Counter := #[c, Counter.origin, Counter.origin]
@[export constants_origin] def origin (_u : UInt8) : Counter := Counter.origin
@[export constants_origin_value] def originValue (k : Nat) : Nat := Counter.origin.value + k
@[export constants_first_or_origin] def firstOrOrigin (cs : Array Counter) : Counter := cs[0]!
@[export constants_total_or_origin] def totalOrOrigin (cs : Array Counter) : Nat :=
  (cs.foldl (fun acc c => if acc.value < c.value then c else acc) Counter.origin).value
@[export constants_below_limit] def belowLimit (x : UInt64) : Bool := x < limit
@[export constants_limit_plus] def limitPlus (x : UInt64) : UInt64 := limit + x
"#);
}

// Maps and sets of Lean's library, which arrive as Rust's own and list their entries in an order
// that differs from map to map. What each function returns does not depend on that order.

pub fn text_length(m: &HashMap<Nat, String>) -> Nat {
    Nat::from(m.values().map(|s| s.chars().count()).sum::<usize>() as u128)
}

pub fn sorted_keys(m: HashMap<Nat, String>) -> Vec<Nat> {
    let mut keys: Vec<Nat> = m.into_keys().collect();
    keys.sort();
    keys
}

pub fn all_in(page: &maps::Page) -> bool {
    page.wanted.iter().all(|k| page.entries.contains_key(k))
}

/// The entries of a map by key: an array has one order, so Lean can build a map from it.
pub fn sorted_entries(m: HashMap<Nat, String>) -> Vec<(Nat, String)> {
    let mut entries: Vec<(Nat, String)> = m.into_iter().collect();
    entries.sort();
    entries
}

/// Declarations bound to Rust functions that take a `Std.HashMap` or a `Std.HashSet`.
pub mod maps {
    inlean::lean_file!("lean/maps.lean");
}

// Rust's own maps and sets, which Lean holds as they are. The model of each function says what the
// map holds and also what it was made from and by which changes, on which the order of a listing
// depends. So each function changes the map it is given, by the insertions of its model, one by
// one: `extend` would reserve room first, which can change the order.

pub fn insert_all(mut m: HashMap<String, u64>, entries: &[(String, u64)]) -> HashMap<String, u64> {
    for (key, value) in entries {
        m.insert(key.clone(), *value);
    }
    m
}

pub fn add_all(mut s: HashSet<u64>, keys: &[u64]) -> HashSet<u64> {
    for key in keys {
        s.insert(*key);
    }
    s
}

/// Declarations bound to Rust functions that change an `Inlean.HashMap` or an `Inlean.HashSet`.
pub mod tables {
    inlean::lean_file!("lean/tables.lean");
}

// Functions that take a Lean function over types that only its type mentions.

pub fn score_all(f: impl Fn(&callback_types::Entry) -> u64, n: Nat) -> u64 {
    let n = u64::try_from(n).expect("small");
    (0..n).fold(0, |sum, i| sum.wrapping_add(f(&callback_types::Entry { key: Nat::from(i), text: i.to_string() })))
}

pub fn best_of(f: impl FnOnce(&Vec<callback_types::Entry>) -> Option<callback_types::Entry>, texts: Vec<String>) -> String {
    let key = |text: &String| Nat::from((1u128 << 70) + text.chars().count() as u128);
    let entries = texts.into_iter().map(|text| callback_types::Entry { key: key(&text), text }).collect();
    f(&entries).map_or(String::new(), |e| format!("{}{}", e.text, e.key))
}

pub fn try_step(f: impl Fn(&u64) -> callback_types::Step, x: u64) -> String {
    use callback_types::Step::{Go, Stop};
    match f(&x) {
        Stop { why } => why,
        Go { next } => match f(&next) {
            Stop { why } => format!("then {why}"),
            Go { next } => next.to_string(),
        },
    }
}

pub fn tally_of(f: impl FnOnce(&String) -> HashMap<String, Nat>, key: String) -> Nat {
    let map = f(&key);
    let count = u64::try_from(&map[&key]).expect("small");
    Nat::from(map.len() as u64 * 1000 + count)
}

pub fn even_after(f: impl FnOnce(&u64) -> callback_types::Even, x: u64) -> u64 {
    f(&x).n() / 2
}

pub fn signal(f: impl Fn(&()) -> Nat, g: impl Fn(&Nat), h: impl Fn(&callback_types::Tick) -> callback_types::Tick) -> Nat {
    g(&Nat::from(1u8));
    let callback_types::Tick { u } = h(&callback_types::Tick { u: () });
    let twice = [f(&u), f(&u)].map(|n| n.to_limbs());
    let mut carry = 0;
    let mut sum = Vec::new();
    for i in 0..twice[0].len() + 1 {
        let limb = |n: &Vec<u64>| n.get(i).copied().unwrap_or(0) as u128;
        let total = limb(&twice[0]) + limb(&twice[1]) + carry;
        sum.push(total as u64);
        carry = total >> 64;
    }
    Nat::from_limbs(&sum)
}

/// Declarations bound to Rust functions that take a Lean function, over types that are in no
/// other signature.
pub mod callback_types {
    inlean::lean_file!("lean/callback_types.lean");
}
