//! End-to-end tests of the collections of `import Inlean`: Rust's `Vec`, `VecDeque`, `HashMap`
//! and `HashSet`, which a block holds as themselves and whose operations run Rust's code. The
//! blocks are in `lean/collections.lean` and in [`threads`]; the assertions are in `tests/`.
//!
//! [`Url`] is an opaque type of this crate that the blocks keep in collections. It counts the
//! values made, cloned and dropped on the current thread, so that the tests can check which
//! calls clone an element.

use std::cell::Cell;

/// What [`Url`] did on the current thread.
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

/// The counts since `start`.
pub fn since(start: Counts) -> Counts {
    let now = counts();
    Counts { creates: now.creates - start.creates, clones: now.clones - start.clones, drops: now.drops - start.drops }
}

/// The Rust value of `opaque Url : Type`: a string on the heap, whose buffer shows whether a
/// value was moved or copied.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Url(pub String);

impl Url {
    pub fn new(text: &str) -> Url {
        update(|c| c.creates += 1);
        Url(text.to_owned())
    }
}

impl Clone for Url {
    fn clone(&self) -> Url {
        update(|c| {
            c.creates += 1;
            c.clones += 1;
        });
        Url(self.0.clone())
    }
}

impl Drop for Url {
    fn drop(&mut self) {
        update(|c| c.drops += 1);
    }
}

/// Where the buffer of the `Vec` a Rust function is given lives: the caller's own buffer when
/// the caller lent it.
pub fn urls_address(urls: &Vec<Url>) -> u64 {
    urls.as_ptr() as usize as u64
}

/// Where the map a Rust function is given lives.
pub fn map_address(map: &std::collections::HashMap<String, u64>) -> u64 {
    std::ptr::from_ref(map) as usize as u64
}

/// The message `boom` panics with.
pub const BOOM: &str = "boom at 13";

/// The Rust function behind `boom`, whose model is `true`: it panics at 13.
pub fn boom(x: u64) -> bool {
    assert!(x != 13, "{BOOM}");
    true
}

/// The operations that take a function: the block of `lean/functions.lean`.
pub mod functions {
    inlean::lean_file!("lean/functions.lean");
}

/// Collections held in `Arc`s: the blocks of `lean/arc.lean`.
pub mod arc {
    inlean::lean_file!("lean/arc.lean");
}

/// Collections of `Nat` and `Int`: the block of `lean/numbers.lean`.
pub mod numbers {
    inlean::lean_file!("lean/numbers.lean");
}

pub mod lean {
    inlean::lean_file!("lean/collections.lean");
}

/// Maps and sets that many threads build and read at once. Every map born in Lean is a clone of
/// the one empty map Lean keeps for the instantiation, so all of them list alike.
pub mod threads {
    inlean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap UInt64 String
instantiate HashSet String
instantiate Vec UInt64

@[export threads_build] def build (n : UInt64) : HashMap UInt64 String := Id.run do
  let mut m : HashMap UInt64 String := {}
  for i in [0:n.toNat] do
    m := m.insert i.toUInt64 (toString i)
  return m
@[export threads_words] def words (ws : Array String) : HashSet String := HashSet.ofArray ws
@[export threads_lookup] def lookup (m : HashMap UInt64 String) (k : UInt64) : String := m.getD k "-"
@[export threads_squares] def squares (n : UInt64) : Vec UInt64 := Id.run do
  let mut v : Vec UInt64 := {}
  for i in [0:n.toNat] do
    v := v.push (i.toUInt64 * i.toUInt64)
  return v
@[export threads_keys] def keys (n : UInt64) : Array UInt64 := (build n).keys
"#);
}

/// Empty tables of one type that Lean takes for one value: two instantiations that spell the
/// type differently, and a declaration of the operation written by hand. Lean proves the
/// listings equal (`listings_agree`), so the Rust tables must list alike too.
pub mod empties {
    inlean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap UInt64 UInt64
instantiate HashMap UInt64 (UInt64)
instantiate HashSet UInt64
instantiate HashSet (UInt64)

@[extern "Inlean.HashMap.Model.empty"] def handMap : HashMap UInt64 UInt64 := Inlean.HashMap.Model.empty
@[extern "Inlean.HashSet.Model.empty"] def handSet : HashSet UInt64 := Inlean.HashSet.Model.empty

def mapA : HashMap UInt64 UInt64 := Inlean.Instances.«HashMap UInt64 UInt64».empty
def mapB : HashMap UInt64 UInt64 := Inlean.Instances.«HashMap UInt64 (UInt64)».empty
def setA : HashSet UInt64 := Inlean.Instances.«HashSet UInt64».empty
def setB : HashSet UInt64 := Inlean.Instances.«HashSet (UInt64)».empty

def fillMap (m : HashMap UInt64 UInt64) (n : Nat) : HashMap UInt64 UInt64 :=
  n.fold (fun i _ acc => acc.insert (i * 7919 % 100003).toUInt64 i.toUInt64) m
def fillSet (s : HashSet UInt64) (n : Nat) : HashSet UInt64 :=
  n.fold (fun i _ acc => acc.insert (i * 7919 % 100003).toUInt64) s

@[export empties_maps] def maps (n : UInt64) : Array (UInt64 × UInt64) × Array (UInt64 × UInt64) × Array (UInt64 × UInt64) :=
  ((fillMap mapA n.toNat).toArray, (fillMap mapB n.toNat).toArray, (fillMap handMap n.toNat).toArray)
@[export empties_sets] def sets (n : UInt64) : Array UInt64 × Array UInt64 × Array UInt64 :=
  ((fillSet setA n.toNat).toArray, (fillSet setB n.toNat).toArray, (fillSet handSet n.toNat).toArray)
@[export empties_same] def same (n : UInt64) : Bool :=
  (fillMap mapA n.toNat).toArray == (fillMap mapB n.toNat).toArray &&
  (fillMap mapA n.toNat).toArray == (fillMap handMap n.toNat).toArray &&
  (fillSet setA n.toNat).toArray == (fillSet handSet n.toNat).toArray

theorem mapA_eq_mapB : mapA = mapB := rfl
theorem mapA_eq_handMap : mapA = handMap := rfl
theorem setA_eq_handSet : setA = handSet := rfl
theorem listings_agree (n : UInt64) : same n = true := by
  simp [same, ← mapA_eq_mapB, ← mapA_eq_handMap, ← setA_eq_handSet]
"#);
}
