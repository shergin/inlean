import Std.Data.HashMap
import Std.Data.HashSet

/-
`Std.HashMap` and `Std.HashSet` inside a block, checked against Lean by `tests/maps.rs`.
Results that come from iteration are sorted in Lean before they are returned, except in
`unsortedEntries`, which returns the map's own order.
-/

open Std

def sortPairs {α β : Type} [Ord α] (xs : Array (α × β)) : Array (α × β) :=
  xs.qsort (fun a b => compare a.1 b.1 == .lt)

@[export hm_count_words]
def countWords (words : Array String) : Array (String × Nat) :=
  let m : HashMap String Nat := words.foldl (fun m w => m.insert w (m.getD w 0 + 1)) {}
  sortPairs m.toArray

@[export hm_nat_ops]
def natOps (keys erase probe : Array Nat) : Nat × Array (Option Nat) × Array Bool × Nat :=
  let m : HashMap Nat Nat := keys.foldl (fun m k => m.insert k (k * k + 1)) {}
  let m := erase.foldl (fun m k => m.erase k) m
  (m.size, (probe.map (m.get? ·), (probe.map (m.contains ·), m.fold (fun acc k v => acc + k * 3 + v) 0)))

@[export hm_u64_map]
def u64Map (keys : Array UInt64) : Array (UInt64 × UInt64) :=
  let m : HashMap UInt64 UInt64 := keys.foldl (fun m k => m.insert k (k ^^^ 0xdeadbeef)) {}
  let m := m.filter (fun k _ => k % 3 != 0)
  sortPairs m.toArray

@[export hm_unsorted_entries]
def unsortedEntries (keys : Array Nat) : Array (Nat × Nat) :=
  (keys.foldl (fun (m : HashMap Nat Nat) k => m.insert k (k + 1)) {}).toArray

@[export hm_unsorted_strings]
def unsortedStrings (keys : Array String) : Array String :=
  (keys.foldl (fun (s : HashSet String) k => s.insert k) {}).toArray

@[export hs_ops]
def setOps (xs ys : Array String) : Nat × Nat × Array String × Bool :=
  let a : HashSet String := HashSet.ofArray xs
  let b : HashSet String := HashSet.ofArray ys
  let common := a.fold (fun acc x => if b.contains x then acc.push x else acc) #[]
  let a' := ys.foldl (fun s y => s.erase y) a
  (a.size, (a'.size, (common.qsort (· < ·), a.contains "")))

/-- A map kept as a field of a structure that never leaves Lean. -/
structure Inventory where
  items : HashMap String Nat
  total : Nat

def Inventory.add (inv : Inventory) (name : String) (count : Nat) : Inventory :=
  { items := inv.items.insert name (inv.items.getD name 0 + count), total := inv.total + count }

@[export hm_inventory]
def inventory (ops : Array (String × Nat)) (removed : Array String) : Nat × Array (String × Nat) :=
  let inv : Inventory := ops.foldl (fun (inv : Inventory) (n, c) => inv.add n c) { items := {}, total := 0 }
  let items := removed.foldl (fun (m : HashMap String Nat) r => m.erase r) inv.items
  (inv.total, sortPairs items.toArray)

structure Key where
  a : UInt32
  b : String
  deriving Hashable, BEq

@[export hm_struct_key]
def structKey (keys : Array (UInt32 × String)) (probe : Array (UInt32 × String)) : Nat × Array Nat :=
  let m : HashMap Key Nat := keys.foldl (fun m (a, b) => m.insert ⟨a, b⟩ (a.toNat + b.length)) {}
  (m.size, probe.map (fun (a, b) => m.getD ⟨a, b⟩ 0))

/-- Every key has the same hash: one bucket holds everything. -/
structure Coarse where
  n : Nat
  deriving BEq

instance : Hashable Coarse := ⟨fun _ => 7⟩

/-- Case-insensitive strings: `==` is coarser than structural equality. -/
structure CI where
  s : String

instance : BEq CI := ⟨fun x y => x.s.toLower == y.s.toLower⟩
instance : Hashable CI := ⟨fun x => hash x.s.toLower⟩

/-- `Int` keys, and one-field structure keys whose hash and `==` are written by hand. A
`Coarse` code that is a multiple of 5 erases the key of a fifth of it. -/
@[export hm_odd_keys]
def oddKeys (ints : Array Int) (coarse : Array Nat) (names : Array String) :
    Array (Int × Nat) × Array (Nat × Nat) × Array (String × Nat) :=
  let mi : HashMap Int Nat := ints.foldl (fun m k => m.insert k (m.getD k 0 + 1)) {}
  let mc : HashMap Coarse Nat := coarse.foldl (fun m k =>
    if k % 5 == 0 then m.erase ⟨k / 5⟩ else m.insert ⟨k⟩ (m.getD ⟨k⟩ 0 + k)) {}
  let mn : HashMap CI Nat := names.foldl (fun m k => m.insert ⟨k⟩ (m.getD ⟨k⟩ 0 + 1)) {}
  (sortPairs mi.toArray, sortPairs (mc.toArray.map fun p => (p.1.n, p.2)),
   sortPairs (mn.toArray.map fun p => (p.1.s.toLower, p.2)))
