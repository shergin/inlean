import Inlean

/-
`Inlean.Map` against its model, run by `tests/imap.rs`. The same functions are translated by
`lean_file!` (and run on the runtime's map) and evaluated by Lean with the library's
`@[extern]` attributes removed (and so run the model). A run is a sequence of operations
encoded as "code,key,value;..." and its result is a trace of everything the map showed.
-/

open Inlean

/-- Keys: how a test key number becomes a key of each type, and how a key prints. -/
class TestKey (κ : Type) where
  ofCode : Nat → κ
  render : κ → String

instance : TestKey Nat := ⟨fun k => if k % 3 == 0 then k * 18446744073709551616 + k else k, toString⟩
instance : TestKey String := ⟨fun k => if k % 2 == 0 then "k" ++ toString k else "é" ++ toString k ++ "🦀", id⟩
instance : TestKey UInt64 := ⟨fun k => (k * 11400714819323198485).toUInt64, toString⟩
instance : TestKey Int := ⟨fun k => (k : Int) - 20, toString⟩

/-- A structure key: deriving `DecidableEq` (not `BEq`) gives a lawful `==`, and with it the
`LawfulHashable` instance the map needs. -/
structure Key where
  a : UInt8
  b : String
  deriving DecidableEq, Hashable

instance : TestKey Key := ⟨fun k => ⟨(k % 5).toUInt8, "b" ++ toString (k / 5)⟩, fun k => s!"{k.a}/{k.b}"⟩

/-- Every key has the same hash: one bucket holds everything. -/
structure Coarse where
  n : Nat
  deriving DecidableEq

instance : Hashable Coarse := ⟨fun _ => 7⟩
instance : LawfulHashable Coarse where
  hash_eq _ _ _ := rfl
instance : TestKey Coarse := ⟨fun k => ⟨k⟩, fun c => toString c.n⟩

/-- Case-insensitive strings: `==` is coarser than structural equality. -/
structure CI where
  s : String

instance : BEq CI := ⟨fun x y => x.s.toLower == y.s.toLower⟩
instance : Hashable CI := ⟨fun x => hash x.s.toLower⟩
instance : LawfulHashable CI where
  hash_eq a b h := by
    have h' : a.s.toLower = b.s.toLower := eq_of_beq h
    show hash a.s.toLower = hash b.s.toLower
    rw [h']
-- Codes that differ by 100 are the same key in different case.
instance : TestKey CI := ⟨fun k => ⟨(if k ≥ 100 then "KEY" else "key") ++ toString (k % 100)⟩, (·.s)⟩

def parseOps (s : String) : Array (Nat × Nat × Nat) :=
  if s.isEmpty then #[] else
  ((s.splitOn ";").map fun op => match op.splitOn "," with
    | [c, k, v] => (c.toNat!, k.toNat!, v.toNat!)
    | _ => (0, 0, 0)).toArray

def showEntries {κ α : Type} [TestKey κ] (f : α → String) (xs : List (κ × α)) : String :=
  "[" ++ ",".intercalate (xs.map (fun p => TestKey.render p.1 ++ "=" ++ f p.2)) ++ "]"

/-- Everything a map shows: its list, size, keys, values, a fold, and its array. -/
def snapshot {κ α : Type} [TestKey κ] (f : α → String) (m : Map κ α) : String :=
  showEntries f m.toList ++ "#" ++ toString m.size ++ "#" ++ toString m.isEmpty ++ "#"
    ++ ",".intercalate (m.keys.map TestKey.render) ++ "#" ++ ",".intercalate (m.values.map f) ++ "#"
    ++ m.fold (fun acc k v => acc ++ TestKey.render k ++ f v) "" ++ "#" ++ showEntries f m.toArray.toList

/-- Runs operations on a map from keys to values made by `val`; `bump p k v` changes a value. -/
def runWith {κ α : Type} [BEq κ] [Hashable κ] [LawfulHashable κ] [TestKey κ]
    (val : Nat → Map κ α → κ → α) (bump : Nat → κ → α → α) (f : α → String)
    (ops : Array (Nat × Nat × Nat)) : String := Id.run do
  let mut m : Map κ α := Map.empty
  let mut out := ""
  for (c, k, v) in ops do
    let key : κ := TestKey.ofCode k
    match c with
    | 0 | 1 | 2 => m := m.insert key (val v m key)
    | 3 | 4 => m := m.erase key
    | 5 => out := out ++ "g" ++ (match m.get? key with | some x => f x | none => "-") ++ ";"
    | 6 => out := out ++ (if m.contains key then "y" else "n") ++ ";"
    | 7 => out := out ++ snapshot f m ++ "\n"
    | 8 => m := Map.ofList m.toList
    | 9 => m := Map.ofArray m.toArray.reverse
    | 10 =>
      -- Keeps about a quarter of the entries; the predicate captures an array.
      let marks := #[v, v + 1, v + 2]
      m := m.filter (fun k' _ => ((TestKey.render k').length + marks[0]! + marks.size) % 4 == 0)
    | 11 =>
      -- To another value type, on a map that stays in use.
      let suffix := "/" ++ toString v
      let shown := m.mapValues (fun k' x => TestKey.render k' ++ "=" ++ f x ++ suffix)
      out := out ++ "mv " ++ ",".intercalate shown.values ++ " " ++ toString shown.size ++ ";"
    | 12 =>
      -- On a shared map: the old one is read after the new one is made.
      let old := m
      let extra := #[v]
      m := old.mapValues (fun k' x => bump (extra[0]! + extra.size) k' x)
      out := out ++ "old " ++ snapshot f old ++ ";"
    | 13 => m := m.modify key (bump v key)
    | 14 => m := m.alter key (fun o => if v % 3 == 0 then none else some (match o with
        | some x => bump v key x
        | none => val v m key))
    | _ =>
      let other : κ := TestKey.ofCode (k + 1)
      m := m.insertMany [(key, val v m key), (other, val (v + 1) m other), (key, val (v + 2) m key)]
  return out ++ snapshot f m

def natVal {κ : Type} (v : Nat) (_ : Map κ Nat) (_ : κ) : Nat := v

@[export im_run_nat] def runNat (ops : String) : String := runWith (κ := Nat) natVal (fun p _ v => v + p) toString (parseOps ops)
@[export im_run_string] def runString (ops : String) : String := runWith (κ := String) natVal (fun p _ v => v + p) toString (parseOps ops)
@[export im_run_u64] def runU64 (ops : String) : String := runWith (κ := UInt64) natVal (fun p _ v => v + p) toString (parseOps ops)
@[export im_run_int] def runInt (ops : String) : String := runWith (κ := Int) natVal (fun p _ v => v + p) toString (parseOps ops)
@[export im_run_key] def runKey (ops : String) : String := runWith (κ := Key) natVal (fun p _ v => v + p) toString (parseOps ops)
@[export im_run_coarse] def runCoarse (ops : String) : String := runWith (κ := Coarse) natVal (fun p _ v => v + p) toString (parseOps ops)
@[export im_run_ci] def runCI (ops : String) : String := runWith (κ := CI) natVal (fun p _ v => v + p) toString (parseOps ops)

/-- Array values that grow from the previous value. -/
@[export im_run_arrays]
def runArrays (ops : String) : String :=
  runWith (κ := String) (fun v m k => (m.getD k #[]).push v) (fun p _ xs => xs.push p) (fun xs => toString xs.toList) (parseOps ops)

/-- Map values: each insert updates the inner map, which is shared with the old outer map. -/
@[export im_run_maps]
def runMaps (ops : String) : String :=
  runWith (κ := Nat) (fun v m k => (m.getD k Map.empty).insert (v % 7) v |>.erase (v % 5))
    (fun p _ inner => (inner.insert (p % 11) p).filter (fun k _ => k != p % 3))
    (fun inner => showEntries toString inner.toList) (parseOps ops)

/-- Persistence: every version is kept and read again after later versions were made from it. -/
@[export im_persist]
def persist (ops : String) : String := Id.run do
  let mut versions : Array (Map Nat Nat) := #[Map.empty]
  let mut out := ""
  for (c, k, v) in parseOps ops do
    let m := versions.back!
    let inserted := m.insert k v
    let erased := m.erase k
    -- The old map, read after both were made from it.
    out := out ++ showEntries toString m.toList ++ "|" ++ showEntries toString inserted.toList ++ "|"
      ++ showEntries toString erased.toList ++ "\n"
    versions := versions.push (if c % 3 == 0 then erased else inserted)
    -- An older version, read again.
    let old := versions[v % versions.size]!
    out := out ++ "old " ++ showEntries toString old.toList ++ "\n"
  return out

structure Holder where
  name : String
  map : Map String Nat

/-- A map in a structure, in an array of maps, and captured in a closure. -/
@[export im_holders]
def holders (ops : String) : String := Id.run do
  let mut h : Holder := { name := "h", map := Map.empty }
  let mut maps : Array (Map String Nat) := #[Map.empty, Map.empty, Map.empty]
  let mut out := ""
  for (c, k, v) in parseOps ops do
    let key := "k" ++ toString k
    let before := h
    let lookup := fun (q : String) => before.map.getD q 0
    h := { h with map := if c % 4 == 0 then h.map.erase key else h.map.insert key v }
    maps := maps.modify (k % 3) (fun m => if c % 2 == 0 then m.insert key v else m.erase key)
    out := out ++ toString (lookup key) ++ "/" ++ toString (h.map.getD key 0) ++ "/"
      ++ showEntries toString before.map.toList ++ "\n"
  return out ++ ";".intercalate (maps.toList.map (fun m => showEntries toString m.toList))

-- At the boundary. A map from Rust arrives in the order Rust's map iterates, which Rust leaves
-- unspecified, so the functions here do not depend on entry order.

@[export im_bd_summary]
def bdSummary (m : Map String Nat) : Nat × Nat × Bool := (m.size, m.fold (fun acc _ v => acc + v) 0, m.contains "k1")

@[export im_bd_build]
def bdBuild (n : Nat) : Map String Nat := Id.run do
  let mut m : Map String Nat := Map.empty
  for i in [0:n] do
    m := m.insert ("k" ++ toString (i % 997)) i
  for i in [0:n / 3] do
    m := m.erase ("k" ++ toString (i * 3))
  return m

@[export im_bd_update]
def bdUpdate (m : Map Nat (Array String)) (k : Nat) : Map Nat (Array String) :=
  (m.insert k ((m.getD k #[]).push "new")).erase (k + 1)

structure Store where
  owner : String
  stock : Map String Nat
  index : Map Nat String

@[export im_bd_store]
def bdStore (s : Store) (item : String) : Store × Nat :=
  ({ s with stock := s.stock.insert item (s.stock.getD item 0 + 1), index := s.index.insert s.index.size item },
   s.stock.size + s.index.size)

@[export im_bd_nested]
def bdNested (ms : Array (Map Nat String)) (o : Option (Map String Nat)) : Array Nat × Nat :=
  (ms.map (·.size), match o with | some m => m.size | none => 0)

@[export im_bd_empty] def bdEmpty (_ : Nat) : Map String Nat × Array (Map Nat Nat) := (Map.empty, #[Map.empty])
