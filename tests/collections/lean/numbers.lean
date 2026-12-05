import Inlean
open Inlean

/-
Collections of `Nat` and `Int`, checked by the tests in `tests/numbers.rs`. `inlean::Nat` and
`inlean::Int` are `Send` and `Sync`, so a collection can hold them. The script functions are
those of `collections.lean`, played at numbers on both sides of 2^63 and 2^64.
-/

structure Order where
  item : String
  quantity : Nat
  deriving DecidableEq, Hashable

instantiate Vec Nat
instantiate HashMap Nat UInt64
instantiate HashMap Nat Int
instantiate HashSet Int
instantiate HashMap String Nat as Arc
instantiate Vec Order

/-! Scripts, as in `collections.lean`. -/

/-- A step of a script: what to do, and two arguments. -/
abbrev Step := UInt8 × UInt64 × UInt64

/-- An index from an argument of a script: the argument itself, and from 2^63 on a number past
every `usize`. -/
def index (a : UInt64) : Nat := if a ≥ 0x8000000000000000 then a.toNat * 2 ^ 64 else a.toNat

/-- An optional element as a script writes it down. -/
def showOpt [ToString α] : Option α → String
  | some a => s!"s{a}"
  | none => "n"

def joined [ToString α] (xs : Array α) : String := ",".intercalate (xs.toList.map toString)

/-- One step over a Rust `Vec`. -/
def vecStep [Vec.Ops α] [ToString α] (mk : UInt64 → α) (st : Vec α × Array String) (step : Step) :
    Vec α × Array String :=
  let (v, log) := st
  let (code, a, b) := step
  match code % 17 with
  | 0 => (v.push (mk b), log)
  | 1 => (v.pop, log)
  | 2 => (v, log.push (showOpt v.back?))
  | 3 => (v, log.push (toString v.size))
  | 4 => (v, log.push (showOpt (v.get? (index a))))
  | 16 => (v, log.push (toString (v.getD (index a) (mk b))))
  | 5 => (v, log.push (let i := index a; if h : i < v.size then s!"s{v[i]}" else "n"))
  | 6 => (v.set (index a) (mk b), log)
  | 7 => (v.truncate (index a), log)
  | 8 => (v ++ Vec.ofArray #[mk b, mk (b + 1)], log)
  | 9 => (v.reverse, log)
  | 10 => (v, log.push (toString v.isEmpty))
  | 11 => (v, log.push (joined v.toArray))
  | 12 => (if v.size < 64 then v ++ v else v, log)
  | 13 => ({}, log)
  | 14 => (v, log.push (Id.run do
      let mut out : Array String := #[]
      for x in v do
        out := out.push (toString x)
      return ",".intercalate out.toList))
  | _ => (v, log.push (Id.run do
      let mut out : Array String := #[]
      for h : i in [0:v.size] do
        out := out.push (toString v[i])
      return ",".intercalate out.toList))

/-- The same step over a Lean array. -/
def arrayStep [ToString α] (mk : UInt64 → α) (st : Array α × Array String) (step : Step) :
    Array α × Array String :=
  let (v, log) := st
  let (code, a, b) := step
  match code % 17 with
  | 0 => (v.push (mk b), log)
  | 1 => (v.pop, log)
  | 2 => (v, log.push (showOpt v.back?))
  | 3 => (v, log.push (toString v.size))
  | 4 => (v, log.push (showOpt v[index a]?))
  | 16 => (v, log.push (toString ((v[index a]?).getD (mk b))))
  | 5 => (v, log.push (showOpt v[index a]?))
  | 6 => (v.setIfInBounds (index a) (mk b), log)
  | 7 => (v.extract 0 (index a), log)
  | 8 => (v ++ #[mk b, mk (b + 1)], log)
  | 9 => (v.reverse, log)
  | 10 => (v, log.push (toString v.isEmpty))
  | 11 | 14 | 15 => (v, log.push (joined v))
  | 12 => (if v.size < 64 then v ++ v else v, log)
  | _ => (#[], log)

def vecRun [Vec.Ops α] [ToString α] (mk : UInt64 → α) (v : Vec α) (steps : Array Step) : Vec α × Array String :=
  steps.foldl (vecStep mk) (v, #[])

def arrayRun [ToString α] (mk : UInt64 → α) (v : Array α) (steps : Array Step) : Array α × Array String :=
  steps.foldl (arrayStep mk) (v, #[])

/-- One step over a Rust `HashMap`. Keys are `mk` of a number below 64, so they repeat. -/
def mapStep [BEq K] [Hashable K] [LawfulBEq K] [HashMap.Ops K UInt64] [ToString K] (mk : UInt64 → K)
    (st : HashMap K UInt64 × Array String) (step : Step) : HashMap K UInt64 × Array String :=
  let (m, log) := st
  let (code, a, b) := step
  let k := mk (a % 64)
  match code % 14 with
  | 13 => (m, log.push (toString (m.getD k b)))
  | 0 | 1 | 2 => (m.insert k b, log)
  | 3 => (m.erase k, log)
  | 4 => (m, log.push (showOpt (m.get? k)))
  | 5 => (m, log.push (showOpt m[k]?))
  | 6 => (m, log.push (toString (m.getD k 7)))
  | 7 => (m, log.push (toString (m.contains k)))
  | 8 => (m, log.push s!"{m.size} {m.isEmpty}")
  | 9 =>
    let entries := m.toArray
    let total := Id.run do
      let mut sum : UInt64 := 0
      for (_, v) in m do
        sum := sum + v
      return sum
    let agree := entries.map (·.1) == m.keys && entries.map (·.2) == m.values
    let found := m.keys.all m.contains
    (m, log.push s!"{entries.size} {m.keys.size} {m.values.size} {total} {agree} {found}")
  | 10 => ({}, log)
  | 11 => (HashMap.ofArray #[(k, b), (mk (b % 64), a), (k, a + b)], log)
  | _ => let m2 := m.insert k b; (m2, log.push s!"{m.contains k} {m.size} {m2.size}")

/-- The same step over Lean's own map. -/
def stdMapStep [BEq K] [Hashable K] [LawfulBEq K] [ToString K] (mk : UInt64 → K)
    (st : Std.HashMap K UInt64 × Array String) (step : Step) : Std.HashMap K UInt64 × Array String :=
  let (m, log) := st
  let (code, a, b) := step
  let k := mk (a % 64)
  match code % 14 with
  | 13 => (m, log.push (toString (m.getD k b)))
  | 0 | 1 | 2 => (m.insert k b, log)
  | 3 => (m.erase k, log)
  | 4 | 5 => (m, log.push (showOpt m[k]?))
  | 6 => (m, log.push (toString (m.getD k 7)))
  | 7 => (m, log.push (toString (m.contains k)))
  | 8 => (m, log.push s!"{m.size} {m.isEmpty}")
  | 9 =>
    let total := m.fold (fun sum _ v => sum + v) 0
    (m, log.push s!"{m.size} {m.size} {m.size} {total} true true")
  | 10 => ({}, log)
  | 11 => (((({} : Std.HashMap K UInt64).insert k b).insert (mk (b % 64)) a).insert k (a + b), log)
  | _ => let m2 := m.insert k b; (m2, log.push s!"{m.contains k} {m.size} {m2.size}")

/-- The entries of a map in the order of their keys. -/
def sorted [Ord K] (entries : Array (K × V)) : Array (K × V) :=
  entries.qsort (fun p q => compare p.1 q.1 == .lt)

def mapRun [BEq K] [Hashable K] [LawfulBEq K] [HashMap.Ops K UInt64] [ToString K] (mk : UInt64 → K)
    (m : HashMap K UInt64) (steps : Array Step) : HashMap K UInt64 × Array String :=
  steps.foldl (mapStep mk) (m, #[])

/-- The model's run, from the entries of a map: the entries at the end in the order of their
keys, and what the run saw. -/
def stdMapRun [BEq K] [Hashable K] [LawfulBEq K] [ToString K] [Ord K] (mk : UInt64 → K)
    (entries : Array (K × UInt64)) (steps : Array Step) : Array (K × UInt64) × Array String :=
  let (m, log) := steps.foldl (stdMapStep mk) (Std.HashMap.ofList entries.toList, #[])
  (sorted m.toArray, log)

/-- One step over a Rust `HashSet`. -/
def setStep [BEq K] [Hashable K] [LawfulBEq K] [HashSet.Ops K] [ToString K] (mk : UInt64 → K)
    (st : HashSet K × Array String) (step : Step) : HashSet K × Array String :=
  let (s, log) := st
  let (code, a, b) := step
  let k := mk (a % 64)
  match code % 9 with
  | 0 | 1 => (s.insert k, log)
  | 2 => (s.erase k, log)
  | 3 => (s, log.push (toString (s.contains k)))
  | 4 => (s, log.push s!"{s.size} {s.isEmpty}")
  | 5 =>
    let count := Id.run do
      let mut n : Nat := 0
      for x in s do
        if s.contains x then n := n + 1
      return n
    (s, log.push s!"{s.toArray.size} {count}")
  | 6 => ({}, log)
  | 7 => (HashSet.ofArray #[k, mk (b % 64), k], log)
  | _ => let s2 := s.insert k; (s2, log.push s!"{s.contains k} {s.size} {s2.size}")

def stdSetStep [BEq K] [Hashable K] [LawfulBEq K] [ToString K] (mk : UInt64 → K)
    (st : Std.HashSet K × Array String) (step : Step) : Std.HashSet K × Array String :=
  let (s, log) := st
  let (code, a, b) := step
  let k := mk (a % 64)
  match code % 9 with
  | 0 | 1 => (s.insert k, log)
  | 2 => (s.erase k, log)
  | 3 => (s, log.push (toString (s.contains k)))
  | 4 => (s, log.push s!"{s.size} {s.isEmpty}")
  | 5 => (s, log.push s!"{s.size} {s.size}")
  | 6 => ({}, log)
  | 7 => ((({} : Std.HashSet K).insert k).insert (mk (b % 64)), log)
  | _ => let s2 := s.insert k; (s2, log.push s!"{s.contains k} {s.size} {s2.size}")

def setRun [BEq K] [Hashable K] [LawfulBEq K] [HashSet.Ops K] [ToString K] (mk : UInt64 → K)
    (s : HashSet K) (steps : Array Step) : HashSet K × Array String :=
  steps.foldl (setStep mk) (s, #[])

def stdSetRun [BEq K] [Hashable K] [LawfulBEq K] [ToString K] [Ord K] (mk : UInt64 → K)
    (elements : Array K) (steps : Array Step) : Array K × Array String :=
  let (s, log) := steps.foldl (stdSetStep mk) (Std.HashSet.ofList elements.toList, #[])
  (s.toArray.qsort (fun p q => compare p q == .lt), log)

/-- A number from an argument of a script: the argument when it is even, and otherwise one of
two limbs, `b * 2^64 + b`. -/
def mkNat (b : UInt64) : Nat := if b % 2 == 0 then b.toNat else b.toNat * 2 ^ 64 + b.toNat

/-- An integer from an argument of a script: `-b` when it is even, and otherwise `mkNat b`. -/
def mkInt (b : UInt64) : Int := if b % 2 == 0 then -(b.toNat : Int) else (mkNat b : Int)

@[export num_vec_run] def numVecRun (v : Vec Nat) (steps : Array Step) := vecRun mkNat v steps
@[export num_vec_model] def numVecModel (v : Array Nat) (steps : Array Step) := arrayRun mkNat v steps
@[export num_map_run] def numMapRun (m : HashMap Nat UInt64) (steps : Array Step) := mapRun mkNat m steps
@[export num_map_model] def numMapModel (entries : Array (Nat × UInt64)) (steps : Array Step) :=
  stdMapRun mkNat entries steps
@[export num_map_empty] def numMapEmpty (_u : UInt8) : HashMap Nat UInt64 := {}
@[export num_set_run] def numSetRun (s : HashSet Int) (steps : Array Step) := setRun mkInt s steps
@[export num_set_model] def numSetModel (elements : Array Int) (steps : Array Step) := stdSetRun mkInt elements steps
@[export num_set_empty] def numSetEmpty (_u : UInt8) : HashSet Int := {}

/-! Behaviour. -/

@[export num_total] def total (v : Vec Nat) : Nat := v.toArray.foldl (· + ·) 0
@[export num_powers] def powers (n : UInt64) : Vec Nat := Id.run do
  let mut out : Vec Nat := {}
  for i in [0:n.toNat] do
    out := out.push (2 ^ (31 * i))
  return out
@[export num_negate] def negate (m : HashMap Nat Int) (k : Nat) : HashMap Nat Int := m.insert k (-(m.getD k 0))
@[export num_lookup] def lookup (m : HashMap Nat Int) (k : Nat) : Option Int := m[k]?
@[export num_stock] def stock (m : HashMap String Nat) (item : String) : Nat := m.getD item 0
@[export num_restock] def restock (m : HashMap String Nat) (item : String) (n : Nat) : HashMap String Nat :=
  m.insert item (m.getD item 0 + n)
@[export num_quantities] def quantities (orders : Vec Order) : Nat := orders.toArray.foldl (fun s o => s + o.quantity) 0
@[export num_add_order] def addOrder (orders : Vec Order) (item : String) (quantity : Nat) : Vec Order :=
  orders.push ⟨item, quantity⟩
@[export num_same] def same (n : Nat) : Nat := n
@[export num_twice] def twice (n : Nat) : Nat × Nat := (n, n)
@[export num_same_int] def sameInt (i : Int) : Int := i
@[export num_twice_int] def twiceInt (i : Int) : Int × Int := (i, i)

theorem negate_get (m : HashMap Nat Int) (k : Nat) : (negate m k).get? k = some (-(m.getD k 0)) := by
  simp [negate]
