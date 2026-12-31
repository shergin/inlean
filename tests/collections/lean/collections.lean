import Inlean
open Inlean

/-
The collections of `import Inlean` (`Vec`, `VecDeque`, `HashMap` and `HashSet`) at many element
types, checked by the tests in `tests/`. In a block each collection is the Rust collection
itself, and its operations run Rust's code.

Each collection is driven by a script of operations, `Array (UInt8 × UInt64 × UInt64)`: one
function plays it over the Rust collection and another over Lean's own (`Array` for `Vec` and
`VecDeque`, `Std.HashMap` and `Std.HashSet` for the hash tables), and each writes down what it
saw. The tests play the same script over Rust's collection directly, and compare all three.
The script functions are generic over the collection's class and are exported at more than
one element type.
-/

/-! Element types: an opaque type of the crate, a structure of the block, and a structure that
holds collections. -/

opaque Url : Type

structure Point where
  x : UInt32
  y : UInt32
  deriving DecidableEq, Hashable

instantiate Vec UInt64
instantiate Vec String
instantiate Vec Bool
instantiate Vec Unit
instantiate Vec UInt8
instantiate Vec Int32
instantiate Vec (Option String)
instantiate Vec (UInt32 × String)
instantiate Vec (String × UInt32)
instantiate Vec Point
instantiate Vec (Vec String)
instantiate Vec Url
instantiate VecDeque UInt64
instantiate VecDeque String
instantiate VecDeque (Option String)
instantiate VecDeque Url
instantiate HashMap UInt64 UInt64
instantiate HashMap String UInt64
instantiate HashMap Point String
instantiate HashMap (UInt8 × UInt16) String
instantiate HashMap UInt32 Bool
instantiate HashMap String (Vec UInt64)
instantiate HashMap String Url
instantiate HashSet UInt64
instantiate HashSet String
instantiate HashSet Point
instantiate HashSet (Option String)
instantiate Vec (Vec Url)

structure Inventory where
  name : String
  items : Vec String
  stock : HashMap String UInt64

/-! Scripts. -/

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

def even (b : UInt64) : Bool := b % 2 == 0

@[export vec_u64_run] def vecU64Run (v : Vec UInt64) (steps : Array Step) := vecRun id v steps
@[export vec_u64_model] def vecU64Model (v : Array UInt64) (steps : Array Step) := arrayRun id v steps
@[export vec_string_run] def vecStringRun (v : Vec String) (steps : Array Step) := vecRun toString v steps
@[export vec_string_model] def vecStringModel (v : Array String) (steps : Array Step) := arrayRun toString v steps
@[export vec_bool_run] def vecBoolRun (v : Vec Bool) (steps : Array Step) := vecRun even v steps
@[export vec_bool_model] def vecBoolModel (v : Array Bool) (steps : Array Step) := arrayRun even v steps

/-- One step over a Rust `VecDeque`. -/
def dequeStep [VecDeque.Ops α] [ToString α] (mk : UInt64 → α) (st : VecDeque α × Array String) (step : Step) :
    VecDeque α × Array String :=
  let (d, log) := st
  let (code, a, b) := step
  match code % 14 with
  | 13 => (d, log.push (toString (d.getD (index a) (mk b))))
  | 0 => (d.pushBack (mk b), log)
  | 1 => (d.pushFront (mk b), log)
  | 2 => (d.popBack, log)
  | 3 => (d.popFront, log)
  | 4 => (d, log.push (showOpt d.front?))
  | 5 => (d, log.push (showOpt d.back?))
  | 6 => (d, log.push s!"{d.size} {d.isEmpty}")
  | 7 => (d, log.push (showOpt (d.get? (index a))))
  | 8 => (d, log.push (joined d.toArray))
  | 9 => (VecDeque.ofArray #[mk a, mk b], log)
  | 10 => ({}, log)
  | 11 => (d, log.push (Id.run do
      let mut out : Array String := #[]
      for x in d do
        out := out.push (toString x)
      return ",".intercalate out.toList))
  | _ => let e := d.pushFront (mk a); (e, log.push s!"{d.size} {e.size}")

def dequeModelStep [ToString α] (mk : UInt64 → α) (st : Array α × Array String) (step : Step) :
    Array α × Array String :=
  let (d, log) := st
  let (code, a, b) := step
  match code % 14 with
  | 13 => (d, log.push (toString ((d[index a]?).getD (mk b))))
  | 0 => (d.push (mk b), log)
  | 1 => (#[mk b] ++ d, log)
  | 2 => (d.pop, log)
  | 3 => (d.extract 1 d.size, log)
  | 4 => (d, log.push (showOpt d[0]?))
  | 5 => (d, log.push (showOpt d.back?))
  | 6 => (d, log.push s!"{d.size} {d.isEmpty}")
  | 7 => (d, log.push (showOpt d[index a]?))
  | 8 | 11 => (d, log.push (joined d))
  | 9 => (#[mk a, mk b], log)
  | 10 => (#[], log)
  | _ => (#[mk a] ++ d, log.push s!"{d.size} {d.size + 1}")

@[export deque_u64_run] def dequeU64Run (d : VecDeque UInt64) (steps : Array Step) :=
  steps.foldl (dequeStep id) (d, #[])
@[export deque_u64_model] def dequeU64Model (d : Array UInt64) (steps : Array Step) :=
  steps.foldl (dequeModelStep id) (d, #[])
@[export deque_string_run] def dequeStringRun (d : VecDeque String) (steps : Array Step) :=
  steps.foldl (dequeStep toString) (d, #[])
@[export deque_string_model] def dequeStringModel (d : Array String) (steps : Array Step) :=
  steps.foldl (dequeModelStep toString) (d, #[])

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

@[export map_u64_run] def mapU64Run (m : HashMap UInt64 UInt64) (steps : Array Step) := mapRun id m steps
@[export map_u64_model] def mapU64Model (entries : Array (UInt64 × UInt64)) (steps : Array Step) :=
  stdMapRun id entries steps
@[export map_u64_empty] def mapU64Empty (_u : UInt8) : HashMap UInt64 UInt64 := {}
@[export map_string_run] def mapStringRun (m : HashMap String UInt64) (steps : Array Step) := mapRun toString m steps
@[export map_string_model] def mapStringModel (entries : Array (String × UInt64)) (steps : Array Step) :=
  stdMapRun toString entries steps
@[export map_string_empty] def mapStringEmpty (_u : UInt8) : HashMap String UInt64 := HashMap.empty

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

@[export set_u64_run] def setU64Run (s : HashSet UInt64) (steps : Array Step) := setRun id s steps
@[export set_u64_model] def setU64Model (elements : Array UInt64) (steps : Array Step) := stdSetRun id elements steps
@[export set_u64_empty] def setU64Empty (_u : UInt8) : HashSet UInt64 := ∅
@[export set_string_run] def setStringRun (s : HashSet String) (steps : Array Step) := setRun toString s steps
@[export set_string_model] def setStringModel (elements : Array String) (steps : Array Step) :=
  stdSetRun toString elements steps
@[export set_string_empty] def setStringEmpty (_u : UInt8) : HashSet String := default

/-! Element types, one operation or two each. -/

@[export vec_string_get_or] def vecStringGetOr (v : Vec String) (i : UInt64) (fallback : String) : String :=
  v.getD (index i) fallback
/-- Every operation that takes an index, at `i`: `get?`, `getD`, `v[i]`, `set` and `truncate`. -/
def atIndex [Vec.Ops α] (v : Vec α) (i : Nat) (x : α) : Option α × α × Option α × Vec α × Vec α :=
  (v.get? i, v.getD i x, if h : i < v.size then some v[i] else none, v.set i x, v.truncate i)
def atIndexModel (v : Array α) (i : Nat) (x : α) : Option α × α × Option α × Array α × Array α :=
  (v[i]?, (v[i]?).getD x, v[i]?, v.setIfInBounds i x, v.extract 0 i)
@[export vec_u64_at] def vecU64At (v : Vec UInt64) (i : Nat) (x : UInt64) := atIndex v i x
@[export vec_u64_at_model] def vecU64AtModel (v : Array UInt64) (i : Nat) (x : UInt64) := atIndexModel v i x
@[export vec_string_at] def vecStringAt (v : Vec String) (i : Nat) (x : String) := atIndex v i x
@[export vec_string_at_model] def vecStringAtModel (v : Array String) (i : Nat) (x : String) := atIndexModel v i x
/-- What there is at `i`, by `get?` and by `v[i]`, and the sizes of `v`, `v.set i ()` and `v.truncate i`. -/
@[export vec_unit_at] def vecUnitAt (v : Vec Unit) (i : Nat) : Option Unit × Option Unit × Nat × Nat × Nat :=
  (v.get? i, if h : i < v.size then some v[i] else none, v.size, (v.set i ()).size, (v.truncate i).size)
@[export deque_string_get_or] def dequeStringGetOr (d : VecDeque String) (i : UInt64) (fallback : String) : String :=
  d.getD (index i) fallback
@[export map_string_get_or] def mapStringGetOr (m : HashMap String UInt64) (k : String) (fallback : UInt64) : UInt64 :=
  m.getD k fallback
@[export vec_u8_push] def vecU8Push (v : Vec UInt8) (x : UInt8) : Vec UInt8 := (v.push x).push (x + 1)
@[export vec_i32_sum] def vecI32Sum (v : Vec Int32) : Int32 := Id.run do
  let mut sum : Int32 := 0
  for x in v do
    sum := sum + x
  return sum
@[export vec_i32_negate] def vecI32Negate (v : Vec Int32) : Vec Int32 := Id.run do
  let mut out := v
  for h : i in [0:v.size] do
    out := out.set i (-v[i])
  return out
@[export vec_bool_count] def vecBoolCount (v : Vec Bool) : UInt64 := (v.toArray.filter id).size.toUInt64
@[export vec_option_push] def vecOptionPush (v : Vec (Option String)) (s : String) : Vec (Option String) :=
  (v.push none).push (some s)
@[export vec_option_somes] def vecOptionSomes (v : Vec (Option String)) : Array String := v.toArray.filterMap id
@[export vec_option_get] def vecOptionGet (v : Vec (Option String)) (i : UInt64) : Option (Option String) :=
  v.get? i.toNat
@[export vec_pair_swap] def vecPairSwap (v : Vec (UInt32 × String)) : Vec (String × UInt32) :=
  Vec.ofArray (v.toArray.map fun (a, b) => (b, a))
@[export vec_points] def vecPoints (n : UInt32) : Vec Point := Id.run do
  let mut out : Vec Point := {}
  for i in [0:n.toNat] do
    out := out.push ⟨i.toUInt32, i.toUInt32 * 2⟩
  return out
@[export vec_point_last] def vecPointLast (v : Vec Point) : Option Point := v.back?
@[export vec_nested_push] def vecNestedPush (v : Vec (Vec String)) (s : String) : Vec (Vec String) :=
  (v.push (({} : Vec String).push s)).reverse
@[export vec_nested_sizes] def vecNestedSizes (v : Vec (Vec String)) : Array UInt64 := v.toArray.map (·.size.toUInt64)
@[export vec_nested_flatten] def vecNestedFlatten (v : Vec (Vec String)) : Vec String := Id.run do
  let mut out : Vec String := {}
  for inner in v do
    out := out ++ inner
  return out
@[export deque_option_rotate] def dequeOptionRotate (d : VecDeque (Option String)) : VecDeque (Option String) :=
  match d.front? with
  | some x => d.popFront.pushBack x
  | none => d
@[export map_point_put] def mapPointPut (m : HashMap Point String) (p : Point) (s : String) : HashMap Point String :=
  m.insert p s
@[export map_point_get] def mapPointGet (m : HashMap Point String) (p : Point) : Option String := m[p]?
@[export map_pair_put] def mapPairPut (m : HashMap (UInt8 × UInt16) String) (k : UInt8 × UInt16) (s : String) :
    HashMap (UInt8 × UInt16) String := (m.insert k s).erase (k.1 + 1, k.2)
@[export map_pair_get] def mapPairGet (m : HashMap (UInt8 × UInt16) String) (k : UInt8 × UInt16) : String :=
  m.getD k "?"
@[export map_flags] def mapFlags (ks : Array UInt32) : HashMap UInt32 Bool :=
  ks.foldl (fun m k => m.insert k (!(m.getD k false))) {}
@[export map_nested_add] def mapNestedAdd (m : HashMap String (Vec UInt64)) (k : String) (x : UInt64) :
    HashMap String (Vec UInt64) :=
  m.insert k ((m.getD k {}).push x)
@[export map_nested_total] def mapNestedTotal (m : HashMap String (Vec UInt64)) (k : String) : UInt64 :=
  match m[k]? with
  | some v => v.toArray.foldl (· + ·) 0
  | none => 0
@[export set_points] def setPoints (s : HashSet Point) (p : Point) : HashSet Point × Bool := (s.insert p, s.contains p)
@[export set_options] def setOptions (words : Array (Option String)) : HashSet (Option String) := HashSet.ofArray words
@[export set_options_has] def setOptionsHas (s : HashSet (Option String)) (w : Option String) : Bool := s.contains w

/-! A structure with collections in it. -/

@[export inventory_new] def inventoryNew (name : String) : Inventory := ⟨name, {}, {}⟩
@[export inventory_add] def inventoryAdd (inv : Inventory) (item : String) (n : UInt64) : Inventory :=
  { inv with items := inv.items.push item, stock := inv.stock.insert item (inv.stock.getD item 0 + n) }
@[export inventory_count] def inventoryCount (inv : Inventory) (item : String) : UInt64 := inv.stock.getD item 0

/-! An opaque type of the crate as an element. -/

@[export urls_keep] def urlsKeep (v : Vec Url) : Vec Url := v
@[export urls_push] def urlsPush (v : Vec Url) (u : Url) : Vec Url := v.push u
@[export urls_get] def urlsGet (v : Vec Url) (i : UInt64) : Option Url := v.get? i.toNat
@[export urls_size] def urlsSize (v : Vec Url) : UInt64 := v.size.toUInt64
@[export urls_twice] def urlsTwice (v : Vec Url) (u : Url) : Vec Url × Vec Url := (v, v.push u)
@[export urls_rotate] def urlsRotate (d : VecDeque Url) (u : Url) : VecDeque Url := (d.pushFront u).popBack
@[export urls_get_or] def urlsGetOr (v : Vec Url) (i : UInt64) (fallback : Url) : Url := v.getD i.toNat fallback
@[export urls_front_or] def urlsFrontOr (d : VecDeque Url) (i : UInt64) (fallback : Url) : Url := d.getD i.toNat fallback
@[export urls_index_or] def urlsIndexOr (m : HashMap String Url) (k : String) (fallback : Url) : Url := m.getD k fallback
@[export urls_index] def urlsIndex (m : HashMap String Url) (k : String) : Option Url := m[k]?
@[export urls_put] def urlsPut (m : HashMap String Url) (k : String) (u : Url) : HashMap String Url := m.insert k u

/-! Moves, copies and listings. -/

@[export vec_push_u64] def vecPushU64 (v : Vec UInt64) (x : UInt64) : Vec UInt64 := v.push x
@[export vec_changed_and_kept] def vecChangedAndKept (v : Vec UInt64) : Vec UInt64 × Vec UInt64 := (v, v.set 0 99)
@[export map_changed_and_kept] def mapChangedAndKept (m : HashMap String UInt64) (k : String) (x : UInt64) :
    HashMap String UInt64 × HashMap String UInt64 :=
  let m2 := m.insert k x
  (m, m2)
@[export map_list] def mapList (m : HashMap String UInt64) : Array (String × UInt64) := m.toArray
@[export map_keys] def mapKeys (m : HashMap String UInt64) : Array String := m.keys
@[export map_values] def mapValues (m : HashMap String UInt64) : Array UInt64 := m.values
@[export set_list] def setList (s : HashSet String) : Array String := s.toArray
@[export map_change] def mapChange (m : HashMap String UInt64) (put : Array String) (drop : Array String) :
    HashMap String UInt64 :=
  let m := put.foldl (fun m k => m.insert k k.length.toUInt64) m
  drop.foldl (fun m k => m.erase k) m
@[export set_change] def setChange (s : HashSet String) (put : Array String) (drop : Array String) : HashSet String :=
  drop.foldl (fun s k => s.erase k) (put.foldl (fun s k => s.insert k) s)

/-! Maps and sets born in Lean, by the same insertions in different exports. -/

@[export build_folded] def buildFolded (ks : Array String) : HashMap String UInt64 :=
  ks.foldl (fun m k => m.insert k k.length.toUInt64) {}
@[export build_looped] def buildLooped (ks : Array String) : HashMap String UInt64 := Id.run do
  let mut m : HashMap String UInt64 := HashMap.empty
  for k in ks do
    m := m.insert k k.length.toUInt64
  return m
@[export build_of_array] def buildOfArray (ks : Array String) : HashMap String UInt64 :=
  HashMap.ofArray (ks.map fun k => (k, k.length.toUInt64))
@[export build_set_folded] def buildSetFolded (ks : Array UInt64) : HashSet UInt64 := ks.foldl HashSet.insert {}
@[export build_set_of_array] def buildSetOfArray (ks : Array UInt64) : HashSet UInt64 := HashSet.ofArray ks

/-! A generic function at two element types, and a recursive one. -/

def lastTwo [Vec.Ops α] (v : Vec α) : Option α × Option α := (v.back?, v.pop.back?)
@[export last_two_u64] def lastTwoU64 (v : Vec UInt64) := lastTwo v
@[export last_two_string] def lastTwoString (v : Vec String) := lastTwo v

def drain (d : VecDeque UInt64) (acc : Array UInt64) : Nat → Array UInt64
  | 0 => acc
  | n + 1 =>
    match d.front? with
    | some x => drain d.popFront (acc.push x) n
    | none => acc
@[export deque_drain] def dequeDrain (d : VecDeque UInt64) : Array UInt64 := drain d #[] d.size

/-! Theorems, proved with the library's lemmas. -/

theorem push_size_rfl : ((Vec.empty.push 1).push 2 : Vec UInt64).size = 2 := rfl
theorem push_items_decide : ((({} : Vec UInt64).push 3).push 4).toArray = #[3, 4] := by decide

theorem vecPushU64_size (v : Vec UInt64) (x : UInt64) : (vecPushU64 v x).size = v.size + 1 := by
  simp [vecPushU64]

theorem vecStringGetOr_eq (v : Vec String) (i : UInt64) (fallback : String) :
    vecStringGetOr v i fallback = (v.items[index i]?).getD fallback := by
  simp [vecStringGetOr]

theorem atIndex_eq_atIndexModel [Vec.Ops α] (v : Vec α) (i : Nat) (x : α) :
    let (get, getD, index, set, truncate) := atIndex v i x
    (get, getD, index, set.items, truncate.items) = atIndexModel v.items i x := by
  simp [atIndex, atIndexModel, getElem?_def]

theorem mapStringGetOr_insert (m : HashMap String UInt64) (k : String) (x fallback : UInt64) :
    mapStringGetOr (m.insert k x) k fallback = x := by
  simp [mapStringGetOr]

theorem lastTwo_push [Vec.Ops α] (v : Vec α) (a : α) : (lastTwo (v.push a)).1 = some a := by
  simp [lastTwo]

theorem insert_erase_get (m : HashMap String UInt64) (k j : String) (x : UInt64) (h : j ≠ k) :
    ((m.insert k x).erase j).get? k = some x := by
  simp [h]

theorem erase_get (m : HashMap String UInt64) (k : String) : (m.erase k)[k]? = none := by
  simp

theorem mapChangedAndKept_new (m : HashMap String UInt64) (k : String) (x : UInt64) :
    (mapChangedAndKept m k x).2.get? k = some x ∧ (mapChangedAndKept m k x).1 = m := by
  simp [mapChangedAndKept]

theorem mapList_size (m : HashMap String UInt64) : (mapList m).size = m.size := by simp [mapList]

theorem mem_setList (s : HashSet String) (k : String) : k ∈ setList s ↔ s.contains k := by simp [setList]

theorem inventoryAdd_count (inv : Inventory) (item : String) (n : UInt64) :
    inventoryCount (inventoryAdd inv item n) item = inventoryCount inv item + n := by
  simp [inventoryCount, inventoryAdd]

theorem setPoints_contains (s : HashSet Point) (p : Point) : (setPoints s p).1.contains p := by
  simp [setPoints]

/-! Collections the caller lends: an argument passed by reference stands for the caller's own
collection until Lean needs one of its own. -/

@[extern "urls_address"] opaque urlsAddress (v : @& Vec Url) : UInt64
@[extern "map_address"] opaque mapAddress (m : @& HashMap String UInt64) : UInt64

@[export urls_address] def urlsAddressOf (v : Vec Url) : UInt64 := urlsAddress v
@[export map_address] def mapAddressOf (m : HashMap String UInt64) : UInt64 := mapAddress m
@[export urls_same_size] def urlsSameSize (a b : Vec Url) : Bool := a.size == b.size
@[export urls_appended_size] def urlsAppendedSize (a b : Vec Url) : UInt64 := (a ++ b).size.toUInt64
@[export urls_some] def urlsSome (v : Vec Url) : Option (Vec Url) := some v
@[export urls_with_size] def urlsWithSize (v : Vec Url) : Vec Url × UInt64 := (v, v.size.toUInt64)
@[export urls_in_array] def urlsInArray (v : Vec Url) : Array (Vec Url) := #[v]
@[export urls_nested] def urlsNested (v : Vec Url) : Vec (Vec Url) := ({} : Vec (Vec Url)).push v
@[export inventory_of] def inventoryOf (items : Vec String) (stock : HashMap String UInt64) : Inventory :=
  ⟨"lent", items, stock⟩
/-- `v.size` added up `times` times, by recursion over the lent collection. -/
@[export urls_size_times] def urlsSizeTimes (v : Vec Url) : Nat → UInt64
  | 0 => 0
  | n + 1 => v.size.toUInt64 + urlsSizeTimes v n
/-- Whether every key of `ks` is in `m`, by recursion over the lent map. -/
def allIn (m : HashMap String UInt64) (ks : List String) : Bool :=
  match ks with
  | [] => true
  | k :: rest => m.contains k && allIn m rest
@[export map_all_in] def mapAllIn (m : HashMap String UInt64) (ks : Array String) : Bool := allIn m ks.toList
