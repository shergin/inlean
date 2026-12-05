import Inlean
open Inlean

/-
The collections of `import Inlean` held in Rust's `Arc` (`instantiate ... as Arc`), checked by
the tests in `tests/`. The script functions are those of `collections.lean`, over the same
types, so the tests compare these runs with that block's models and with Rust's collections.
Then: changes in place and on copies, an `Arc` read out of a collection, a structure with an
`Arc`-held field, a map whose values are held in `Arc`s, a type held in an `Arc` under two
spellings, and a mark written by hand.
-/

opaque Url : Type

instantiate Vec UInt64 as Arc
instantiate Vec String as Arc
instantiate Vec Bool as Arc
instantiate VecDeque UInt64 as Arc
instantiate VecDeque String as Arc
instantiate HashMap UInt64 UInt64 as Arc
instantiate HashMap String UInt64 as Arc
instantiate HashSet UInt64 as Arc
instantiate HashSet String as Arc
instantiate Vec Url as Arc
-- A plain collection of collections held in `Arc`s.
instantiate Vec (Vec UInt64)
-- A map whose values are held in `Arc`s (`Vec UInt64` is, above).
instantiate HashMap String (Vec UInt64)
-- The same type under another spelling, without `as Arc`: it is still held in an `Arc`.
instantiate HashSet (UInt64)
-- Held in an `Arc` by a mark written by hand.
instantiate VecDeque Bool
/-- The mark that `as Arc` would write. -/
def boolsHeld : Inlean.HeldIn (Inlean.VecDeque Bool) := ⟨.arc⟩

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

def vecRun [Vec.Ops α] [ToString α] (mk : UInt64 → α) (v : Vec α) (steps : Array Step) : Vec α × Array String :=
  steps.foldl (vecStep mk) (v, #[])

def even (b : UInt64) : Bool := b % 2 == 0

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

def mapRun [BEq K] [Hashable K] [LawfulBEq K] [HashMap.Ops K UInt64] [ToString K] (mk : UInt64 → K)
    (m : HashMap K UInt64) (steps : Array Step) : HashMap K UInt64 × Array String :=
  steps.foldl (mapStep mk) (m, #[])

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

def setRun [BEq K] [Hashable K] [LawfulBEq K] [HashSet.Ops K] [ToString K] (mk : UInt64 → K)
    (s : HashSet K) (steps : Array Step) : HashSet K × Array String :=
  steps.foldl (setStep mk) (s, #[])

@[export arc_vec_u64_run] def vecU64Run (v : Vec UInt64) (steps : Array Step) := vecRun id v steps
@[export arc_vec_string_run] def vecStringRun (v : Vec String) (steps : Array Step) := vecRun toString v steps
@[export arc_vec_bool_run] def vecBoolRun (v : Vec Bool) (steps : Array Step) := vecRun even v steps
@[export arc_deque_u64_run] def dequeU64Run (d : VecDeque UInt64) (steps : Array Step) :=
  steps.foldl (dequeStep id) (d, #[])
@[export arc_deque_string_run] def dequeStringRun (d : VecDeque String) (steps : Array Step) :=
  steps.foldl (dequeStep toString) (d, #[])
@[export arc_map_u64_run] def mapU64Run (m : HashMap UInt64 UInt64) (steps : Array Step) := mapRun id m steps
@[export arc_map_u64_empty] def mapU64Empty (_u : UInt8) : HashMap UInt64 UInt64 := {}
@[export arc_map_string_run] def mapStringRun (m : HashMap String UInt64) (steps : Array Step) := mapRun toString m steps
@[export arc_map_string_empty] def mapStringEmpty (_u : UInt8) : HashMap String UInt64 := {}
@[export arc_set_u64_run] def setU64Run (s : HashSet UInt64) (steps : Array Step) := setRun id s steps
@[export arc_set_u64_empty] def setU64Empty (_u : UInt8) : HashSet UInt64 := {}
@[export arc_set_string_run] def setStringRun (s : HashSet String) (steps : Array Step) := setRun toString s steps
@[export arc_set_string_empty] def setStringEmpty (_u : UInt8) : HashSet String := {}

/-! Changes, copies and pointers. -/

@[export arc_restock] def restock (m : HashMap String UInt64) (k : String) (x : UInt64) : HashMap String UInt64 :=
  m.insert k x
@[export arc_price] def price (m : HashMap String UInt64) (k : String) : UInt64 := m.getD k 0
@[export arc_same] def same (m : HashMap String UInt64) : HashMap String UInt64 := m
@[export arc_listing] def listing (m : HashMap String UInt64) : Array (String × UInt64) := m.toArray
@[export arc_keys] def keys (m : HashMap String UInt64) : Array String := m.keys
@[export arc_kept_and_changed] def keptAndChanged (m : HashMap String UInt64) (k : String) :
    HashMap String UInt64 × HashMap String UInt64 := (m, m.insert k 0)
@[export arc_push] def push (v : Vec UInt64) (x : UInt64) : Vec UInt64 := v.push x
@[export arc_same_vec] def sameVec (v : Vec UInt64) : Vec UInt64 := v
@[export arc_row] def row (rows : Vec (Vec UInt64)) (i : UInt64) : Vec UInt64 := rows.getD i.toNat {}
@[export arc_grow] def grow (rows : Vec (Vec UInt64)) (x : UInt64) : Vec (Vec UInt64) :=
  rows.push ((rows.getD 0 {}).push x)
@[export arc_tag] def tag (m : HashMap String (Vec UInt64)) (k : String) (x : UInt64) : HashMap String (Vec UInt64) :=
  m.insert k ((m.getD k {}).push x)
@[export arc_tagged] def tagged (m : HashMap String (Vec UInt64)) (k : String) : Vec UInt64 := m.getD k {}
@[export arc_both_spellings] def bothSpellings (s : HashSet UInt64) (t : HashSet (UInt64)) (k : UInt64) :
    HashSet UInt64 × HashSet (UInt64) := (s.insert k, t.erase k)
@[export arc_bools] def bools (d : VecDeque Bool) (b : Bool) : VecDeque Bool := d.pushBack b
@[export arc_urls_size] def urlsSize (v : Vec Url) : UInt64 := v.size.toUInt64
@[export arc_urls_push] def urlsPush (v : Vec Url) (u : Url) : Vec Url := v.push u
@[export arc_urls_keep] def urlsKeep (v : Vec Url) : Vec Url := v

/-- A structure of the block with a field held in an `Arc`. -/
structure Ledger where
  name : String
  prices : HashMap String UInt64

@[export arc_ledger_add] def Ledger.add (l : Ledger) (k : String) (x : UInt64) : Ledger :=
  { l with prices := l.prices.insert k x }
@[export arc_ledger_price] def Ledger.price (l : Ledger) (k : String) : UInt64 := l.prices.getD k 0

theorem restock_get (m : HashMap String UInt64) (k : String) (x : UInt64) : (restock m k x).get? k = some x := by
  simp [restock]
theorem listing_size (m : HashMap String UInt64) : (listing m).size = m.size := by simp [listing]
