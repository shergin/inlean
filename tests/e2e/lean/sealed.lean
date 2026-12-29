/-
Structures with a proof as a field, checked by `tests/sealed.rs`. Rust code holds their values,
reads them and passes them back, and only the functions here make one.
-/
import Std.Data.HashMap

/-- A list in ascending order. -/
structure Sorted where
  items : Array UInt32
  sorted : items.toList.Pairwise (· ≤ ·)
  deriving DecidableEq, Hashable

/-- Tests its argument. -/
@[export se_sorted]
def Sorted.of? (items : Array UInt32) : Option Sorted :=
  if h : items.toList.Pairwise (· ≤ ·) then some ⟨items, h⟩ else none

/-- Proves its result, so nothing is tested. -/
@[export se_single]
def Sorted.single (x : UInt32) : Sorted := ⟨#[x], by simp⟩

@[export se_len] def Sorted.len (s : Sorted) : Nat := s.items.size

/-- The least element. It is the first one, which `min_le` rests on. -/
@[export se_min] def Sorted.min (s : Sorted) : Option UInt32 := s.items[0]?

theorem Sorted.min_le (s : Sorted) (m : UInt32) (h : s.min = some m) : ∀ x ∈ s.items, m ≤ x := by
  obtain ⟨⟨items⟩, sorted⟩ := s
  cases items with
  | nil => simp [Sorted.min] at h
  | cons a rest =>
    simp [Sorted.min] at h
    subst h
    simpa using (List.pairwise_cons.mp sorted).1

@[export se_same] def Sorted.same (s : Sorted) : Sorted := s

-- Two proofs and two stored fields, all of them numbers.

structure Range where
  lo : UInt32
  le : lo ≤ 100
  hi : UInt32
  ok : lo ≤ hi

@[export se_range]
def Range.of? (lo hi : UInt32) : Option Range :=
  if h : lo ≤ 100 ∧ lo ≤ hi then some ⟨lo, h.1, hi, h.2⟩ else none

@[export se_width] def Range.width (r : Range) : UInt32 := r.hi - r.lo

/-- The subtraction does not wrap, because `lo ≤ hi`. -/
theorem Range.width_le (r : Range) : r.width ≤ r.hi := by
  have ok := UInt32.le_iff_toNat_le.mp r.ok
  rw [UInt32.le_iff_toNat_le, Range.width, UInt32.toNat_sub_of_le _ _ r.ok]
  omega

-- One stored field, of a number that may be a heap object. The proof comes first in `Before`.

structure Pos where
  n : Nat
  h : 0 < n

@[export se_pos] def Pos.of? (n : Nat) : Option Pos := if h : 0 < n then some ⟨n, h⟩ else none
@[export se_pred] def Pos.pred (p : Pos) : Nat := p.n - 1
@[export se_double] def Pos.double (p : Pos) : Pos := ⟨2 * p.n, by have := p.h; omega⟩

theorem Pos.pred_succ (p : Pos) : p.pred + 1 = p.n := by have := p.h; simp [Pos.pred]; omega

structure Before where
  h : 1 = 1
  n : UInt64

@[export se_before] def before (n : UInt64) : Before := ⟨rfl, n⟩
@[export se_after] def after (b : Before) : UInt64 := b.n + 1

-- No stored field.

structure Witness : Type where
  h : 1 + 1 = 2

@[export se_witness] def witness (_n : UInt8) : Witness := ⟨rfl⟩
@[export se_witnesses] def witnesses (w : Witness) (n : UInt8) : Array Witness := Array.replicate n.toNat w

-- A structure that extends another.

structure Wider extends Pos where
  label : String
  short : label.length < 10

@[export se_wider]
def Wider.of? (p : Pos) (label : String) : Option Wider :=
  if h : label.length < 10 then some ⟨p, label, h⟩ else none

@[export se_wider_n] def Wider.count (w : Wider) : Nat := w.n + w.label.length

-- Over an array and over a list, each with a proof about its length.

/-- An array with an element. -/
structure NonEmpty where
  items : Array String
  nonempty : 0 < items.size

@[export se_non_empty]
def NonEmpty.of? (items : Array String) : Option NonEmpty :=
  if h : 0 < items.size then some ⟨items, h⟩ else none

/-- Total: the proof says that there is a first element. -/
@[export se_first] def NonEmpty.first (s : NonEmpty) : String := s.items[0]'s.nonempty

@[export se_push]
def NonEmpty.push (s : NonEmpty) (a : String) : NonEmpty := ⟨s.items.push a, by simp⟩

theorem NonEmpty.first_push (s : NonEmpty) (a : String) : (s.push a).first = s.first := by
  simp [NonEmpty.first, NonEmpty.push, Array.getElem_push, s.nonempty]

structure Bounded where
  values : List UInt32
  top : UInt32
  few : values.length ≤ 3

@[export se_bounded]
def Bounded.of? (values : List UInt32) (top : UInt32) : Option Bounded :=
  if h : values.length ≤ 3 then some ⟨values.map (min top), top, by simpa using h⟩ else none

@[export se_total] def Bounded.total (b : Bounded) : UInt32 := b.values.foldl (· + ·) b.top

-- As the argument of a type parameter: of a structure without a proof, and of an export.

structure Pair (α β : Type) where
  first : α
  second : β

@[export se_pair] def pair (s : Sorted) (p : Pos) : Pair Sorted (Option Pos) := ⟨s, some p⟩
@[export se_unpair] def unpair (p : Pair Sorted (Option Pos)) : Sorted := p.first
@[export se_pick] def pick {α : Type} (a b : α) (first : Bool) : α := if first then a else b

-- Inside other types.

structure Report where
  title : String
  data : Sorted
  range : Option Range

@[export se_report]
def report (title : String) (data : Sorted) (range : Option Range) : Report := ⟨title, data, range⟩

@[export se_reported] def reported (r : Report) : Sorted × Option Range := (r.data, r.range)

@[export se_all]
def all (xs : Array (Array UInt32)) : Array Sorted := xs.filterMap Sorted.of?

@[export se_longest]
def longest (xs : Array Sorted) : Option Sorted :=
  xs.foldl (fun best s =>
    match best with
    | none => some s
    | some b => if b.len < s.len then some s else some b) none

@[export se_swap] def swap (p : Sorted × Pos) : Pos × Sorted := (p.2, p.1)

@[export se_index]
def index (xs : Array Sorted) : Std.HashMap Sorted Nat :=
  (xs.zipIdx).foldl (fun m (s, i) => m.insert s i) {}

@[export se_look_up]
def lookUp (m : Std.HashMap Sorted Nat) (s : Sorted) : Option Nat := m[s]?
