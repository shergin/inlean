import Inlean
open Inlean

/-
The operations of the collections of `import Inlean` that take a function, checked by
`tests/functions.rs`: `foldl`, `any`, `all`, `filter`, `map` and `find?` on `Vec` and
`VecDeque`, and `fold`, `any`, `all` and `filter` on `HashMap` and `HashSet`.

Each `*_run` export does all of them over the Rust collection, and each `*_model` export does
the same over Lean's own: an `Array` for `Vec` and `VecDeque`, `Std.HashMap` and `Std.HashSet`
for the tables. The functions passed capture `r`, an argument of the export. The tests compare
both with Rust's own collection doing the same, and compare a table's listing and the order of
its fold with what the Rust table lists.

Then `Vec.foldl` with accumulators of many types, a function that panics, a collection Lean keeps
as a constant, lending, and theorems that use the operations' lemmas.
-/

opaque Url : Type

structure Pt where
  x : UInt64
  label : String
  deriving BEq, Hashable, Inhabited

instantiate Vec UInt64
instantiate Vec String
instantiate Vec Nat
instantiate Vec Pt
instantiate Vec (Vec UInt64)
instantiate Vec Url
instantiate VecDeque UInt64
instantiate VecDeque String
instantiate VecDeque Url
instantiate HashMap String UInt64
instantiate HashMap UInt64 String
instantiate HashMap Nat Nat
instantiate HashMap UInt64 UInt64
instantiate HashSet UInt64
instantiate HashSet String
instantiate HashSet Nat
instantiate Vec UInt32 as Arc
instantiate VecDeque UInt32 as Arc
instantiate HashMap UInt32 UInt32 as Arc
instantiate HashSet UInt32 as Arc

/-- `true` for an element, as the predicates below use it. -/
def picked (key r : UInt64) : Bool := key % 3 == r % 3

/-! A `Vec` and a `VecDeque`: each operation, over the collection and over a Lean array. -/

/-- What the operations of a `Vec` give, with `key` saying what a predicate looks at and
`change` what `map` does: `filter`, `map`, `find?`, `any`, `all`, a fold that lists the keys in
the order it saw them, and a fold into a number. -/
def vecRun [Vec.Ops α] (key : α → UInt64) (change : α → α) (v : Vec α) (r : UInt64) :
    Vec α × Vec α × Option α × Bool × Bool × Array UInt64 × UInt64 :=
  (v.filter (fun a => picked (key a) r), v.map change, v.find? (fun a => picked (key a) r),
   v.any (fun a => picked (key a) r), v.all (fun a => picked (key a) r),
   v.foldl (fun acc a => acc.push (key a)) #[], v.foldl (fun acc a => acc * 31 + key a) r)

def arrayRun (key : α → UInt64) (change : α → α) (v : Array α) (r : UInt64) :
    Array α × Array α × Option α × Bool × Bool × Array UInt64 × UInt64 :=
  (v.filter (fun a => picked (key a) r), v.map change, v.find? (fun a => picked (key a) r),
   v.any (fun a => picked (key a) r), v.all (fun a => picked (key a) r),
   v.foldl (fun acc a => acc.push (key a)) #[], v.foldl (fun acc a => acc * 31 + key a) r)

def dequeRun [VecDeque.Ops α] (key : α → UInt64) (change : α → α) (d : VecDeque α) (r : UInt64) :
    VecDeque α × VecDeque α × Option α × Bool × Bool × Array UInt64 × UInt64 :=
  (d.filter (fun a => picked (key a) r), d.map change, d.find? (fun a => picked (key a) r),
   d.any (fun a => picked (key a) r), d.all (fun a => picked (key a) r),
   d.foldl (fun acc a => acc.push (key a)) #[], d.foldl (fun acc a => acc * 31 + key a) r)

def dequeModel (key : α → UInt64) (change : α → α) (v : Array α) (r : UInt64) :
    Array α × Array α × Option α × Bool × Bool × Array UInt64 × UInt64 :=
  arrayRun key change v r

def natKey (n : Nat) : UInt64 := n.toUInt64
def ptKey (p : Pt) : UInt64 := p.x
def ptChange (r : UInt64) (p : Pt) : Pt := { x := p.x * 2 + r, label := p.label ++ "'" }

@[export vec_u64_run] def vecU64Run (v : Vec UInt64) (r : UInt64) := vecRun id (· * 2 + r) v r
@[export vec_u64_model] def vecU64Model (v : Array UInt64) (r : UInt64) := arrayRun id (· * 2 + r) v r
@[export vec_string_run] def vecStringRun (v : Vec String) (r : UInt64) :=
  vecRun (·.length.toUInt64) (· ++ toString r) v r
@[export vec_string_model] def vecStringModel (v : Array String) (r : UInt64) :=
  arrayRun (·.length.toUInt64) (· ++ toString r) v r
@[export vec_nat_run] def vecNatRun (v : Vec Nat) (r : UInt64) := vecRun natKey (fun n => n * n + r.toNat) v r
@[export vec_nat_model] def vecNatModel (v : Array Nat) (r : UInt64) := arrayRun natKey (fun n => n * n + r.toNat) v r
@[export vec_pt_run] def vecPtRun (v : Vec Pt) (r : UInt64) := vecRun ptKey (ptChange r) v r
@[export vec_pt_model] def vecPtModel (v : Array Pt) (r : UInt64) := arrayRun ptKey (ptChange r) v r
@[export vec_rows_run] def vecRowsRun (v : Vec (Vec UInt64)) (r : UInt64) :=
  vecRun (·.size.toUInt64) (·.push r) v r
@[export vec_rows_model] def vecRowsModel (v : Array (Array UInt64)) (r : UInt64) :=
  arrayRun (·.size.toUInt64) (·.push r) v r
@[export vec_arc_run] def vecArcRun (v : Vec UInt32) (r : UInt64) := vecRun (·.toUInt64) (· + r.toUInt32) v r
@[export vec_arc_model] def vecArcModel (v : Array UInt32) (r : UInt64) := arrayRun (·.toUInt64) (· + r.toUInt32) v r

@[export deque_u64_run] def dequeU64Run (d : VecDeque UInt64) (r : UInt64) := dequeRun id (· * 2 + r) d r
@[export deque_u64_model] def dequeU64Model (v : Array UInt64) (r : UInt64) := dequeModel id (· * 2 + r) v r
@[export deque_string_run] def dequeStringRun (d : VecDeque String) (r : UInt64) :=
  dequeRun (·.length.toUInt64) (· ++ toString r) d r
@[export deque_string_model] def dequeStringModel (v : Array String) (r : UInt64) :=
  dequeModel (·.length.toUInt64) (· ++ toString r) v r
@[export deque_arc_run] def dequeArcRun (d : VecDeque UInt32) (r : UInt64) := dequeRun (·.toUInt64) (· + r.toUInt32) d r
@[export deque_arc_model] def dequeArcModel (v : Array UInt32) (r : UInt64) := dequeModel (·.toUInt64) (· + r.toUInt32) v r

/-! `Vec.foldl` is a loop in Lean, compiled for each function and each accumulator, where the other
folds call their function from Rust. Here it gathers a big `Nat`, a string, a structure, two other
collections and a function, each by a step that gives something else in another order, and the same
is done by `Array.foldl`. The operation `foldl` is run by name as well: `Vec.foldl` does not use it,
and results that older releases committed do. -/

/-- What a fold has seen: how much, the elements from last to first, and the last of them. -/
structure Seen where
  count : Nat
  text : String
  last : Option UInt64

def Seen.add (s : Seen) (key : UInt64) : Seen := ⟨s.count + 1, toString key ++ "," ++ s.text, some key⟩

/-- `x` at the back of `d` if it is even, and at the front if not. -/
def bothEnds (d : VecDeque UInt64) (x : UInt64) : VecDeque UInt64 := if x % 2 == 0 then d.pushBack x else d.pushFront x

def foldRun [Vec.Ops α] (key : α → UInt64) (v : Vec α) (r : UInt64) :
    Nat × String × Seen × VecDeque UInt64 × HashMap UInt64 UInt64 × UInt64 :=
  (v.foldl (fun acc a => acc * 1000003 + (key a).toNat) r.toNat,
   v.foldl (fun acc a => acc ++ toString (key a) ++ ";") (toString r),
   v.foldl (fun acc a => acc.add (key a + r)) ⟨0, "", none⟩,
   v.foldl (fun acc a => bothEnds acc (key a)) {},
   v.foldl (fun acc a => acc.insert (key a % 7) (key a)) {},
   (v.foldl (fun (k : UInt64 → UInt64) a => fun x => k (x * 31 + key a)) id) r)

def foldModel (key : α → UInt64) (v : Array α) (r : UInt64) :
    Nat × String × Seen × VecDeque UInt64 × HashMap UInt64 UInt64 × UInt64 :=
  (v.foldl (fun acc a => acc * 1000003 + (key a).toNat) r.toNat,
   v.foldl (fun acc a => acc ++ toString (key a) ++ ";") (toString r),
   v.foldl (fun acc a => acc.add (key a + r)) ⟨0, "", none⟩,
   v.foldl (fun acc a => bothEnds acc (key a)) {},
   v.foldl (fun acc a => acc.insert (key a % 7) (key a)) {},
   (v.foldl (fun (k : UInt64 → UInt64) a => fun x => k (x * 31 + key a)) id) r)

@[export fold_u64_run] def foldU64Run (v : Vec UInt64) (r : UInt64) := foldRun id v r
@[export fold_u64_model] def foldU64Model (v : Array UInt64) (r : UInt64) := foldModel id v r
@[export fold_string_run] def foldStringRun (v : Vec String) (r : UInt64) := foldRun (·.length.toUInt64) v r
@[export fold_string_model] def foldStringModel (v : Array String) (r : UInt64) := foldModel (·.length.toUInt64) v r
@[export fold_pt_run] def foldPtRun (v : Vec Pt) (r : UInt64) := foldRun ptKey v r
@[export fold_pt_model] def foldPtModel (v : Array Pt) (r : UInt64) := foldModel ptKey v r
@[export fold_arc_run] def foldArcRun (v : Vec UInt32) (r : UInt64) := foldRun (·.toUInt64) v r
@[export fold_arc_model] def foldArcModel (v : Array UInt32) (r : UInt64) := foldModel (·.toUInt64) v r

/-- A fold in a fold, over the numbers of all rows in turn. -/
@[export fold_rows] def foldRows (v : Vec (Vec UInt64)) (r : UInt64) : UInt64 :=
  v.foldl (fun acc row => row.foldl (fun acc x => acc * 31 + x) (acc + r)) r

/-- The keys in the order the operation `foldl` gives them to its function, and a number. -/
@[export fold_by_callback] def foldByCallback (v : Vec UInt64) (r : UInt64) : Array UInt64 × UInt64 :=
  (Vec.Ops.foldl (fun acc a => acc.push a) #[] v, Vec.Ops.foldl (fun acc a => acc * 31 + a) r v)

/-! A `HashMap` and a `HashSet`: each operation, over the Rust table and over Lean's own. The
fold that lists the keys shows the order the fold saw them in, which the test compares with
the Rust table's own listing; `toArray` is compared with the fold in Lean too. -/

def mapRun [BEq K] [Hashable K] [LawfulBEq K] [BEq V] [HashMap.Ops K V] (kk : K → UInt64) (kv : V → UInt64)
    (m : HashMap K V) (r : UInt64) : HashMap K V × Bool × Bool × Array K × UInt64 × Bool :=
  (m.filter (fun k v => picked (kk k + kv v) r), m.any (fun k v => picked (kk k + kv v) r),
   m.all (fun k v => picked (kk k + kv v) r), m.fold (fun acc k _ => acc.push k) #[],
   m.fold (fun acc k v => acc + kk k * kv v) r,
   m.fold (fun acc k v => acc.push (k, v)) #[] == m.toArray)

def mapModel [BEq K] [Hashable K] [LawfulBEq K] (kk : K → UInt64) (kv : V → UInt64)
    (m : Std.HashMap K V) (r : UInt64) : Std.HashMap K V × Bool × Bool × UInt64 :=
  (m.filter (fun k v => picked (kk k + kv v) r), m.toList.any (fun (k, v) => picked (kk k + kv v) r),
   m.toList.all (fun (k, v) => picked (kk k + kv v) r), m.fold (fun acc k v => acc + kk k * kv v) r)

def setRun [BEq K] [Hashable K] [LawfulBEq K] [HashSet.Ops K] (kk : K → UInt64) (s : HashSet K) (r : UInt64) :
    HashSet K × Bool × Bool × Array K × UInt64 × Bool :=
  (s.filter (fun k => picked (kk k) r), s.any (fun k => picked (kk k) r), s.all (fun k => picked (kk k) r),
   s.fold (fun acc k => acc.push k) #[], s.fold (fun acc k => acc + kk k) r,
   s.fold (fun acc k => acc.push k) #[] == s.toArray)

def setModel [BEq K] [Hashable K] [LawfulBEq K] (kk : K → UInt64) (s : Std.HashSet K) (r : UInt64) :
    Std.HashSet K × Bool × Bool × UInt64 :=
  (s.filter (fun k => picked (kk k) r), s.toList.any (fun k => picked (kk k) r),
   s.toList.all (fun k => picked (kk k) r), s.fold (fun acc k => acc + kk k) r)

def strKey (s : String) : UInt64 := s.length.toUInt64

@[export map_su_run] def mapSURun (m : HashMap String UInt64) (r : UInt64) := mapRun strKey id m r
@[export map_su_model] def mapSUModel (m : Std.HashMap String UInt64) (r : UInt64) := mapModel strKey id m r
@[export map_us_run] def mapUSRun (m : HashMap UInt64 String) (r : UInt64) := mapRun id strKey m r
@[export map_us_model] def mapUSModel (m : Std.HashMap UInt64 String) (r : UInt64) := mapModel id strKey m r
@[export map_nn_run] def mapNNRun (m : HashMap Nat Nat) (r : UInt64) := mapRun natKey natKey m r
@[export map_nn_model] def mapNNModel (m : Std.HashMap Nat Nat) (r : UInt64) := mapModel natKey natKey m r
@[export map_arc_run] def mapArcRun (m : HashMap UInt32 UInt32) (r : UInt64) := mapRun (·.toUInt64) (·.toUInt64) m r
@[export map_arc_model] def mapArcModel (m : Std.HashMap UInt32 UInt32) (r : UInt64) := mapModel (·.toUInt64) (·.toUInt64) m r

@[export set_u64_run] def setU64Run (s : HashSet UInt64) (r : UInt64) := setRun id s r
@[export set_u64_model] def setU64Model (s : Std.HashSet UInt64) (r : UInt64) := setModel id s r
@[export set_string_run] def setStringRun (s : HashSet String) (r : UInt64) := setRun strKey s r
@[export set_string_model] def setStringModel (s : Std.HashSet String) (r : UInt64) := setModel strKey s r
@[export set_nat_run] def setNatRun (s : HashSet Nat) (r : UInt64) := setRun natKey s r
@[export set_nat_model] def setNatModel (s : Std.HashSet Nat) (r : UInt64) := setModel natKey s r
@[export set_arc_run] def setArcRun (s : HashSet UInt32) (r : UInt64) := setRun (·.toUInt64) s r
@[export set_arc_model] def setArcModel (s : Std.HashSet UInt32) (r : UInt64) := setModel (·.toUInt64) s r

/-! An opaque type of the crate: what a function costs in copies, since each call gets a value
of its own. `Vec.foldl` reads an element where its function looks at it. -/

@[export urls_count] def urlsCount (v : Vec Url) : Nat := v.foldl (fun n _ => n + 1) 0
@[export urls_count_by_callback] def urlsCountByCallback (v : Vec Url) : Nat := Vec.Ops.foldl (fun n _ => n + 1) 0 v
@[export urls_reversed] def urlsReversed (v : Vec Url) : VecDeque Url := v.foldl VecDeque.pushFront {}
@[export urls_kept] def urlsKept (v : Vec Url) (keep : Bool) : Vec Url := v.filter (fun _ => keep)
@[export urls_none] def urlsNone (v : Vec Url) : Bool := v.any (fun _ => false)

/-! A function that panics: `boom` is a Rust function of this crate that panics at 13, where its
model says `true`. -/

@[extern "boom"] def boom (x : UInt64) : Bool := x != 13 || x == 13

@[export boom_filter] def boomFilter (v : Vec UInt64) : Vec UInt64 := v.filter boom
@[export boom_fold] def boomFold (v : Vec UInt64) : UInt64 := v.foldl (fun acc x => if boom x then acc + x else acc) 0
@[export boom_map] def boomMap (m : HashMap String UInt64) : HashMap String UInt64 := m.filter (fun _ v => boom v)
@[export boom_deque] def boomDeque (d : VecDeque UInt32) : VecDeque UInt32 := d.map (fun x => if boom x.toUInt64 then x + 1 else x)

/-! A collection Lean keeps as a constant, which every thread reads. -/

def table : Vec UInt64 := (List.range 1000).foldl (fun v i => v.push i.toUInt64) {}
def squares : HashMap UInt64 UInt64 := (List.range 1000).foldl (fun m i => m.insert i.toUInt64 (i * i).toUInt64) {}

@[export table_sum] def tableSum (r : UInt64) : UInt64 := table.foldl (fun acc x => acc + x * r) 0
@[export table_picked] def tablePicked (r : UInt64) : Nat := (table.filter (fun x => picked x r)).size
@[export squares_sum] def squaresSum (r : UInt64) : UInt64 := squares.fold (fun acc k v => acc + k * r + v) 0

/-! What the lemmas of the operations prove. -/

section
variable {α : Type} [Vec.Ops α]

theorem filter_size_le (v : Vec α) (p : α → Bool) : (v.filter p).size ≤ v.size := by
  simp [Array.size_filter_le]

theorem map_size (v : Vec α) (f : α → α) : (v.map f).size = v.size := by simp

theorem find?_isSome (v : Vec α) (p : α → Bool) : (v.find? p).isSome ↔ ∃ a, a ∈ v.items ∧ p a := by
  simp

theorem filter_all (v : Vec α) (p : α → Bool) : (v.filter p).all p = true := by
  simp

theorem foldl_push (v : Vec α) (a : α) {β : Type} (f : β → α → β) (init : β) :
    (v.push a).foldl f init = f (v.foldl f init) a := by
  simp

theorem foldl_append (v w : Vec α) {β : Type} (f : β → α → β) (init : β) :
    (v ++ w).foldl f init = w.foldl f (v.foldl f init) := by
  simp

/-- `Vec.foldl` and the operation it does not use are one function. -/
theorem foldl_is_operation (v : Vec α) {β : Type} (f : β → α → β) (init : β) :
    v.foldl f init = Vec.Ops.foldl f init v := by
  rw [Vec.foldl_eq, Vec.Ops.foldl_eq, Vec.Model.foldl]

/-- What the exports above compute is what they compute over the array of the elements. -/
theorem foldRun_eq_foldModel (key : α → UInt64) (v : Vec α) (r : UInt64) : foldRun key v r = foldModel key v.items r := by
  simp only [foldRun, foldModel, Vec.foldl_eq]
end

theorem foldRows_nil (r : UInt64) : foldRows {} r = r := by simp [foldRows]

theorem foldRows_push (v : Vec (Vec UInt64)) (row : Vec UInt64) (r : UInt64) :
    foldRows (v.push row) r = row.items.foldl (fun acc x => acc * 31 + x) (foldRows v r + r) := by
  simp [foldRows]

/-- A fold over a `Vec` that is known is computed. -/
theorem fold_digits : ((((({} : Vec UInt64).push 1).push 2).push 3).foldl (fun acc x => acc * 10 + x) 0) = 123 := by decide

theorem deque_find?_isSome {α : Type} [VecDeque.Ops α] (d : VecDeque α) (p : α → Bool) :
    (d.find? p).isSome ↔ ∃ a, a ∈ d.items ∧ p a := by
  simp

theorem deque_map_size {α : Type} [VecDeque.Ops α] (d : VecDeque α) (f : α → α) : (d.map f).size = d.size := by
  simp

/-- A fold over a map whose step does not care about the order: what it computes is fixed by
what the map holds, whatever order Rust lists the entries in. -/
theorem fold_sum (m : HashMap UInt64 UInt64) :
    m.fold (fun acc _ v => acc + v) 0 = m.content.toList.foldl (fun acc entry => acc + entry.2) 0 := by
  rw [HashMap.fold_eq, ← Array.foldl_toList]
  apply List.Perm.foldl_eq' (HashMap.toArray_perm m)
  intro x _ y _ z
  simp only [UInt64.add_assoc, UInt64.add_comm x.2]

theorem filter_size_le_map (m : HashMap UInt64 UInt64) (p : UInt64 → UInt64 → Bool) :
    (m.filter p).size ≤ m.size := by
  simp [Std.HashMap.size_filter_le_size]

theorem filter_get? (m : HashMap UInt64 UInt64) (p : UInt64 → UInt64 → Bool) (k : UInt64) :
    (m.filter p).get? k = (m.content[k]?).filter (p k) := by
  simp

theorem set_filter_size_le (s : HashSet String) (p : String → Bool) : (s.filter p).size ≤ s.size := by
  simp [Std.HashSet.size_filter_le_size]

theorem set_any_insert (s : HashSet UInt64) (p : UInt64 → Bool) (k : UInt64) (h : p k = true) :
    (s.insert k).any p = true := by
  simp only [HashSet.any_eq, HashSet.content_insert, List.any_eq_true]
  exact ⟨k, by simp, h⟩

/-! A set of pairs and a map with the same entries, side by side: each keeps a shape of its
own, and each lists what it holds. -/

instantiate HashSet (UInt8 × UInt8)
instantiate HashMap UInt8 UInt8

@[export pairs_and_table] def pairsAndTable (entries : Array (UInt8 × UInt8)) (k : UInt8 × UInt8) :
    (Nat × Nat) × (Bool × Bool) × Array (UInt8 × UInt8) × Array (UInt8 × UInt8) :=
  let pairs : HashSet (UInt8 × UInt8) := HashSet.ofArray entries
  let table : HashMap UInt8 UInt8 := HashMap.ofArray entries
  ((pairs.size, table.size), (pairs.contains k, table.get? k.1 == some k.2), pairs.toArray, table.toArray)
@[export pairs_given] def pairsGiven (s : HashSet (UInt8 × UInt8)) (m : HashMap UInt8 UInt8) :
    Array (UInt8 × UInt8) × Array (UInt8 × UInt8) :=
  (s.filter (fun p => p.1 % 2 == 0) |>.toArray, m.filter (fun k _ => k % 2 == 0) |>.toArray)

theorem pairs_listing (s : HashSet (UInt8 × UInt8)) : s.toArray.size = s.content.size := by simp
theorem table_listing (m : HashMap UInt8 UInt8) (k v : UInt8) : (k, v) ∈ m.toArray ↔ m.get? k = some v := by
  simp
