/-
Declarations bound to Rust functions of this crate that take Lean functions, checked by
`tests/functions.rs`. As in `foreign.lean`, each model is also exported on its own, so that
the tests can compare what the Rust function computes with what the model says: the export
`x` runs the Rust function, and `x_model` runs the model with the same Lean function.

`iterate` is generic in the type it accumulates, and the exports use it at a string, a big
number, a structure, a nested array and a foreign type.
-/

/-- A value Rust holds for this block: the same `Counter` as in `foreign.lean`. -/
structure Counter where
  n : Nat

@[extern "counter_zero"] def Counter.zero : Counter := ⟨0⟩
@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n

/-- A structure of the block, which crosses as the generated Rust type. -/
structure Pt where
  x : UInt64
  label : String
  deriving Inhabited

/-! The bound declarations, each with its model. -/

def applyTwiceModel (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)
@[extern "apply_twice"] def applyTwice (f : UInt64 → UInt64) (x : UInt64) : UInt64 := applyTwiceModel f x

def countWhereModel (p : String → Bool) (xs : Array String) : Nat := (xs.filter p).size
@[extern "count_where"] def countWhere (p : @& (String → Bool)) (xs : @& Array String) : Nat :=
  countWhereModel p xs

def iterateModel {β : Type} (f : β → Nat → β) (init : β) (n : Nat) : β := (List.range n).foldl f init
@[extern "iterate"] def iterate {β : Type} (f : @& (β → Nat → β)) (init : β) (n : @& Nat) : β :=
  iterateModel f init n

def bothModel (f : Nat → String) (p : Nat × Nat) : String × String := (f p.1, f p.2)
@[extern "both"] def both (f : Nat → String) (p : Nat × Nat) : String × String := bothModel f p

def tryAllModel (f : UInt64 → Except String UInt64) (xs : Array UInt64) : Except String (Array UInt64) :=
  xs.mapM f
@[extern "try_all"] def tryAll (f : @& (UInt64 → Except String UInt64)) (xs : Array UInt64) :
    Except String (Array UInt64) := tryAllModel f xs

def swapModel {α β : Type} (p : α × β) : β × α := (p.2, p.1)
@[extern "swap"] def swap {α β : Type} (p : α × β) : β × α := swapModel p

/-! What can be proved of a bound declaration that takes a function is what its model says. -/

theorem applyTwice_id (x : UInt64) : applyTwice id x = x := rfl
theorem countWhere_le (p : String → Bool) (xs : Array String) : countWhere p xs ≤ xs.size := by
  simp [countWhere, countWhereModel, Array.size_filter_le]
theorem iterate_zero {β : Type} (f : β → Nat → β) (init : β) : iterate f init 0 = init := rfl
theorem iterate_succ {β : Type} (f : β → Nat → β) (init : β) (n : Nat) :
    iterate f init (n + 1) = f (iterate f init n) n := by
  simp [iterate, iterateModel, List.range_succ]
theorem swap_swap {α β : Type} (p : α × β) : swap (swap p) = p := rfl

/-! The exports: each Lean function captures arguments of the export. -/

@[export twice_add] def twiceAdd (x k : UInt64) : UInt64 := applyTwice (· + k) x
@[export twice_add_model] def twiceAddModel (x k : UInt64) : UInt64 := applyTwiceModel (· + k) x

@[export count_length] def countLength (xs : Array String) (n : Nat) : Nat := countWhere (·.length == n) xs
@[export count_length_model] def countLengthModel (xs : Array String) (n : Nat) : Nat :=
  countWhereModel (·.length == n) xs

@[export joined] def joined (n : Nat) (sep : String) : String := iterate (fun s i => s ++ sep ++ toString i) "" n
@[export joined_model] def joinedModel (n : Nat) (sep : String) : String :=
  iterateModel (fun s i => s ++ sep ++ toString i) "" n

/-- A polynomial in `x` with the coefficients `0, 1, …, n - 1`: a big number soon. -/
@[export poly] def poly (n x : Nat) : Nat := iterate (fun acc i => acc * x + i) 0 n
@[export poly_model] def polyModel (n x : Nat) : Nat := iterateModel (fun acc i => acc * x + i) 0 n

@[export walk] def walk (n : Nat) (start : Pt) : Pt :=
  iterate (fun p i => { p with x := p.x * 3 + i.toUInt64, label := p.label ++ toString (i % 10) }) start n
@[export walk_model] def walkModel (n : Nat) (start : Pt) : Pt :=
  iterateModel (fun p i => { p with x := p.x * 3 + i.toUInt64, label := p.label ++ toString (i % 10) }) start n

@[export rows] def rows (n : Nat) (width : UInt64) : Array (Array UInt64) :=
  iterate (fun a i => a.push ((Array.range width.toNat).map (·.toUInt64 * i.toUInt64))) #[] n
@[export rows_model] def rowsModel (n : Nat) (width : UInt64) : Array (Array UInt64) :=
  iterateModel (fun a i => a.push ((Array.range width.toNat).map (·.toUInt64 * i.toUInt64))) #[] n

/-- A foreign value accumulated: each step calls another trusted function, `Counter.incr`. -/
@[export bump] def bump (c : Counter) (n : Nat) : Counter := iterate (fun c _ => c.incr) c n
@[export bump_value] def bumpValue (c : Counter) (n : Nat) : Nat := (iterate (fun c _ => c.incr) c n).value

@[export both_show] def bothShow (a b : Nat) (pre : String) : String × String := both (fun n => pre ++ toString n) (a, b)
@[export both_show_model] def bothShowModel (a b : Nat) (pre : String) : String × String :=
  bothModel (fun n => pre ++ toString n) (a, b)

/-- Halves each number, and fails at the first odd one above `limit`. -/
@[export halves] def halves (xs : Array UInt64) (limit : UInt64) : Except String (Array UInt64) :=
  tryAll (fun x => if x % 2 == 1 && x > limit then .error s!"odd {x}" else .ok (x / 2)) xs
@[export halves_model] def halvesModel (xs : Array UInt64) (limit : UInt64) : Except String (Array UInt64) :=
  tryAllModel (fun x => if x % 2 == 1 && x > limit then .error s!"odd {x}" else .ok (x / 2)) xs

@[export swapped] def swapped (s : String) (n : Nat) : Nat × String := swap (s, n)

/-- A function that is a closed term: Lean keeps it as a constant, which every thread reads. -/
def square (x : UInt64) : UInt64 := x * x
@[export twice_square] def twiceSquare (x : UInt64) : UInt64 := applyTwice square x

/-- A function of two arguments given where one of one is taken: what it returns for the first
is a function, which the second call applies. -/
def pick (k : UInt64) : UInt64 → UInt64 := if k % 2 == 0 then (· + k) else (· * k)
@[export twice_pick] def twicePick (x k : UInt64) : UInt64 := applyTwice (pick k) x
@[export twice_pick_model] def twicePickModel (x k : UInt64) : UInt64 := applyTwiceModel (pick k) x
