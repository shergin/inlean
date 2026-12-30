import Inlean
/-
Collections of `import Inlean` over types whose Rust types the crate chose (`BitVec 256`,
`BitVec 128`, `Nat`), checked by `tests/collections.rs`. Such a collection holds the crate's
values: what is put in is converted to one, and what is read out is converted back, in the
middle of Lean's computation. The theorems say that what is read is what was put in. The
conversions of the crate make that true of the program.
-/

open Inlean

instantiate Vec (BitVec 256)
instantiate Vec (BitVec 128)
instantiate VecDeque Nat
instantiate HashMap String (BitVec 256)
instantiate HashMap String Nat

/-! What comes from Rust, pushed and read back. -/

@[export coll_pushed] def pushed (v : Vec (BitVec 256)) (x : BitVec 256) : Option (BitVec 256) :=
  (v.push x).back?
@[export coll_pushed_same] def pushedSame (v : Vec (BitVec 256)) (x : BitVec 256) : Bool :=
  (v.push x).back? == some x

theorem pushed_eq (v : Vec (BitVec 256)) (x : BitVec 256) : pushed v x = some x := by simp [pushed]
theorem pushedSame_true (v : Vec (BitVec 256)) (x : BitVec 256) : pushedSame v x = true := by
  simp [pushedSame]

/-! What Lean computed, which Rust has never seen. -/

@[export coll_computed_same] def computedSame (a b : BitVec 256) : Bool :=
  ((Vec.empty : Vec (BitVec 256)).push (a * b + 1)).back? == some (a * b + 1)
@[export coll_power_same] def powerSame (k : UInt16) : Bool :=
  let x := 2 ^ k.toNat + 1
  ((VecDeque.empty : VecDeque Nat).pushFront x).front? == some x

theorem computedSame_true (a b : BitVec 256) : computedSame a b = true := by simp [computedSame]
theorem powerSame_true (k : UInt16) : powerSame k = true := by simp [powerSame]

/-! Stored as a value of a map. -/

@[export coll_stored] def stored (m : HashMap String (BitVec 256)) (k : String) (x : BitVec 256) :
    Option (BitVec 256) := (m.insert k x).get? k
@[export coll_stored_same] def storedSame (m : HashMap String (BitVec 256)) (k : String) (x : BitVec 256) :
    Bool := (m.insert k (x + 1)).get? k == some (x + 1)
@[export coll_square] def square (m : HashMap String Nat) (k : String) : HashMap String Nat :=
  m.insert k (m.getD k 0 * m.getD k 0)

theorem stored_eq (m : HashMap String (BitVec 256)) (k : String) (x : BitVec 256) : stored m k x = some x := by
  simp [stored]
theorem storedSame_true (m : HashMap String (BitVec 256)) (k : String) (x : BitVec 256) :
    storedSame m k x = true := by simp [storedSame]
theorem square_get (m : HashMap String Nat) (k : String) (n : Nat) (h : m.get? k = some n) :
    (square m k).get? k = some (n * n) := by
  simp at h
  simp [square, h]

/-- Each element is given to a Lean function: the largest, and how many are equal to it. -/
@[export coll_largest] def largest (v : Vec (BitVec 256)) : BitVec 256 × Nat :=
  let x := v.foldl (fun a x => if a < x then x else a) 0
  (x, (v.filter (· == x)).size)

/-! A `Nat` that is an operation's own, an index or a size, beside elements of the crate's types.
`addSizes` is a function that the crate trusts, which has the crate's `Nat` throughout. -/

@[extern "add_sizes"] def addSizes (v : @& Vec (BitVec 256)) (n : Nat) (k : @& Nat) : Nat := v.items.size + n + k

@[export coll_at] def at' (v : Vec (BitVec 256)) (i : Nat) : Option (BitVec 256) × BitVec 256 :=
  (v.get? i, v.getD i 7)
@[export coll_replaced] def replaced (d : VecDeque Nat) (i : Nat) : Nat × Bool := (d.getD i (i * i), d.isEmpty)
@[export coll_added] def added (v : Vec (BitVec 256)) (m : HashMap String Nat) (n : Nat) : Nat := addSizes v n m.size

theorem added_eq (v : Vec (BitVec 256)) (m : HashMap String Nat) (n : Nat) : added v m n = v.size + n + m.size := by
  simp [added, addSizes]

/-! `BitVec 128`, whose Rust type has only the numbers below `2 ^ 64`. -/

@[export coll_narrow_same] def narrowSame (k : UInt8) : Bool :=
  let x : BitVec 128 := BitVec.ofNat 128 (2 ^ k.toNat + 1)
  ((Vec.empty : Vec (BitVec 128)).push x).back? == some x

theorem narrowSame_true (k : UInt8) : narrowSame k = true := by simp [narrowSame]
