import Inlean
/-
Collections of `import Inlean` over `Nat`, `Int` and `BitVec` of 256 and 512 bits, which hold the
types of `num-bigint` and `ruint`, checked by `tests/collections.rs`. The first functions return
whether a number that was put in is the number read out. It is proved that it always is. The rest use
the operations that have a `Nat` of their own, a size or an index, beside elements that are one.
-/

open Inlean

instantiate Vec Nat
instantiate Vec String
instantiate VecDeque Int
instantiate VecDeque Nat
instantiate HashSet String
instantiate HashMap String (BitVec 256)
instantiate HashMap UInt64 (Array (BitVec 512))

/-- The numbers are products, so none of them is a value that came in. -/
@[export coll_nat_same] def natSame (v : Vec Nat) (a b : Nat) : Bool := (v.push (a * b)).back? == some (a * b)
@[export coll_int_same] def intSame (d : VecDeque Int) (a b : Int) : Bool :=
  (d.pushFront (a * b)).front? == some (a * b)
@[export coll_bv256_same] def bv256Same (m : HashMap String (BitVec 256)) (k : String) (a b : BitVec 256) : Bool :=
  (m.insert k (a * b)).get? k == some (a * b)
@[export coll_bv512_same] def bv512Same (m : HashMap UInt64 (Array (BitVec 512))) (k : UInt64) (a b : BitVec 256) : Bool :=
  let xs := #[a ++ b, b ++ a]
  (m.insert k xs).getD k #[] == xs

theorem natSame_true (v : Vec Nat) (a b : Nat) : natSame v a b = true := by simp [natSame]
theorem intSame_true (d : VecDeque Int) (a b : Int) : intSame d a b = true := by
  simp [intSame, Array.getElem?_append]
theorem bv256Same_true (m : HashMap String (BitVec 256)) (k : String) (a b : BitVec 256) :
    bv256Same m k a b = true := by simp [bv256Same]
theorem bv512Same_true (m : HashMap UInt64 (Array (BitVec 512))) (k : UInt64) (a b : BitVec 256) :
    bv512Same m k a b = true := by simp [bv512Same]

/-- The collections come back to Rust with the libraries' numbers in them. -/
@[export coll_nat_push] def natPush (v : Vec Nat) (n : Nat) : Vec Nat := (v.push n).map (· + 1)

/-! Sizes and indices are Lean's `Nat`, and cross as a `BigUint` where an export takes or returns one. -/

@[export coll_sizes] def sizesOf (v : Vec Nat) (w : Vec String) (d : VecDeque Int) (m : HashMap String (BitVec 256))
    (s : HashSet String) : Array Nat := #[v.size, w.size, d.size, m.size, s.size, if v.isEmpty then 0 else 2 ^ 64 + v.size]
@[export coll_get] def readAt (v : Vec Nat) (i : Nat) : Option Nat := v.get? i
@[export coll_get_d] def readAtD (v : Vec Nat) (i fallback : Nat) : Nat := v.getD i fallback
@[export coll_index] def elementAt (v : Vec Nat) (i : Nat) : Nat := if h : i < v.size then v[i] else 2 ^ 100
@[export coll_sum] def sumAll (v : Vec Nat) : Nat := Id.run do
  let mut sum := 0
  for h : i in [0:v.size] do sum := sum + v[i]'(Membership.get_elem_helper h rfl)
  return sum
@[export coll_set] def writeAt (v : Vec Nat) (i n : Nat) : Vec Nat := v.set i n
@[export coll_truncate] def firstOf (v : Vec Nat) (n : Nat) : Vec Nat := v.truncate n
@[export coll_deque_get] def dequeGet (d : VecDeque Int) (i : Nat) : Option Int := d.get? i
@[export coll_deque_get_d] def dequeGetD (d : VecDeque Nat) (i fallback : Nat) : Nat := d.getD i fallback
@[export coll_above] def aboveOf (v : Vec Nat) (n : Nat) : Vec Nat × Option Nat × Bool × Bool :=
  (v.filter (· > n), v.find? (· > n), v.any (· > n), v.all (· > n))

theorem readAt_writeAt (v : Vec Nat) (i n : Nat) (h : i < v.size) : readAt (writeAt v i n) i = some n := by
  simp at h
  simp [readAt, writeAt, h]
theorem readAt_past (v : Vec Nat) (i : Nat) (h : v.size ≤ i) : readAt v i = none := by
  simp at h
  simp [readAt, h]
theorem writeAt_past (v : Vec Nat) (i n : Nat) (h : v.size ≤ i) : writeAt v i n = v := by
  simp at h
  apply Vec.ext
  simp [writeAt, Array.setIfInBounds_eq_of_size_le h]
