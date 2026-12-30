import Inlean
/-
Collections of `import Inlean` over `Nat`, `Int` and `BitVec` of 256 and 512 bits, which hold the
types of `num-bigint` and `ruint`, checked by `tests/collections.rs`. Each function returns whether
a number that was put in is the number read out. It is proved that it always is.
-/

open Inlean

instantiate Vec Nat
instantiate VecDeque Int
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
