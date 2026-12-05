import Std.Data.HashMap

/-
Identity functions, one per type, so that a call measures a value crossing into Lean and back
out. Used by `src/main.rs`.
-/

structure UserId where
  raw : UInt64

structure Record where
  first : String
  second : String
  count : UInt32

structure Amount where
  bits : BitVec 256

structure Name where
  text : String

opaque Label : Type
opaque Node : Type
opaque Blob : Type

@[export same_u64] def sameU64 (x : UInt64) : UInt64 := x
@[export same_user_id] def sameUserId (x : UserId) : UserId := x
@[export same_string] def sameString (s : String) : String := s
@[export same_strings] def sameStrings (xs : Array String) : Array String := xs
@[export same_record] def sameRecord (r : Record) : Record := r
@[export same_option] def sameOption (o : Option String) : Option String := o
@[export same_bytes] def sameBytes (b : ByteArray) : ByteArray := b
@[export same_bitvec] def sameBitVec (x : BitVec 256) : BitVec 256 := x
@[export same_amount] def sameAmount (x : Amount) : Amount := x
@[export same_name] def sameName (x : Name) : Name := x
@[export same_nat] def sameNat (n : Nat) : Nat := n
@[export same_list] def sameList (xs : List Nat) : List Nat := xs
@[export same_map] def sameMap (m : Std.HashMap String Nat) : Std.HashMap String Nat := m
@[export same_label] def sameLabel (x : Label) : Label := x
@[export same_node] def sameNode (x : Node) : Node := x
@[export same_blob] def sameBlob (x : Blob) : Blob := x

/-
The foreign level. Each `loop*` export runs a loop of `n` iterations inside one call, so that
`src/main.rs` reports the cost of one iteration: a call from Lean into a trusted Rust function,
against the same loop over a Lean definition that Lean compiles.
-/

-- The loop alone, for reference: `Nat.fold` counts down a `Nat`.
@[export loop_alone] def loopAlone (n : Nat) (x : UInt64) : UInt64 :=
  n.fold (fun _ _ acc => acc + 1) x

-- A step of a 64-bit mixer, in Rust and in Lean.
@[extern "mix"] def mix (x : UInt64) : UInt64 := (x ^^^ (x >>> 29)) * 0xbf58476d1ce4e5b9
def mixModel (x : UInt64) : UInt64 := (x ^^^ (x >>> 29)) * 0xbf58476d1ce4e5b9

@[export loop_mix_rust] def loopMixRust (n : Nat) (x : UInt64) : UInt64 :=
  n.fold (fun _ _ acc => mix acc) x
@[export loop_mix_lean] def loopMixLean (n : Nat) (x : UInt64) : UInt64 :=
  n.fold (fun _ _ acc => mixModel acc) x

-- `a * b / c` when it fits 64 bits: in Rust over `u128`, in Lean over `Nat`.
@[extern "mul_div"] def mulDiv (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))
def mulDivModel (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))

-- The rest of the step alone, for reference: a `BitVec 64` is a `Nat` to Lean.
@[export loop_bitvec_alone] def loopBitVecAlone (n : Nat) (x : BitVec 64) : BitVec 64 :=
  n.fold (fun _ _ acc => acc + 0x9e3779b97f4a7c15#64) x
@[export loop_mul_div_rust] def loopMulDivRust (n : Nat) (x : BitVec 64) : BitVec 64 :=
  n.fold (fun _ _ acc =>
    (mulDiv acc 0xf000000000000000#64 0xffffffffffffffc5#64).getD 0 + 0x9e3779b97f4a7c15#64) x
@[export loop_mul_div_lean] def loopMulDivLean (n : Nat) (x : BitVec 64) : BitVec 64 :=
  n.fold (fun _ _ acc =>
    (mulDivModel acc 0xf000000000000000#64 0xffffffffffffffc5#64).getD 0 + 0x9e3779b97f4a7c15#64) x

-- The length of a string in bytes, lent and given up.
@[extern "str_size_lent"] def strSizeLent (s : @& String) : UInt64 := s.utf8ByteSize.toUInt64
@[extern "str_size_owned"] def strSizeOwned (s : String) : UInt64 := s.utf8ByteSize.toUInt64

@[export loop_str_lent] def loopStrLent (n : Nat) (s : String) : UInt64 :=
  n.fold (fun _ _ acc => acc + strSizeLent s) 0
@[export loop_str_owned] def loopStrOwned (n : Nat) (s : String) : UInt64 :=
  n.fold (fun _ _ acc => acc + strSizeOwned s) 0
@[export loop_str_lean] def loopStrLean (n : Nat) (s : String) : UInt64 :=
  n.fold (fun _ _ acc => acc + s.utf8ByteSize.toUInt64) 0

-- The low 64 bits of a `Nat`, lent and given up.
@[extern "nat_low_lent"] def natLowLent (k : @& Nat) : UInt64 := k.toUInt64
@[extern "nat_low_owned"] def natLowOwned (k : Nat) : UInt64 := k.toUInt64

@[export loop_nat_lent] def loopNatLent (n : Nat) (k : Nat) : UInt64 :=
  n.fold (fun _ _ acc => acc + natLowLent k) 0
@[export loop_nat_owned] def loopNatOwned (n : Nat) (k : Nat) : UInt64 :=
  n.fold (fun _ _ acc => acc + natLowOwned k) 0
@[export loop_nat_lean] def loopNatLean (n : Nat) (k : Nat) : UInt64 :=
  n.fold (fun _ _ acc => acc + k.toUInt64) 0

-- A counter held as a Rust value (a foreign type), and the same structure compiled by Lean.
structure Counter where
  n : Nat

@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n

structure LeanCounter where
  n : Nat

def LeanCounter.incr (c : LeanCounter) : LeanCounter := ⟨c.n + 1⟩
def LeanCounter.value (c : LeanCounter) : Nat := c.n

@[export same_counter] def sameCounter (c : Counter) : Counter := c
@[export loop_counter_foreign] def loopCounterForeign (n : Nat) (c : Counter) : Nat :=
  (n.fold (fun _ _ acc => acc.incr) c).value
@[export loop_counter_lean] def loopCounterLean (n : Nat) (start : Nat) : Nat :=
  (n.fold (fun _ _ acc => acc.incr) (LeanCounter.mk start)).value

-- A vector of numbers held as a Rust value, updated by a trusted function that takes it by
-- value; and the same updates on a Lean array.
structure Bag where
  xs : Array UInt64

@[extern "bag_bump"] def Bag.bump (b : Bag) (i : UInt64) : Bag :=
  if b.xs.size = 0 then b else ⟨b.xs.modify (i.toNat % b.xs.size) (· + 1)⟩

@[export loop_bag] def loopBag (n : Nat) (b : Bag) : Bag :=
  n.fold (fun i _ acc => acc.bump i.toUInt64) b
@[export loop_array] def loopArray (n : Nat) (xs : Array UInt64) : Array UInt64 :=
  n.fold (fun i _ acc => acc.modify (i % acc.size) (· + 1)) xs
