import Std.Data.HashMap

/-
`BitVec` of the widths that cross into Rust, checked against Lean by `tests/bitvec.rs`.
-/

open Std

/-- Every operation of interest on two bit vectors, in one array. -/
def ops {w : Nat} (a b : BitVec w) (k : Nat) : Array (BitVec w) :=
  #[a + b, a - b, a * b, a <<< k, a >>> k, a / b, a % b, -a, ~~~a, a &&& b, a ||| b, a ^^^ b,
    BitVec.ofNat w (a.toNat * 3 + b.toNat), a.rotateLeft k, BitVec.ofNat w (a.toNat ^ 3)]

/-- Comparisons and conversions to `Nat`. -/
def cmp {w : Nat} (a b : BitVec w) : Bool × Bool × Bool × Nat × Nat :=
  (a < b, a == b, a ≤ b, a.toNat, (a.toNat + b.toNat) % 2 ^ w)

/-- Adds unless the sum wraps. -/
def checkedAdd {w : Nat} (a b : BitVec w) : Option (BitVec w) :=
  if a.toNat + b.toNat < 2 ^ w then some (a + b) else none

@[export bv_ops_8] def ops8 (a b : BitVec 8) (k : Nat) : Array (BitVec 8) := ops a b k
@[export bv_cmp_8] def cmp8 (a b : BitVec 8) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_8] def ofNat8 (n : Nat) : BitVec 8 := BitVec.ofNat 8 n
@[export bv_id_8] def id8 (a : BitVec 8) : BitVec 8 := a
@[export bv_checked_add_8] def checkedAdd8 (a b : BitVec 8) : Option (BitVec 8) := checkedAdd a b
@[export bv_ops_16] def ops16 (a b : BitVec 16) (k : Nat) : Array (BitVec 16) := ops a b k
@[export bv_cmp_16] def cmp16 (a b : BitVec 16) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_16] def ofNat16 (n : Nat) : BitVec 16 := BitVec.ofNat 16 n
@[export bv_id_16] def id16 (a : BitVec 16) : BitVec 16 := a
@[export bv_checked_add_16] def checkedAdd16 (a b : BitVec 16) : Option (BitVec 16) := checkedAdd a b
@[export bv_ops_32] def ops32 (a b : BitVec 32) (k : Nat) : Array (BitVec 32) := ops a b k
@[export bv_cmp_32] def cmp32 (a b : BitVec 32) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_32] def ofNat32 (n : Nat) : BitVec 32 := BitVec.ofNat 32 n
@[export bv_id_32] def id32 (a : BitVec 32) : BitVec 32 := a
@[export bv_checked_add_32] def checkedAdd32 (a b : BitVec 32) : Option (BitVec 32) := checkedAdd a b
@[export bv_ops_64] def ops64 (a b : BitVec 64) (k : Nat) : Array (BitVec 64) := ops a b k
@[export bv_cmp_64] def cmp64 (a b : BitVec 64) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_64] def ofNat64 (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
@[export bv_id_64] def id64 (a : BitVec 64) : BitVec 64 := a
@[export bv_checked_add_64] def checkedAdd64 (a b : BitVec 64) : Option (BitVec 64) := checkedAdd a b
@[export bv_ops_128] def ops128 (a b : BitVec 128) (k : Nat) : Array (BitVec 128) := ops a b k
@[export bv_cmp_128] def cmp128 (a b : BitVec 128) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_128] def ofNat128 (n : Nat) : BitVec 128 := BitVec.ofNat 128 n
@[export bv_id_128] def id128 (a : BitVec 128) : BitVec 128 := a
@[export bv_checked_add_128] def checkedAdd128 (a b : BitVec 128) : Option (BitVec 128) := checkedAdd a b
@[export bv_ops_256] def ops256 (a b : BitVec 256) (k : Nat) : Array (BitVec 256) := ops a b k
@[export bv_cmp_256] def cmp256 (a b : BitVec 256) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_256] def ofNat256 (n : Nat) : BitVec 256 := BitVec.ofNat 256 n
@[export bv_id_256] def id256 (a : BitVec 256) : BitVec 256 := a
@[export bv_checked_add_256] def checkedAdd256 (a b : BitVec 256) : Option (BitVec 256) := checkedAdd a b
@[export bv_ops_512] def ops512 (a b : BitVec 512) (k : Nat) : Array (BitVec 512) := ops a b k
@[export bv_cmp_512] def cmp512 (a b : BitVec 512) : Bool × Bool × Bool × Nat × Nat := cmp a b
@[export bv_of_nat_512] def ofNat512 (n : Nat) : BitVec 512 := BitVec.ofNat 512 n
@[export bv_id_512] def id512 (a : BitVec 512) : BitVec 512 := a
@[export bv_checked_add_512] def checkedAdd512 (a b : BitVec 512) : Option (BitVec 512) := checkedAdd a b

/-- A structure with bit vectors of several widths, and scalars next to them. -/
structure Reg where
  flags : BitVec 8
  pc : BitVec 64
  acc : BitVec 256
  tag : UInt8
  wide : BitVec 128
  big : BitVec 512
  deriving BEq, Hashable, Repr

def Reg.show (r : Reg) : String :=
  s!"{r.flags.toNat}/{r.pc.toNat}/{r.acc.toNat}/{r.tag}/{r.wide.toNat}/{r.big.toNat}"

/-- One step of a made-up machine: every field changes, with wrap-around. -/
@[export bv_reg_step]
def regStep (r : Reg) : Reg :=
  { flags := r.flags ^^^ 0x81, pc := r.pc + 8, acc := r.acc * r.acc + r.wide.zeroExtend 256,
    tag := r.tag + 1, wide := r.wide - 1, big := r.big <<< 3 ||| r.acc.zeroExtend 512 }

@[export bv_reg_show]
def regShow (r : Reg) : String := r.show

@[export bv_reg_of]
def regOf (n : Nat) : Reg :=
  { flags := BitVec.ofNat 8 n, pc := BitVec.ofNat 64 (n * 3), acc := BitVec.ofNat 256 (n ^ 5),
    tag := n.toUInt8, wide := BitVec.ofNat 128 (n ^ 3), big := BitVec.ofNat 512 (n ^ 9) }

/-- A pair, swapped and changed. -/
@[export bv_swap]
def swap (p : BitVec 32 × BitVec 512) : BitVec 512 × BitVec 32 :=
  (p.2 + p.1.zeroExtend 512, p.1 * 3)

/-- Arrays of bit vectors in and out. -/
@[export bv_sum_256]
def sum256 (xs : Array (BitVec 256)) : BitVec 256 × Array (BitVec 256) :=
  (xs.foldl (· + ·) 0, xs.map (· * 2) |>.reverse)

@[export bv_options_128]
def options128 (xs : Array (Option (BitVec 128))) : Array (BitVec 128) :=
  xs.filterMap id

/-- Maps keyed by bit vectors. -/
@[export bv_map_256]
def map256 (m : HashMap (BitVec 256) (BitVec 64)) (k : BitVec 256) (v : BitVec 64) : HashMap (BitVec 256) (BitVec 64) × Option (BitVec 64) × Nat :=
  (m.insert k v, m.get? k, m.fold (fun acc k v => acc + k.toNat + v.toNat) 0)

@[export bv_map_8]
def map8 (n : Nat) : HashMap (BitVec 8) (BitVec 512) :=
  (List.range n).foldl (fun m i => m.insert (BitVec.ofNat 8 (i * 7)) (BitVec.ofNat 512 (2 ^ (i % 512) + i))) {}

@[export bv_reg_set]
def regSet (m : HashMap Reg Nat) (r : Reg) : HashMap Reg Nat × Nat :=
  (m.insert r (m.size + 1), m.getD r 0)
