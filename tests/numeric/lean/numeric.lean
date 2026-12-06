/-
Functions over `Nat`, `Int` and `BitVec` of 64, 128, 256 and 512 bits, which this crate's
`Cargo.toml` maps to the types of `num-bigint` and `ruint`, checked by `tests/`.
-/

/-- `Nat` arithmetic. -/
@[export num_nat_add] def natAdd (a b : Nat) : Nat := a + b
@[export num_nat_sub] def natSub (a b : Nat) : Nat := a - b
@[export num_nat_mul] def natMul (a b : Nat) : Nat := a * b
@[export num_nat_pow] def natPow (b e : Nat) : Nat := b ^ e
@[export num_nat_div] def natDiv (a b : Nat) : Nat := a / b
@[export num_nat_mod] def natMod (a b : Nat) : Nat := a % b
@[export num_nat_gcd] def natGcd (a b : Nat) : Nat := Nat.gcd a b
@[export num_nat_digits] def natDigits (n : Nat) : String := toString n
@[export num_nat_of_digits] def natOfDigits (s : String) : Nat := s.toNat!
@[export num_nat_of_u64] def natOfU64 (n : UInt64) : Nat := n.toNat

/-- `Int` arithmetic, with each of Lean's ways of dividing. -/
@[export num_int_add] def intAdd (a b : Int) : Int := a + b
@[export num_int_sub] def intSub (a b : Int) : Int := a - b
@[export num_int_mul] def intMul (a b : Int) : Int := a * b
@[export num_int_neg] def intNeg (a : Int) : Int := -a
@[export num_int_pow] def intPow (a : Int) (e : Nat) : Int := a ^ e
@[export num_int_tdiv] def intTDiv (a b : Int) : Int × Int := (a.tdiv b, a.tmod b)
@[export num_int_fdiv] def intFDiv (a b : Int) : Int × Int := (a.fdiv b, a.fmod b)
@[export num_int_ediv] def intEDiv (a b : Int) : Int × Int := (a / b, a % b)
@[export num_int_bdiv] def intBDiv (a : Int) (m : Nat) : Int × Int := (a.bdiv m, a.bmod m)
@[export num_int_digits] def intDigits (n : Int) : String := toString n
@[export num_int_of_digits] def intOfDigits (s : String) : Int := s.toInt!
@[export num_int_nat_abs] def intNatAbs (n : Int) : Nat := n.natAbs
@[export num_int_to_nat] def intToNat (n : Int) : Nat := n.toNat
@[export num_nat_diff] def natDiff (a b : Nat) : Int := (a : Int) - (b : Int)

/-- `BitVec` arithmetic, which wraps around. -/
@[export num_bv256_add] def bv256Add (a b : BitVec 256) : BitVec 256 := a + b
@[export num_bv256_mul] def bv256Mul (a b : BitVec 256) : BitVec 256 := a * b
@[export num_bv256_neg] def bv256Neg (a : BitVec 256) : BitVec 256 := -a
@[export num_bv256_to_nat] def bv256ToNat (a : BitVec 256) : Nat := a.toNat
@[export num_bv256_of_nat] def bv256OfNat (n : Nat) : BitVec 256 := BitVec.ofNat 256 n
@[export num_bv256_of_int] def bv256OfInt (i : Int) : BitVec 256 := BitVec.ofInt 256 i
@[export num_bv256_to_int] def bv256ToInt (a : BitVec 256) : Int := a.toInt
@[export num_bv64_add] def bv64Add (a b : BitVec 64) : BitVec 64 := a + b
@[export num_bv64_mul] def bv64Mul (a b : BitVec 64) : BitVec 64 := a * b
@[export num_bv64_to_nat] def bv64ToNat (a : BitVec 64) : Nat := a.toNat
@[export num_bv128_add] def bv128Add (a b : BitVec 128) : BitVec 128 := a + b
@[export num_bv128_mul] def bv128Mul (a b : BitVec 128) : BitVec 128 := a * b
@[export num_bv128_to_nat] def bv128ToNat (a : BitVec 128) : Nat := a.toNat
@[export num_bv512_add] def bv512Add (a b : BitVec 512) : BitVec 512 := a + b
@[export num_bv512_mul] def bv512Mul (a b : BitVec 512) : BitVec 512 := a * b
/-- Widths that meet: `hi ++ lo`, and the full product of two 256-bit values. -/
@[export num_bv512_append] def bv512Append (hi lo : BitVec 256) : BitVec 512 := hi ++ lo
@[export num_bv512_wide_mul] def bv512WideMul (a b : BitVec 256) : BitVec 512 :=
  a.zeroExtend 512 * b.zeroExtend 512
@[export num_bv512_halves] def bv512Halves (a : BitVec 512) : BitVec 256 × BitVec 256 :=
  (a.extractLsb' 256 256, a.extractLsb' 0 256)
@[export num_bv_widths] def bvWidths (a : BitVec 64) (b : BitVec 128) (c : BitVec 256) : BitVec 512 :=
  a.zeroExtend 512 + b.zeroExtend 512 + c.zeroExtend 512

/-- Nested in options, arrays, lists, pairs and `Except`. -/
@[export num_nat_pred] def natPred (n : Nat) : Option Nat := if n == 0 then none else some (n - 1)
@[export num_nat_or_zero] def natOrZero (o : Option Nat) : Nat := o.getD 0
@[export num_nat_sum] def natSum (xs : Array Nat) : Nat := xs.foldl (· + ·) 0
@[export num_nat_powers] def natPowers (b n : Nat) : Array Nat := (List.range n).toArray.map (b ^ ·)
@[export num_int_sum_list] def intSumList (xs : List Int) : Int := xs.foldl (· + ·) 0
@[export num_int_negs] def intNegs (xs : List Int) : List Int := xs.map (- ·)
@[export num_int_nonneg] def intNonneg (xs : Array Int) : Option (Array Nat) :=
  if xs.all (· ≥ 0) then some (xs.map Int.toNat) else none
@[export num_nat_div_mod] def natDivMod (a b : Nat) : Nat × Nat := (a / b, a % b)
@[export num_int_checked_div] def intCheckedDiv (a b : Int) : Except String Int :=
  if b == 0 then .error "division by zero" else .ok (a / b)
@[export num_nat_checked_sub] def natCheckedSub (a b : Nat) : Except Nat Nat :=
  if b ≤ a then .ok (a - b) else .error (b - a)
@[export num_bv256_sum] def bv256Sum (xs : Array (BitVec 256)) : BitVec 256 × Nat :=
  (xs.foldl (· + ·) 0, xs.size)
@[export num_bv256_checked] def bv256Checked (a b : BitVec 256) : Option (BitVec 256) :=
  if a.toNat + b.toNat < 2 ^ 256 then some (a + b) else none

/-- A structure with fields of every mapped type next to plain ones. -/
structure Ledger where
  owner : String
  total : Nat
  balance : Int
  entries : Array Int
  cap : Option Nat
  hash : BitVec 256
  wide : BitVec 512
  small : BitVec 64
  mid : BitVec 128

@[export num_ledger_open] def ledgerOpen (owner : String) (seed : Nat) : Ledger :=
  { owner, total := seed, balance := -(seed : Int), entries := #[], cap := if seed == 0 then none else some (seed * seed),
    hash := BitVec.ofNat 256 seed, wide := BitVec.ofNat 512 (seed * 2 ^ 300), small := BitVec.ofNat 64 seed,
    mid := BitVec.ofNat 128 (seed * 2 ^ 64) }
@[export num_ledger_post] def ledgerPost (l : Ledger) (amount : Int) : Ledger :=
  { l with total := l.total + amount.natAbs, balance := l.balance + amount, entries := l.entries.push amount,
           hash := l.hash * 31 + BitVec.ofInt 256 amount, wide := l.wide + BitVec.ofInt 512 amount,
           small := l.small + BitVec.ofInt 64 amount, mid := l.mid - BitVec.ofInt 128 amount }
