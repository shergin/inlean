import Inlean
import Std.Data.HashMap

/-
`Inlean.UInt` against `BitVec`, run by `tests/uint.rs`. Every `Inlean.UInt` operation is
defined by a `BitVec` one and implemented by native code in the runtime; for each operation
this block exports both the `Inlean.UInt` computation (`u…`) and the same computation on plain
`BitVec` (`b…`), written out from the definitions in `Inlean.lean`. The Rust side compares
the two on many inputs. The same file, with the library's `@[extern]` attributes removed, is
evaluated by Lean itself for a smaller set of inputs.
-/

open Inlean
open Std

/-- The wrapping, bitwise and shift operations. -/
def uops {w : Nat} (a b : UInt w) (k : Nat) : Array (UInt w) :=
  #[a + b, a - b, a * b, a / b, a % b, a &&& b, a ||| b, a ^^^ b, ~~~a, -a, a <<< k, a >>> k,
    UInt.ofNat w (a.toNat * 3 + b.toNat), (a * a + b) * (b - a) ^^^ (a <<< (k % 7))]

def bops {w : Nat} (a b : BitVec w) (k : Nat) : Array (BitVec w) :=
  #[a + b, a - b, a * b, a / b, a % b, a &&& b, a ||| b, a ^^^ b, ~~~a, -a, a <<< k, a >>> k,
    BitVec.ofNat w (a.toNat * 3 + b.toNat), (a * a + b) * (b - a) ^^^ (a <<< (k % 7))]

/-- Overflow tests, comparisons and equality. -/
def upreds {w : Nat} (a b : UInt w) : Array Bool :=
  #[a.addOverflow b, a.mulOverflow b, a < b, a ≤ b, a = b, decide (b < a), compare a b == .lt,
    compare a b == .eq, a == b, a != b]

def bpreds {w : Nat} (a b : BitVec w) : Array Bool :=
  #[decide (2 ^ w ≤ a.toNat + b.toNat), decide (2 ^ w ≤ a.toNat * b.toNat), decide (a.toNat < b.toNat),
    decide (a.toNat ≤ b.toNat), a = b, decide (b.toNat < a.toNat), compare a.toNat b.toNat == .lt,
    compare a.toNat b.toNat == .eq, a == b, a != b]

/-- Conversions to `Nat`, `max`, `min` and the hash. -/
def unats {w : Nat} (a b : UInt w) : Array Nat :=
  #[a.toNat, (max a b).toNat, (min a b).toNat, (hash a).toNat, (a + b).toNat]

def bnats {w : Nat} (a b : BitVec w) : Array Nat :=
  #[a.toNat, Nat.max a.toNat b.toNat, Nat.min a.toNat b.toNat, (hash a.toNat).toNat, (a.toNat + b.toNat) % 2 ^ w]

/-- The checked operations. -/
def uchecked {w : Nat} (a b : UInt w) : Array (Option (UInt w)) :=
  #[a.checkedAdd b, a.checkedSub b, a.checkedMul b, a.checkedDiv b]

def bchecked {w : Nat} (a b : BitVec w) : Array (Option (BitVec w)) :=
  #[if 2 ^ w ≤ a.toNat + b.toNat then none else some (a + b),
    if a.toNat < b.toNat then none else some (a - b),
    if 2 ^ w ≤ a.toNat * b.toNat then none else some (a * b),
    if b.toNat = 0 then none else some (a / b)]

def umulDiv {w : Nat} (a b c : UInt w) : Option (UInt w) := a.mulDiv b c

def bmulDiv {w : Nat} (a b c : BitVec w) : Option (BitVec w) :=
  if c.toNat = 0 ∨ 2 ^ w ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat w (a.toNat * b.toNat / c.toNat))

/-- The value at every width that crosses the boundary, and at 100 bits and back. -/
def uresize {w : Nat} (a : UInt w) : UInt 8 × UInt 32 × UInt 64 × UInt 128 × UInt 256 × UInt 512 × UInt w :=
  (a.resize 8, a.resize 32, a.resize 64, a.resize 128, a.resize 256, a.resize 512, (a.resize 100).resize w)

def bresize {w : Nat} (a : BitVec w) : BitVec 8 × BitVec 32 × BitVec 64 × BitVec 128 × BitVec 256 × BitVec 512 × BitVec w :=
  (a.setWidth 8, a.setWidth 32, a.setWidth 64, a.setWidth 128, a.setWidth 256, a.setWidth 512, (a.setWidth 100).setWidth w)

/-- A loop whose values pass from one operation to the next without crossing the boundary. -/
def uchain {w : Nat} (xs : Array (UInt w)) : UInt w × Option (UInt w) :=
  let r := xs.foldl (fun (acc x : UInt w) => (acc * x + (x >>> 3)) ^^^ (acc <<< 5) - ~~~x) (UInt.ofNat w 7)
  let c := xs.foldlM (fun (acc x : UInt w) => do
    let p ← (acc.checkedAdd x)
    (p.checkedMul 3).bind (fun q => q.mulDiv q (x ||| 1))) (UInt.ofNat w 1)
  (r, c)

def bchain {w : Nat} (xs : Array (BitVec w)) : BitVec w × Option (BitVec w) :=
  let r := xs.foldl (fun (acc x : BitVec w) => (acc * x + (x >>> 3)) ^^^ (acc <<< 5) - ~~~x) (BitVec.ofNat w 7)
  let c := xs.foldlM (fun (acc x : BitVec w) => do
    let p ← (bchecked acc x)[0]!
    (bchecked p (BitVec.ofNat w 3))[2]!.bind (fun q => bmulDiv q q (x ||| 1))) (BitVec.ofNat w 1)
  (r, c)

@[export ui_ops_8] def uops8 (a b : UInt 8) (k : Nat) : Array (UInt 8) := uops a b k
@[export ui_bops_8] def bops8 (a b : BitVec 8) (k : Nat) : Array (BitVec 8) := bops a b k
@[export ui_preds_8] def upreds8 (a b : UInt 8) : Array Bool := upreds a b
@[export ui_bpreds_8] def bpreds8 (a b : BitVec 8) : Array Bool := bpreds a b
@[export ui_nats_8] def unats8 (a b : UInt 8) : Array Nat := unats a b
@[export ui_bnats_8] def bnats8 (a b : BitVec 8) : Array Nat := bnats a b
@[export ui_checked_8] def uchecked8 (a b : UInt 8) : Array (Option (UInt 8)) := uchecked a b
@[export ui_bchecked_8] def bchecked8 (a b : BitVec 8) : Array (Option (BitVec 8)) := bchecked a b
@[export ui_mul_div_8] def umulDiv8 (a b c : UInt 8) : Option (UInt 8) := umulDiv a b c
@[export ui_bmul_div_8] def bmulDiv8 (a b c : BitVec 8) : Option (BitVec 8) := bmulDiv a b c
@[export ui_of_nat_8] def uofNat8 (n : Nat) : UInt 8 := UInt.ofNat 8 n
@[export ui_bof_nat_8] def bofNat8 (n : Nat) : BitVec 8 := BitVec.ofNat 8 n
@[export ui_resize_8] def uresize8 (a : UInt 8) := uresize a
@[export ui_bresize_8] def bresize8 (a : BitVec 8) := bresize a
@[export ui_chain_8] def uchain8 (xs : Array (UInt 8)) : UInt 8 × Option (UInt 8) := uchain xs
@[export ui_bchain_8] def bchain8 (xs : Array (BitVec 8)) : BitVec 8 × Option (BitVec 8) := bchain xs

@[export ui_ops_32] def uops32 (a b : UInt 32) (k : Nat) : Array (UInt 32) := uops a b k
@[export ui_bops_32] def bops32 (a b : BitVec 32) (k : Nat) : Array (BitVec 32) := bops a b k
@[export ui_preds_32] def upreds32 (a b : UInt 32) : Array Bool := upreds a b
@[export ui_bpreds_32] def bpreds32 (a b : BitVec 32) : Array Bool := bpreds a b
@[export ui_nats_32] def unats32 (a b : UInt 32) : Array Nat := unats a b
@[export ui_bnats_32] def bnats32 (a b : BitVec 32) : Array Nat := bnats a b
@[export ui_checked_32] def uchecked32 (a b : UInt 32) : Array (Option (UInt 32)) := uchecked a b
@[export ui_bchecked_32] def bchecked32 (a b : BitVec 32) : Array (Option (BitVec 32)) := bchecked a b
@[export ui_mul_div_32] def umulDiv32 (a b c : UInt 32) : Option (UInt 32) := umulDiv a b c
@[export ui_bmul_div_32] def bmulDiv32 (a b c : BitVec 32) : Option (BitVec 32) := bmulDiv a b c
@[export ui_of_nat_32] def uofNat32 (n : Nat) : UInt 32 := UInt.ofNat 32 n
@[export ui_bof_nat_32] def bofNat32 (n : Nat) : BitVec 32 := BitVec.ofNat 32 n
@[export ui_resize_32] def uresize32 (a : UInt 32) := uresize a
@[export ui_bresize_32] def bresize32 (a : BitVec 32) := bresize a
@[export ui_chain_32] def uchain32 (xs : Array (UInt 32)) : UInt 32 × Option (UInt 32) := uchain xs
@[export ui_bchain_32] def bchain32 (xs : Array (BitVec 32)) : BitVec 32 × Option (BitVec 32) := bchain xs

@[export ui_ops_64] def uops64 (a b : UInt 64) (k : Nat) : Array (UInt 64) := uops a b k
@[export ui_bops_64] def bops64 (a b : BitVec 64) (k : Nat) : Array (BitVec 64) := bops a b k
@[export ui_preds_64] def upreds64 (a b : UInt 64) : Array Bool := upreds a b
@[export ui_bpreds_64] def bpreds64 (a b : BitVec 64) : Array Bool := bpreds a b
@[export ui_nats_64] def unats64 (a b : UInt 64) : Array Nat := unats a b
@[export ui_bnats_64] def bnats64 (a b : BitVec 64) : Array Nat := bnats a b
@[export ui_checked_64] def uchecked64 (a b : UInt 64) : Array (Option (UInt 64)) := uchecked a b
@[export ui_bchecked_64] def bchecked64 (a b : BitVec 64) : Array (Option (BitVec 64)) := bchecked a b
@[export ui_mul_div_64] def umulDiv64 (a b c : UInt 64) : Option (UInt 64) := umulDiv a b c
@[export ui_bmul_div_64] def bmulDiv64 (a b c : BitVec 64) : Option (BitVec 64) := bmulDiv a b c
@[export ui_of_nat_64] def uofNat64 (n : Nat) : UInt 64 := UInt.ofNat 64 n
@[export ui_bof_nat_64] def bofNat64 (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
@[export ui_resize_64] def uresize64 (a : UInt 64) := uresize a
@[export ui_bresize_64] def bresize64 (a : BitVec 64) := bresize a
@[export ui_chain_64] def uchain64 (xs : Array (UInt 64)) : UInt 64 × Option (UInt 64) := uchain xs
@[export ui_bchain_64] def bchain64 (xs : Array (BitVec 64)) : BitVec 64 × Option (BitVec 64) := bchain xs

@[export ui_ops_128] def uops128 (a b : UInt 128) (k : Nat) : Array (UInt 128) := uops a b k
@[export ui_bops_128] def bops128 (a b : BitVec 128) (k : Nat) : Array (BitVec 128) := bops a b k
@[export ui_preds_128] def upreds128 (a b : UInt 128) : Array Bool := upreds a b
@[export ui_bpreds_128] def bpreds128 (a b : BitVec 128) : Array Bool := bpreds a b
@[export ui_nats_128] def unats128 (a b : UInt 128) : Array Nat := unats a b
@[export ui_bnats_128] def bnats128 (a b : BitVec 128) : Array Nat := bnats a b
@[export ui_checked_128] def uchecked128 (a b : UInt 128) : Array (Option (UInt 128)) := uchecked a b
@[export ui_bchecked_128] def bchecked128 (a b : BitVec 128) : Array (Option (BitVec 128)) := bchecked a b
@[export ui_mul_div_128] def umulDiv128 (a b c : UInt 128) : Option (UInt 128) := umulDiv a b c
@[export ui_bmul_div_128] def bmulDiv128 (a b c : BitVec 128) : Option (BitVec 128) := bmulDiv a b c
@[export ui_of_nat_128] def uofNat128 (n : Nat) : UInt 128 := UInt.ofNat 128 n
@[export ui_bof_nat_128] def bofNat128 (n : Nat) : BitVec 128 := BitVec.ofNat 128 n
@[export ui_resize_128] def uresize128 (a : UInt 128) := uresize a
@[export ui_bresize_128] def bresize128 (a : BitVec 128) := bresize a
@[export ui_chain_128] def uchain128 (xs : Array (UInt 128)) : UInt 128 × Option (UInt 128) := uchain xs
@[export ui_bchain_128] def bchain128 (xs : Array (BitVec 128)) : BitVec 128 × Option (BitVec 128) := bchain xs

@[export ui_ops_256] def uops256 (a b : UInt 256) (k : Nat) : Array (UInt 256) := uops a b k
@[export ui_bops_256] def bops256 (a b : BitVec 256) (k : Nat) : Array (BitVec 256) := bops a b k
@[export ui_preds_256] def upreds256 (a b : UInt 256) : Array Bool := upreds a b
@[export ui_bpreds_256] def bpreds256 (a b : BitVec 256) : Array Bool := bpreds a b
@[export ui_nats_256] def unats256 (a b : UInt 256) : Array Nat := unats a b
@[export ui_bnats_256] def bnats256 (a b : BitVec 256) : Array Nat := bnats a b
@[export ui_checked_256] def uchecked256 (a b : UInt 256) : Array (Option (UInt 256)) := uchecked a b
@[export ui_bchecked_256] def bchecked256 (a b : BitVec 256) : Array (Option (BitVec 256)) := bchecked a b
@[export ui_mul_div_256] def umulDiv256 (a b c : UInt 256) : Option (UInt 256) := umulDiv a b c
@[export ui_bmul_div_256] def bmulDiv256 (a b c : BitVec 256) : Option (BitVec 256) := bmulDiv a b c
@[export ui_of_nat_256] def uofNat256 (n : Nat) : UInt 256 := UInt.ofNat 256 n
@[export ui_bof_nat_256] def bofNat256 (n : Nat) : BitVec 256 := BitVec.ofNat 256 n
@[export ui_resize_256] def uresize256 (a : UInt 256) := uresize a
@[export ui_bresize_256] def bresize256 (a : BitVec 256) := bresize a
@[export ui_chain_256] def uchain256 (xs : Array (UInt 256)) : UInt 256 × Option (UInt 256) := uchain xs
@[export ui_bchain_256] def bchain256 (xs : Array (BitVec 256)) : BitVec 256 × Option (BitVec 256) := bchain xs

@[export ui_ops_512] def uops512 (a b : UInt 512) (k : Nat) : Array (UInt 512) := uops a b k
@[export ui_bops_512] def bops512 (a b : BitVec 512) (k : Nat) : Array (BitVec 512) := bops a b k
@[export ui_preds_512] def upreds512 (a b : UInt 512) : Array Bool := upreds a b
@[export ui_bpreds_512] def bpreds512 (a b : BitVec 512) : Array Bool := bpreds a b
@[export ui_nats_512] def unats512 (a b : UInt 512) : Array Nat := unats a b
@[export ui_bnats_512] def bnats512 (a b : BitVec 512) : Array Nat := bnats a b
@[export ui_checked_512] def uchecked512 (a b : UInt 512) : Array (Option (UInt 512)) := uchecked a b
@[export ui_bchecked_512] def bchecked512 (a b : BitVec 512) : Array (Option (BitVec 512)) := bchecked a b
@[export ui_mul_div_512] def umulDiv512 (a b c : UInt 512) : Option (UInt 512) := umulDiv a b c
@[export ui_bmul_div_512] def bmulDiv512 (a b c : BitVec 512) : Option (BitVec 512) := bmulDiv a b c
@[export ui_of_nat_512] def uofNat512 (n : Nat) : UInt 512 := UInt.ofNat 512 n
@[export ui_bof_nat_512] def bofNat512 (n : Nat) : BitVec 512 := BitVec.ofNat 512 n
@[export ui_resize_512] def uresize512 (a : UInt 512) := uresize a
@[export ui_bresize_512] def bresize512 (a : BitVec 512) := bresize a
@[export ui_chain_512] def uchain512 (xs : Array (UInt 512)) : UInt 512 × Option (UInt 512) := uchain xs
@[export ui_bchain_512] def bchain512 (xs : Array (BitVec 512)) : BitVec 512 × Option (BitVec 512) := bchain xs

/-- Literals and the abbreviations. -/
@[export ui_literals]
def literals (a : UInt256) (b : UInt128) : UInt512 × UInt256 × UInt128 :=
  (a.resize 512 * 340282366920938463463374607431768211457, a + 115792089237316195423570985008687907853269984665640564039457584007913129639935,
    b - 1)

/-- A structure with `Inlean.UInt` fields of several widths next to other fields. -/
structure Account where
  balance : UInt256
  nonce : UInt 64
  flags : UInt 8
  name : String
  limit : Option UInt128
  history : Array UInt512
  deriving BEq, Hashable, Repr

def Account.show (a : Account) : String :=
  let limit := match a.limit with | some l => toString l | none => "none"
  s!"{a.balance}/{a.nonce}/{a.flags}/{a.name}/{limit}/" ++ ",".intercalate (a.history.toList.map toString)

/-- One step: every field changes. -/
@[export ui_account_step]
def accountStep (a : Account) (amount : UInt256) : Account × Option UInt256 :=
  let paid := a.balance.checkedSub amount
  ({ balance := paid.getD a.balance, nonce := a.nonce + 1, flags := a.flags ||| 0x80,
     name := a.name ++ "!", limit := a.limit.map (fun (l : UInt128) => l >>> 1),
     history := a.history.push (amount.resize 512 <<< 256 ||| a.balance.resize 512) }, paid)

@[export ui_account_show]
def accountShow (a : Account) : String := a.show

/-- Options, arrays and maps of `Inlean.UInt`. -/
@[export ui_options]
def options (xs : Array (Option UInt128)) (d : UInt128) : Array UInt128 × Option UInt128 :=
  (xs.map (·.getD d), xs.foldl (fun acc x => acc.bind fun a => x.bind fun b => a.checkedAdd b) (some 0))

@[export ui_map]
def map (m : HashMap UInt256 (UInt 64)) (k : UInt256) (v : UInt 64) : HashMap UInt256 (UInt 64) × Option (UInt 64) × Nat :=
  (m.insert k v, m.get? k, m.fold (fun acc k v => acc + k.toNat + v.toNat) 0)

@[export ui_account_set]
def accountSet (m : HashMap Account Nat) (a : Account) : HashMap Account Nat × Nat :=
  (m.insert a (m.size + 1), m.getD a 0)
