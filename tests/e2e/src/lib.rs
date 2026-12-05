//! End-to-end tests of `inlean`: Lean blocks in all three forms, translated when this crate
//! is compiled. The assertions are in `tests/`.

/// Functions checked against Lean itself by `tests/differential.rs`.
pub mod diff {
    inlean::lean_file!("lean/diff.lean");
}

/// A file with Unicode syntax and theorems, through `lean_file!`.
pub mod from_file {
    inlean::lean_file!("lean/proofs.lean");
}

/// The token form.
pub mod tokens {
    inlean::lean! {
        -- A comment, which the macro recovers from the source text.
        /-- Doubles x, saturating at the maximum. -/
        @[export saturating_double]
        def saturatingDouble (x : UInt32) : UInt32 :=
          if x <= 2147483647 then 2 * x else 4294967295

        @[export answer]
        def answer : UInt64 := 42

        @[export avg_u8]
        def avgU8 (a b : UInt8) : UInt8 :=
          (a &&& b) + ((a ^^^ b) >>> 1)

        @[export mix_u16]
        def mixU16 (a b : UInt16) : UInt16 :=
          a * 31 + b - (a >>> (3 : UInt16))

        @[export wrap_u64]
        def wrapU64 (a : UInt64) : UInt64 :=
          a * 6364136223846793005 + 1442695040888963407

        @[export usize_rot]
        def usizeRot (a : USize) (k : USize) : USize :=
          (a <<< k) ||| (a >>> (64 - k))

        @[export i8_ops]
        def i8Ops (a b : Int8) : Int8 :=
          a / b + a % b

        @[export i16_neg]
        def i16Neg (a : Int16) : Int16 := -a - 1

        @[export i32_abs_diff]
        def i32AbsDiff (a b : Int32) : Int32 :=
          if a < b then b - a else a - b

        @[export i64_shr]
        def i64Shr (a : Int64) (k : Int64) : Int64 := a >>> k

        @[export isize_mul]
        def isizeMul (a b : ISize) : ISize := a * b

        @[export bool_xor3]
        def boolXor3 (a b c : Bool) : Bool := xor a (xor b c)

        @[export is_vowel]
        def isVowel (c : Char) : Bool :=
          c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u'

        @[export char_or]
        def charOr (b : Bool) (c d : Char) : Char := if b then c else d

        -- A chain of conditions: Lean compiles the shared continuation to join points.
        @[export grade]
        def grade (score : UInt8) : UInt8 :=
          let g := if score >= 90 then 4
            else if score >= 80 then 3
            else if score >= 70 then 2
            else if score >= 60 then 1
            else 0
          g * 10 + (if score % 2 == 0 then 1 else 0)

        @[export weekday_kind]
        def weekdayKind (d : UInt8) : UInt8 :=
          match d with
          | 0 => 2
          | 6 => 2
          | 7 => 0
          | _ => if d > 7 then 0 else 1

        -- A tail-recursive loop.
        @[export count_bits]
        partial def countBits (x : UInt64) (acc : UInt32) : UInt32 :=
          if x == 0 then acc else countBits (x &&& (x - 1)) (acc + 1)

        -- Mutual recursion: not a self tail call, so it stays recursion.
        mutual
          partial def isEven (n : UInt32) : Bool := if n == 0 then true else isOdd (n - 1)
          partial def isOdd (n : UInt32) : Bool := if n == 0 then false else isEven (n - 1)
        end

        @[export is_even]
        def isEvenExport (n : UInt32) : Bool := isEven n

        -- A helper defined in a where clause.
        @[export sum_of_squares]
        def sumOfSquares (a b : UInt32) : UInt32 :=
          sq a + sq b
        where
          sq (x : UInt32) : UInt32 := x * x

        -- A loop with a termination proof instead of partial.
        @[export triangle]
        def triangle (n : UInt8) (acc : UInt32) : UInt32 :=
          if h : n = 0 then acc else triangle (n - 1) (acc + n.toUInt32)
        termination_by n.toNat
        decreasing_by
          have h1 : Not (n.toNat = 0) := fun h2 => h (UInt8.toNat_inj.mp (by simpa using h2))
          rw [UInt8.toNat_sub_of_le]
          . simp
            omega
          . rw [UInt8.le_iff_toNat_le]
            simp
            omega

        theorem answer_eq : answer = 42 := rfl

        theorem saturatingDouble_small : saturatingDouble 21 = 42 := by decide

        theorem saturatingDouble_big : saturatingDouble 3000000000 = 4294967295 := by decide

        theorem boolXor3_comm (a b c : Bool) : boolXor3 a b c = boolXor3 c b a := by
          cases a <;> cases b <;> cases c <;> rfl

        theorem grade_top : grade 95 = 40 := by decide
    }
}

/// The raw string form: Unicode, primes, `fun x ↦` and `·` bullets.
pub mod raw {
    inlean::lean!(
        r#"
/-- `x` clamped to `[lo, hi]`. -/
@[export clamp_i32]
def clamp (lo hi x : Int32) : Int32 :=
  if x < lo then lo else if hi < x then hi else x

def clamp' (x : Int32) : Int32 := clamp (-10) 10 x

@[export clamp_ten]
def clampTen (x : Int32) : Int32 := clamp' x

@[export fold_u8]
def foldU8 (n : UInt8) : UInt8 :=
  go n 0
where
  go (i acc : UInt8) : UInt8 :=
    if h : i = 0 then acc else go (i - 1) (acc ^^^ i)
  termination_by i.toNat
  decreasing_by
    have h1 : i.toNat ≠ 0 := fun h' => h (UInt8.toNat_inj.mp (by simpa using h'))
    rw [UInt8.toNat_sub_of_le]
    · simp; omega
    · rw [UInt8.le_iff_toNat_le]; simp; omega

theorem clamp_self : ∀ b : Bool, (b && true) = b := by
  intro b
  cases b
  · rfl
  · rfl

theorem clampTen_zero : clampTen 0 = 0 := by decide
"#
    );
}

/// A block inside a nested module.
pub mod outer {
    pub mod inner {
        inlean::lean! {
            @[export nested_inc]
            def nestedInc (x : UInt16) : UInt16 := x + 1
        }
    }

    pub fn call_inner(x: u16) -> u16 {
        inner::nested_inc(x)
    }
}

/// Two blocks in one module: each is a separate Lean file.
pub mod two_blocks {
    inlean::lean! {
        @[export first_block]
        def helper (x : UInt32) : UInt32 := x + 100
    }

    inlean::lean! {
        -- The same Lean name as in the block above: blocks do not see each other.
        @[export second_block]
        def helper (x : UInt32) : UInt32 := x * 100
    }
}

/// A block passed through a `macro_rules!` macro: the macro only sees tokens, and rebuilds
/// the text from their positions.
#[macro_export]
macro_rules! lean_via_macro {
    ($($body:tt)*) => {
        inlean::lean! { $($body)* }
    };
}

pub mod via_macro {
    crate::lean_via_macro! {
        @[export via_macro_triple]
        def viaMacroTriple (x : UInt16) : UInt16 :=
          let y := x * 3
          if y < x then 0 else y

        theorem viaMacroTriple_two : viaMacroTriple 2 = 6 := by decide
    }
}

/// The string form without `r#`.
pub mod plain_string {
    inlean::lean!("@[export plain_string_neg] def plainStringNeg (x : Int64) : Int64 := 0 - x");
}

/// Functions over heap objects, checked against Lean by `tests/differential_objects.rs`.
pub mod objects {
    inlean::lean_file!("lean/objects.lean");
}

/// Functions over strings, arrays, options and pairs, checked against Lean by
/// `tests/differential_text.rs`.
pub mod text {
    inlean::lean_file!("lean/text.lean");
}

/// `Float` and `Float32` functions of the C math library, checked by `tests/differential.rs`.
pub mod math {
    inlean::lean_file!("lean/math.lean");
}

/// Structures and inductive types crossing into Rust, checked by `tests/types.rs`.
pub mod types {
    inlean::lean_file!("lean/types.lean");
}

/// Types with type parameters crossing into Rust, checked by `tests/generic.rs`.
pub mod generic {
    inlean::lean_file!("lean/generic.lean");
}

/// Signed integers through `Int`, checked by `tests/ints.rs`.
pub mod ints {
    inlean::lean_file!("lean/ints.lean");
}

/// `Std.HashMap` and `Std.HashSet`, checked by `tests/maps.rs`.
pub mod maps {
    inlean::lean_file!("lean/maps.lean");
}

/// Exported functions over `Int`, checked by `tests/int_exports.rs`.
pub mod int_exports {
    inlean::lean_file!("lean/int_exports.lean");
}

/// Lists, byte and float arrays, maps and sets at the boundary, checked by `tests/boundary.rs`.
pub mod boundary {
    inlean::lean_file!("lean/boundary.lean");
}

/// Generated types as map and set keys, checked by `tests/keys.rs`.
pub mod keys {
    inlean::lean_file!("lean/keys.lean");
}

/// `Except` as `Result`, checked by `tests/except.rs`.
pub mod except {
    inlean::lean_file!("lean/except.lean");
}

/// `Inlean.Map` against its model, checked by `tests/imap.rs`.
pub mod imap {
    inlean::lean_file!("lean/imap.lean");
}

/// Proofs about `Inlean.Map` with the library's lemmas, each new lemma used once.
pub mod imap_proofs {
    inlean::lean!(
        r#"
import Inlean
open Inlean

theorem size_erase_le (m : Map String Nat) (k : String) : (m.erase k).size ≤ m.size := by
  simp only [Map.size_eq, Map.toList_erase, Map.Model.erase]
  exact List.length_filter_le _ _

theorem small_map :
    ((Map.empty : Map Nat Nat).insert 1 2 |>.insert 3 4 |>.insert 1 5 |>.erase 3).toList = [(1, 5)] := by
  simp [Map.Model.insert, Map.Model.erase]

-- toList_emptyc
theorem emptyc_list : (∅ : Map Nat Nat).toList = [] := by simp

-- get?_empty
theorem emptyc_get (k : Nat) : (∅ : Map Nat String).get? k = none := by simp

-- get?_insert_self
theorem insert_self (m : Map String Nat) (k : String) (v : Nat) : (m.insert k v).get? k = some v := by simp

-- get?_insert_of_ne
theorem insert_other (m : Map Nat Nat) (v : Nat) : (m.insert 1 v).get? 2 = m.get? 2 :=
  Map.get?_insert_of_ne m v (by decide)

-- get?_insert
theorem insert_any (m : Map Nat Nat) (k k' v : Nat) :
    (m.insert k v).get? k' = if k == k' then some v else m.get? k' :=
  Map.get?_insert m k k' v

-- get?_erase_self
theorem erase_self (m : Map String Nat) (k : String) : (m.erase k).get? k = none := by simp

-- get?_erase_of_ne
theorem erase_other (m : Map Nat Nat) : (m.erase 1).get? 2 = m.get? 2 :=
  Map.get?_erase_of_ne m (by decide)

-- get?_erase
theorem erase_any (m : Map Nat Nat) (k k' : Nat) :
    (m.erase k).get? k' = if k == k' then none else m.get? k' :=
  Map.get?_erase m k k'

-- getD_eq, with get?_insert_self
theorem getD_insert (m : Map Nat Nat) (k v d : Nat) : (m.insert k v).getD k d = v := by
  simp [Map.getD_eq]

-- contains_eq, with get?_erase_self
theorem contains_erase (m : Map String Nat) (k : String) : (m.erase k).contains k = false := by
  simp [Map.contains_eq]

-- toList_filter
theorem filter_list (m : Map Nat Nat) :
    (m.filter (fun _ v => v > 3)).toList = Map.Model.filter (fun _ v => v > 3) m.toList := by simp

-- toList_mapValues
theorem mapValues_size (m : Map Nat Nat) : (m.mapValues (fun _ v => toString v)).size = m.size := by
  simp [Map.size_eq, Map.Model.mapValues]

/-- Uses the theorems' subject at run time. -/
@[export imp_lookup]
def lookup (k v : Nat) : Option Nat := ((Map.empty : Map Nat Nat).insert k v).get? k
"#
    );
}

/// `BitVec` as unsigned integers and limb arrays, checked by `tests/bitvec.rs`.
pub mod bitvec {
    inlean::lean_file!("lean/bitvec.lean");
}

/// `Inlean.UInt` against `BitVec`, checked by `tests/uint.rs`.
pub mod uint {
    inlean::lean_file!("lean/uint.lean");
}

/// Proofs about exported `Inlean.UInt` functions with the library's lemmas: a change to the
/// statement of a lemma breaks the build here.
pub mod uint_proofs {
    inlean::lean!(
        r#"
import Inlean
open Inlean

/-- The output of a constant-product swap with a 0.3% fee, or none when a step overflows. -/
@[export uip_native_out]
def nativeOut (amountIn reserveIn reserveOut : UInt256) : Option UInt256 := do
  let a ← amountIn.checkedMul 997
  let n ← a.checkedMul reserveOut
  let d ← (← reserveIn.checkedMul 1000).checkedAdd a
  n.checkedDiv d

theorem nativeOut_exact {i x y o : UInt256} (h : nativeOut i x y = some o) :
    o.toNat = i.toNat * 997 * y.toNat / (x.toNat * 1000 + i.toNat * 997) := by
  simp only [nativeOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, n, hn, m, hm, d, hd, h⟩ := h
  have ha := UInt.toNat_of_checkedMul ha
  have hn := UInt.toNat_of_checkedMul hn
  have hm := UInt.toNat_of_checkedMul hm
  have hd := UInt.toNat_of_checkedAdd hd
  simp only [UInt.checkedDiv] at h
  split at h
  · contradiction
  · cases h
    rw [UInt.toNat_div, hn, hd, hm, ha]
    rfl

/-- The difference of two balances, or none when the second is larger. -/
@[export uip_spend]
def spend (balance amount : UInt128) : Option UInt128 := balance.checkedSub amount

theorem spend_exact {b a r : UInt128} (h : spend b a = some r) : r.toNat + a.toNat = b.toNat := by
  obtain ⟨hr, hle⟩ := UInt.toNat_of_checkedSub h
  omega

/-- A share of a total, computed with the full product. -/
@[export uip_share]
def share (amount part total : UInt256) : Option UInt256 := amount.mulDiv part total

theorem share_le {a p t s : UInt256} (h : share a p t = some s) (hp : p ≤ t) : s ≤ a := by
  obtain ⟨hs, ht⟩ := UInt.toNat_of_mulDiv h
  rw [UInt.le_iff_toNat_le] at hp ⊢
  rw [hs]
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm t.toNat]
  exact Nat.mul_le_mul_left _ hp

theorem share_lt_bound {a p t s : UInt256} (_ : share a p t = some s) : s.toNat < 2 ^ 256 :=
  UInt.toNat_lt s

/-- Lemmas that connect the operations to `BitVec`, used by `simp` and directly. -/
theorem add_comm' (a b : UInt 64) : a + b = b + a := by
  ext
  simp [BitVec.add_comm]

theorem xor_self' (a : UInt256) : a ^^^ a = 0 := by
  ext
  simp only [UInt.toBitVec_xor, BitVec.xor_self]
  rfl

theorem shift_zero' (a : UInt128) : a <<< 0 = a ∧ a >>> 0 = a := by
  constructor <;> ext <;> simp

theorem resize_same (a : UInt 64) : (a.resize 64).toNat = a.toNat := by
  simp [UInt.toNat]

theorem mod_lt' (a b : UInt 64) (hb : 0 < b.toNat) : (a % b).toNat < b.toNat := by
  rw [UInt.toNat_mod]
  exact Nat.mod_lt _ hb

theorem of_toNat (a b : UInt 32) (h : a.toNat = b.toNat) : a = b := UInt.eq_of_toNat_eq h

theorem lt_example : UInt.ofNat 256 3 < UInt.ofNat 256 5 := by
  rw [UInt.lt_iff_toNat_lt, UInt.toNat_ofNat, UInt.toNat_ofNat]
  decide

theorem mul_toNat (a b : UInt 64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt.toNat_mul, Nat.mod_eq_of_lt h]
"#
    );
}
