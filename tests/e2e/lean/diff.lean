/-
Functions checked against Lean itself by `tests/differential.rs`.

This file is the single source of truth for both sides: `src/lib.rs` translates it with
`lean_file!`, and the differential test appends `#eval` lines to a copy and runs `lean`.
Every exported name is also the name of the Rust function.
-/

-- Arithmetic, bitwise operations and shifts on every unsigned width.

@[export d_u8_mix]
def dU8Mix (a b : UInt8) : UInt8 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> (a &&& 7)) + ~~~a

@[export d_u16_mix]
def dU16Mix (a b : UInt16) : UInt16 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> (a &&& 15)) + ~~~a

@[export d_u32_mix]
def dU32Mix (a b : UInt32) : UInt32 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> (a &&& 31)) + ~~~a

@[export d_u64_mix]
def dU64Mix (a b : UInt64) : UInt64 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> (a &&& 63)) + ~~~a

@[export d_usize_mix]
def dUSizeMix (a b : USize) : USize :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> (a &&& 63)) + ~~~a

-- The same on every signed width: division truncates, shifts are arithmetic.

@[export d_i8_mix]
def dI8Mix (a b : Int8) : Int8 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> a) + (-a)

@[export d_i16_mix]
def dI16Mix (a b : Int16) : Int16 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> a) + (-a)

@[export d_i32_mix]
def dI32Mix (a b : Int32) : Int32 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> a) + (-a)

@[export d_i64_mix]
def dI64Mix (a b : Int64) : Int64 :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> a) + (-a)

@[export d_isize_mix]
def dISizeMix (a b : ISize) : ISize :=
  ((a * b + a / b) ^^^ (a % b - (a <<< b))) ||| (b >>> a) + (-a)

-- Single operations, so that a disagreement points at one primitive.

@[export d_i32_div] def dI32Div (a b : Int32) : Int32 := a / b
@[export d_i32_mod] def dI32Mod (a b : Int32) : Int32 := a % b
@[export d_i8_shl] def dI8Shl (a b : Int8) : Int8 := a <<< b
@[export d_i8_shr] def dI8Shr (a b : Int8) : Int8 := a >>> b
@[export d_i64_shr] def dI64Shr (a b : Int64) : Int64 := a >>> b
@[export d_u64_shl] def dU64Shl (a b : UInt64) : UInt64 := a <<< b
@[export d_u32_log2] def dU32Log2 (a : UInt32) : UInt32 := a.log2

-- Comparisons and `Bool`.

@[export d_i16_cmp]
def dI16Cmp (a b : Int16) (strict : Bool) : Bool :=
  if strict then a < b else a <= b

@[export d_u64_between]
def dU64Between (lo x hi : UInt64) : Bool :=
  lo <= x && x <= hi || x == 0

-- Conversions between widths: truncation, zero and sign extension.

@[export d_i64_to_i8] def dI64ToI8 (a : Int64) : Int8 := a.toInt8
@[export d_i8_to_i64] def dI8ToI64 (a : Int8) : Int64 := a.toInt64
@[export d_u64_to_u16] def dU64ToU16 (a : UInt64) : UInt16 := a.toUInt16
@[export d_u8_to_u64] def dU8ToU64 (a : UInt8) : UInt64 := a.toUInt64

-- Floats: arithmetic, comparisons and saturating conversions.

@[export d_f64_fma] def dF64Fma (x y z : Float) : Float := x * y + z
@[export d_f64_div] def dF64Div (x y : Float) : Float := x / y - y
@[export d_f64_lt] def dF64Lt (x y : Float) : Bool := x < y
@[export d_f64_to_u8] def dF64ToU8 (x : Float) : UInt8 := x.toUInt8
@[export d_f64_to_u64] def dF64ToU64 (x : Float) : UInt64 := x.toUInt64
@[export d_f64_to_i32] def dF64ToI32 (x : Float) : Int32 := x.toInt32
@[export d_u64_to_f64] def dU64ToF64 (a : UInt64) : Float := a.toFloat
@[export d_f32_mul] def dF32Mul (x y : Float32) : Float32 := x * y - x
@[export d_f32_to_f64] def dF32ToF64 (x : Float32) : Float := x.toFloat

-- Char.

@[export d_char_pick]
def dCharPick (c d : Char) : Char :=
  if c.val < d.val then c else d

@[export d_char_code]
def dCharCode (c : Char) : UInt32 :=
  c.val * 3 + 1

-- Loops and helpers.

@[export d_collatz]
partial def dCollatz (n : UInt64) (steps : UInt32) : UInt32 :=
  if n <= 1 || steps >= 1000 then steps
  else if n % 2 == 0 then dCollatz (n / 2) (steps + 1)
  else dCollatz (3 * n + 1) (steps + 1)

@[export d_gcd]
partial def dGcd (a b : UInt64) : UInt64 :=
  if b == 0 then a else dGcd b (a % b)

@[export d_classify]
def dClassify (x : Int32) : UInt8 :=
  match decide (x < 0), decide (x == 0), decide (x < 100) with
  | true, _, _ => 0
  | _, true, _ => 1
  | _, _, true => 2
  | _, _, _ => 3
