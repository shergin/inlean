/-
`toString` of the signed fixed-width integers, and their conversions to and from `Int`
with values outside their range, checked against Lean by `tests/ints.rs`.
-/

@[export ix_show_i8] def showI8 (x : Int8) : String := toString x
@[export ix_show_i16] def showI16 (x : Int16) : String := toString x
@[export ix_show_i32] def showI32 (x : Int32) : String := toString x
@[export ix_show_i64] def showI64 (x : Int64) : String := toString x
@[export ix_show_isize] def showISize (x : ISize) : String := toString x

/-- `x` as an `Int`, moved by `±k`, printed, and wrapped back to the width. -/
@[export ix_round_i8] def roundI8 (x : Int8) (k : Nat) (neg : Bool) : String :=
  let i := x.toInt + (if neg then -(k : Int) else k)
  toString i ++ "/" ++ toString i.toInt8 ++ "/" ++ toString (Int8.ofInt i)
@[export ix_round_i16] def roundI16 (x : Int16) (k : Nat) (neg : Bool) : String :=
  let i := x.toInt + (if neg then -(k : Int) else k)
  toString i ++ "/" ++ toString i.toInt16 ++ "/" ++ toString (Int16.ofInt i)
@[export ix_round_i32] def roundI32 (x : Int32) (k : Nat) (neg : Bool) : String :=
  let i := x.toInt + (if neg then -(k : Int) else k)
  toString i ++ "/" ++ toString i.toInt32 ++ "/" ++ toString (Int32.ofInt i)
@[export ix_round_i64] def roundI64 (x : Int64) (k : Nat) (neg : Bool) : String :=
  let i := x.toInt + (if neg then -(k : Int) else k)
  toString i ++ "/" ++ toString i.toInt64 ++ "/" ++ toString (Int64.ofInt i)
@[export ix_round_isize] def roundISize (x : ISize) (k : Nat) (neg : Bool) : String :=
  let i := x.toInt + (if neg then -(k : Int) else k)
  toString i ++ "/" ++ toString i.toISize ++ "/" ++ toString (ISize.ofInt i)

/-- Returns the wrapped value itself, so the scalar result crosses too. -/
@[export ix_wrap_i32] def wrapI32 (k : Nat) (neg : Bool) : Int32 :=
  (if neg then -(k : Int) else k).toInt32
