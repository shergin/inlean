/-
`Float` and `Float32` functions implemented by the C math library, checked bit for bit against
Lean by `tests/differential.rs` and translated by `lean_file!` in `src/lib.rs`.
-/

@[export m_sqrt] def mSqrt (x : Float) : Float := x.sqrt
@[export m_floor] def mFloor (x : Float) : Float := x.floor
@[export m_ceil] def mCeil (x : Float) : Float := x.ceil
@[export m_round] def mRound (x : Float) : Float := x.round
@[export m_abs] def mAbs (x : Float) : Float := x.abs
@[export m_sin] def mSin (x : Float) : Float := x.sin
@[export m_cos] def mCos (x : Float) : Float := x.cos
@[export m_tan] def mTan (x : Float) : Float := x.tan
@[export m_exp] def mExp (x : Float) : Float := x.exp
@[export m_exp2] def mExp2 (x : Float) : Float := x.exp2
@[export m_log] def mLog (x : Float) : Float := x.log
@[export m_log2] def mLog2 (x : Float) : Float := x.log2
@[export m_log10] def mLog10 (x : Float) : Float := x.log10
@[export m_cbrt] def mCbrt (x : Float) : Float := x.cbrt
@[export m_atan] def mAtan (x : Float) : Float := x.atan
@[export m_tanh] def mTanh (x : Float) : Float := x.tanh
@[export m_pow] def mPow (x y : Float) : Float := x ^ y
@[export m_atan2] def mAtan2 (y x : Float) : Float := Float.atan2 y x

@[export m32_sqrt] def m32Sqrt (x : Float32) : Float32 := x.sqrt
@[export m32_floor] def m32Floor (x : Float32) : Float32 := x.floor
@[export m32_ceil] def m32Ceil (x : Float32) : Float32 := x.ceil
@[export m32_round] def m32Round (x : Float32) : Float32 := x.round
@[export m32_sin] def m32Sin (x : Float32) : Float32 := x.sin
@[export m32_cos] def m32Cos (x : Float32) : Float32 := x.cos
@[export m32_exp] def m32Exp (x : Float32) : Float32 := x.exp
@[export m32_log] def m32Log (x : Float32) : Float32 := x.log
@[export m32_cbrt] def m32Cbrt (x : Float32) : Float32 := x.cbrt
@[export m32_pow] def m32Pow (x y : Float32) : Float32 := x ^ y
@[export m32_atan2] def m32Atan2 (y x : Float32) : Float32 := Float32.atan2 y x
