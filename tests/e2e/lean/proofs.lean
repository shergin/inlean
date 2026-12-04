/-
Lean code with Unicode notation and theorems, translated by `lean_file!` in `src/lib.rs`.
-/

/-- The larger of two bytes. -/
@[export max_u8]
def maxU8 (a b : UInt8) : UInt8 := if a ≤ b then b else a

theorem maxU8_comm_example : maxU8 3 7 = maxU8 7 3 := by decide

theorem maxU8_ge_left (a b : UInt8) : a ≤ maxU8 a b := by
  unfold maxU8
  split
  · assumption
  · exact UInt8.le_refl a

/-- Sign of a 64-bit integer: -1, 0 or 1. -/
@[export sign_i64]
def signI64 (x : Int64) : Int64 :=
  if x < 0 then -1 else if x = 0 then 0 else 1

theorem signI64_neg : signI64 (-5) = -1 := by decide

@[export fahrenheit]
def fahrenheit (c : Float) (nine five thirtyTwo : Float) : Float := c * nine / five + thirtyTwo

@[export to_unit]
def toUnit (x : Float32) : UInt8 := (x * x).toUInt8

-- `∀ b, ...` and `fun b ↦ ...` in a theorem about Bool.
theorem not_not' : ∀ b : Bool, (!!b) = b := fun b ↦ by cases b <;> rfl
