/-
A structure that carries a proof about one fixed-width integer, in a block of numbers only, checked
by `tests/sealed.rs`. Lean passes a value of it as the number.
-/

structure Even where
  n : UInt32
  h : n % 2 = 0

/-- The even number at or below `n`. It proves its result. -/
@[export sn_round]
def Even.round (n : UInt32) : Even :=
  if h : n % 2 = 0 then ⟨n, h⟩ else ⟨n - 1, by
    have h' : ¬ n.toNat % 2 = 0 := fun e => h (UInt32.toNat_inj.mp (by simpa using e))
    have le : (1 : UInt32) ≤ n := UInt32.le_iff_toNat_le.mpr (by simp; omega)
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_mod, UInt32.toNat_sub_of_le _ _ le]
    simp
    omega⟩

@[export sn_half] def Even.half (e : Even) : UInt32 := e.n / 2

/-- Nothing is lost, because the number is even. -/
theorem Even.two_half (e : Even) : 2 * e.half.toNat = e.n.toNat := by
  have h : e.n.toNat % 2 = 0 := by simpa using congrArg UInt32.toNat e.h
  simp [Even.half]
  omega

/-- Represented as the number too, with a public field. -/
structure Wrapped where
  e : Even

@[export sn_wrap] def wrap (n : UInt32) : Wrapped := ⟨.round n⟩
@[export sn_unwrap] def unwrap (w : Wrapped) : UInt32 := w.e.n

/-- Without a proof, and so with a type parameter. -/
structure Wrap (α : Type) where
  val : α

@[export sn_wrap_even] def wrapEven (e : Even) : Wrap Even := ⟨e⟩
@[export sn_unwrap_even] def unwrapEven (w : Wrap Even) : UInt32 := w.val.half
