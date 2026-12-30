/-
`Unit` in signatures, and the types that Lean represents as a `Unit`: a structure and an inductive
type with one such field, one with a proof beside it, one that holds only such a structure, and one
with a type parameter at `Unit`.
-/

structure Mark where
  u : Unit
  deriving DecidableEq

structure Checked where
  u : Unit
  h : 2 + 2 = 4

inductive Token where
  | mk (u : Unit)

structure Outer where
  mark : Mark

structure Bx (α : Type) where
  val : α

@[export un_mark_in] def markIn (m : Mark) (n : UInt32) : UInt32 := match m with | ⟨()⟩ => n + 1
@[export un_mark_out] def markOut (_n : UInt32) : Mark := ⟨()⟩
@[export un_checked_in] def checkedIn (c : Checked) (n : Nat) : Nat := if c.u = () then n + 1 else 0
@[export un_checked_out] def checkedOut (_n : Nat) : Checked := ⟨(), rfl⟩
@[export un_token_in] def tokenIn : Token → Nat → Nat | .mk (), n => n + 2
@[export un_token_out] def tokenOut (u : Unit) : Token := .mk u
@[export un_outer] def outer (o : Outer) : Outer × Mark := (o, o.mark)
@[export un_bx_in] def bxIn (b : Bx Unit) (s : String) : String := match b.val with | () => s ++ "!"
@[export un_bx_out] def bxOut (u : Unit) : Bx Unit := ⟨u⟩
@[export un_bx_all] def bxAll (bs : Array (Bx Mark)) : List Mark := bs.toList.map (·.val)
@[export un_unit_in] def unitIn (_u : Unit) (s : String) (_v : Unit) : String := s ++ s
@[export un_unit_out] def unitOut (s : String) : Unit := if s.length > 3 then () else ()
@[export un_unit] def unit : Unit := ()
@[export un_punit] def punit (u : PUnit) : PUnit := u
@[export un_generic] def generic {α : Type} (a : α) (_u : Unit) : α × Unit := (a, ())
@[export un_number] def number (n : UInt32) : UInt32 := n * 3 + 1

theorem unitIn_unit (u v : Unit) (s : String) : unitIn u s v = unitIn () s () := rfl
