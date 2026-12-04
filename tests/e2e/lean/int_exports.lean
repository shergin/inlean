/-
Exported functions over `Int`, checked against Lean by `tests/int_exports.rs`.
-/

@[export iz_arith] def arith (a b : Int) : Int := a * b - a + 3 * b - (a - b) * (a + b)
@[export iz_ediv] def ediv (a b : Int) : Int × Int := (a / b, a % b)
@[export iz_tdiv] def tdiv (a b : Int) : Int × Int := (a.tdiv b, a.tmod b)
@[export iz_fdiv] def fdiv (a b : Int) : Int × Int := (a.fdiv b, a.fmod b)
@[export iz_to_nat] def toNat (a : Int) : Nat × Nat := (a.toNat, a.natAbs)
@[export iz_cmp] def cmp (a b : Int) : Bool × Bool × Bool := (a < b, (a == b, a ≤ b))
@[export iz_pow] def pow (a : Int) (e : Nat) : Int := a ^ (e % 20)
@[export iz_mixed] def mixed (a : Int) (n : Nat) (k : Int32) (u : UInt8) : Int := a * n + k.toInt - u.toNat
@[export iz_sum] def sum (xs : Array Int) : Int := xs.foldl (· + ·) 0
@[export iz_neg_all] def negAll (xs : Array Int) : Array Int := xs.map (- ·)
@[export iz_opt] def opt (o : Option Int) : Option Int := o.map (· * -2)
@[export iz_pair] def pair (p : Int × Nat) : Nat × Int := (p.2, p.1 - p.2)

structure Ledger where
  owner : String
  balance : Int
  history : Array Int

@[export iz_apply] def apply (l : Ledger) (delta : Int) : Ledger :=
  { l with balance := l.balance + delta, history := l.history.push delta }
