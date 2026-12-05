/-
Functions over types the crate maps to primitive types of its own (`BitVec 256`, `Nat`,
`Point`), checked by `tests/primitive.rs`.
-/

structure Point where
  x : UInt32
  y : UInt32

/-- Results and arguments of the crate's primitive 256-bit type. -/
@[export prim_add] def add (a b : BitVec 256) : BitVec 256 := a + b
@[export prim_mul_nat] def mulNat (a : BitVec 256) (n : Nat) : Nat := a.toNat * n
@[export prim_of_nat] def ofNat (n : Nat) : BitVec 256 := BitVec.ofNat 256 n
@[export prim_succ] def succ (n : Nat) : Nat := n + 1

/-- Nested in options, arrays and pairs. -/
@[export prim_checked] def checked (a b : BitVec 256) : Option (BitVec 256) :=
  if a.toNat + b.toNat < 2 ^ 256 then some (a + b) else none
@[export prim_sum] def sum (xs : Array (BitVec 256)) : BitVec 256 × Nat :=
  (xs.foldl (· + ·) 0, xs.size)
@[export prim_doubles] def doubles (xs : Array Nat) : Array Nat := xs.map (· * 2)
@[export prim_firsts] def firsts (xs : Array (Option Nat)) : Option Nat × Array (BitVec 256) :=
  (xs.findSome? id, xs.filterMap (fun o => o.map (BitVec.ofNat 256 ·)))

/-- A structure with fields of primitive types of the crate next to plain ones. -/
structure Account where
  id : Nat
  balance : BitVec 256
  history : Array (BitVec 256)
  owner : String
  limit : Option Nat

@[export prim_deposit] def deposit (a : Account) (amount : BitVec 256) : Account :=
  { a with balance := a.balance + amount, history := a.history.push amount, id := a.id + 1 }
@[export prim_open] def openAccount (owner : String) (n : Nat) : Account :=
  { id := n, balance := BitVec.ofNat 256 (2 ^ 255 + n), history := #[], owner, limit := if n == 0 then none else some (n * n) }

/-- The structure the crate replaces with a primitive type. -/
@[export prim_midpoint] def midpoint (a b : Point) : Point :=
  { x := (a.x + b.x) / 2, y := (a.y + b.y) / 2 }
@[export prim_path] def path (ps : Array Point) : Option Point × Nat :=
  (ps.back?, ps.foldl (fun acc p => acc + p.x.toNat + p.y.toNat) 0)
