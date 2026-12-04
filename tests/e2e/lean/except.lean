import Std.Data.HashMap

/-
`Except ε α` at the boundary as `Result<T, E>`, checked against Lean by `tests/except.rs`.
-/

open Std

inductive Problem
  | tooBig (limit : Nat) (got : Nat)
  | negative (value : Int)
  | named (what : String)
  deriving Repr

structure Failure where
  code : UInt16
  message : String
  context : Array String

structure Reading where
  sensor : String
  value : Int

/-- Parses a decimal number with `do` and `throw`. -/
@[export ex_parse]
def parse (s : String) : Except String Nat := do
  if s.isEmpty then throw "empty"
  let mut n := 0
  for c in s.toList do
    if !c.isDigit then throw s!"not a digit: {c}"
    n := n * 10 + (c.toNat - '0'.toNat)
  return n

@[export ex_check]
def check (x : Int) (limit : Nat) : Except Problem Reading := do
  if x < 0 then throw (.negative x)
  if x.toNat > limit then throw (.tooBig limit x.toNat)
  if x == 13 then throw (.named "unlucky")
  pure { sensor := "s" ++ toString x, value := x * 2 }

@[export ex_validate]
def validate (xs : Array Nat) : Except Failure (Array Nat) := do
  let mut out := #[]
  for x in xs do
    if x % 7 == 6 then throw { code := x.toUInt16, message := "bad " ++ toString x, context := out.map toString }
    out := out.push (x * 3)
  return out

@[export ex_unit] def unitCheck (n : Nat) : Except Nat Unit := if n % 2 == 0 then pure () else throw n
@[export ex_scalar] def scalar (n : UInt32) : Except UInt8 UInt64 := if n < 1000 then .ok (n.toUInt64 * 5) else .error (n % 256).toUInt8
@[export ex_option] def option (n : Nat) : Except String (Option Nat) := if n == 0 then throw "zero" else pure (if n % 2 == 0 then some (n / 2) else none)
@[export ex_map] def mapResult (n : Nat) : Except String (HashMap String Nat) :=
  if n > 100 then throw "too many" else pure ((List.range n).foldl (fun m i => m.insert ("k" ++ toString i) (i * i)) {})

/-- `Except` as a parameter. -/
@[export ex_describe] def describe (r : Except String Nat) : String :=
  match r with
  | .ok n => "ok " ++ toString n
  | .error e => "error " ++ e

@[export ex_collect]
def collect (rs : List (Except String Nat)) : Except String (List Nat) := rs.mapM id

@[export ex_nested]
def nested (rs : Array (Option (Except Nat String))) (p : Except Int Bool × Nat) : Nat × String :=
  let ok := rs.foldl (fun acc r => match r with | some (.ok s) => acc + s.length | some (.error n) => acc + n | none => acc) 0
  (ok, match p.1 with | .ok b => toString b ++ "/" ++ toString p.2 | .error i => toString i ++ "/" ++ toString p.2)

structure Job where
  name : String
  result : Except Problem Nat
  attempts : Array (Except String Unit)

structure Box2 (α β : Type) where
  first : Except α β
  second : List (Except β α)

@[export ex_job] def job (j : Job) : Job :=
  { j with result := j.result.map (· + 1), attempts := j.attempts.push (.error j.name) }

@[export ex_box] def box2 (b : Box2 String Nat) : Box2 Nat String :=
  { first := match b.first with | .ok n => .error n | .error s => .ok s,
    second := b.second.map (fun r => match r with | .ok s => .ok s.length | .error n => .error (toString n)) }
