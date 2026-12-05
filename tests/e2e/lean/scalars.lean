import Std.Data.HashMap

/-
Types Lean passes as scalars crossing unboxed: an enumeration, and an inductive type with one
constructor of one field that is not a `structure`. Each appears as a parameter, a result, a
structure field, an array element and inside `Option`, and the enumeration as a map key.
Checked against Lean by `tests/scalars.rs`.
-/

inductive Suit
  | hearts | spades | clubs | diamonds
  deriving BEq, Hashable, Repr

def Suit.next : Suit → Suit
  | .hearts => .spades
  | .spades => .clubs
  | .clubs => .diamonds
  | .diamonds => .hearts

def Suit.code : Suit → Nat
  | .hearts => 0
  | .spades => 1
  | .clubs => 2
  | .diamonds => 3

def Suit.ofNat (n : Nat) : Suit :=
  match n % 4 with
  | 0 => .hearts
  | 1 => .spades
  | 2 => .clubs
  | _ => .diamonds

inductive Wrap
  | mk (x : UInt32)

def Wrap.val : Wrap → UInt32
  | .mk x => x

structure Card where
  suit : Suit
  rank : UInt8
  name : String
  wrap : Wrap

@[export sc_next] def next (s : Suit) : Suit := s.next
@[export sc_of_nat] def ofNat (n : Nat) : Suit := Suit.ofNat n
@[export sc_code] def code (s : Suit) (t : Suit) : Nat := s.code * 4 + t.code
@[export sc_suits] def suits (xs : Array Suit) : Array Suit := xs.map Suit.next |>.push .clubs
@[export sc_maybe_suit] def maybeSuit (o : Option Suit) : Option Suit := o.map Suit.next
@[export sc_card] def card (c : Card) : Card :=
  { c with suit := c.suit.next, rank := c.rank + 1, name := c.name ++ "*", wrap := .mk (c.wrap.val * 3) }
@[export sc_counts] def counts (xs : Array Suit) : Std.HashMap Suit Nat :=
  xs.foldl (fun m s => m.insert s (m.getD s 0 + 1)) {}
@[export sc_count_map] def countMap (m : Std.HashMap Suit Nat) : Nat :=
  m.fold (fun acc s n => acc + (s.code + 1) * n) 0

@[export sc_wrap] def wrap (x : UInt32) : Wrap := .mk (x + 1)
@[export sc_unwrap] def unwrap (w : Wrap) : UInt32 := w.val * 2
@[export sc_wraps] def wraps (ws : Array Wrap) : Array Wrap := ws.map (fun w => .mk (w.val + 7)) |>.reverse
@[export sc_maybe_wrap] def maybeWrap (o : Option Wrap) : Option Wrap := o.map (fun w => .mk (w.val ^^^ 0xffff))

-- Printers for the oracle.
def Suit.show (s : Suit) : String := toString s.code
def Card.show (c : Card) : String := s!"{c.suit.show}/{c.rank}/{c.name}/{c.wrap.val}"
