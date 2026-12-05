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

/-- A structure the crate replaces with a type whose conversions panic on a marker value. -/
structure Tag where
  text : String

structure Holder where
  first : String
  tag : Tag
  last : ByteArray

@[export prim_tag_pair] def tagPair (a b : Tag) : Nat := a.text.length + b.text.length
@[export prim_tag_count] def tagCount (xs : Array Tag) : Nat := xs.size
@[export prim_tag_list_count] def tagListCount (xs : List Tag) : Nat := xs.length
/-- Tags `t0`, `t1`, ... with the marker in the middle. -/
def tags (n : Nat) (marker : String) : List Tag :=
  (List.range n).map (fun i => if i == n / 2 then ⟨marker⟩ else ⟨"t" ++ toString i⟩)
@[export prim_tag_array] def tagArray (n : Nat) (marker : String) : Array Tag := (tags n marker).toArray
@[export prim_tag_array_twice] def tagArrayTwice (n : Nat) (marker : String) : Array Tag × Array Tag :=
  let xs := (tags n marker).toArray
  (xs, xs)
@[export prim_tag_list] def tagList (n : Nat) (marker : String) : List Tag := tags n marker
@[export prim_holder] def holder (marker : String) : Holder := ⟨"first" ++ marker, ⟨marker⟩, ⟨#[1, 2, 3]⟩⟩
@[export prim_holders] def holders (n : Nat) (marker : String) : Array Holder :=
  (tags n marker).toArray.map (fun t => ⟨t.text ++ "!", t, ⟨#[t.text.length.toUInt8]⟩⟩)

/-- A structure of one `UInt64` field, which the crate replaces with a type of its own. -/
structure Ticket where
  id : UInt64

structure Booking where
  ticket : Ticket
  seat : String
  previous : Option Ticket

@[export prim_ticket_next] def ticketNext (t : Ticket) : Ticket := ⟨t.id + 1⟩
@[export prim_ticket_of] def ticketOf (n : Nat) : Ticket := ⟨n.toUInt64 * 3⟩
@[export prim_ticket_id] def ticketId (t : Ticket) (u : Ticket) : UInt64 := t.id * 1000 + u.id
@[export prim_tickets] def tickets (ts : Array Ticket) : Array Ticket := ts.map (fun t => ⟨t.id * 2⟩) |>.push ⟨0⟩
@[export prim_maybe_ticket] def maybeTicket (o : Option Ticket) : Option Ticket := o.map (fun t => ⟨t.id ^^^ 0xff⟩)
@[export prim_rebook] def rebook (b : Booking) (seat : String) : Booking :=
  { ticket := ⟨b.ticket.id + 100⟩, seat := seat, previous := some b.ticket }
