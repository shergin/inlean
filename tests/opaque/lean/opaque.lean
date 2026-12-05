import Std.Data.HashMap

/-
Functions over opaque types, whose values are Rust values that Lean only carries, checked by
the tests in `tests/`. Lean cannot look inside such a value or make one: these functions pass
values on, keep them, give them up and hold them more than once.
-/

opaque Url : Type
opaque Wide : Type
opaque Zst : Type
opaque Shared : Type
opaque Fragile : Type
opaque Token : Type

/-- Arguments and results. -/
@[export url_keep] def keep (u : Url) : Url := u
@[export url_pick] def pick (a b : Url) (first : Bool) : Url := if first then a else b
@[export url_discard] def discard (_u : Url) (n : Nat) : Nat := n + 1
@[export url_twice] def twice (u : Url) : Url × Url := (u, u)

/-- A structure and an inductive type with opaque fields. -/
structure Route where
  url : Url
  weight : UInt32

inductive Link where
  | absent
  | page (url : Url) (title : String)
  | both (first second : Url)

@[export route_make] def makeRoute (u : Url) (w : UInt32) : Route := { url := u, weight := w }
@[export route_heaviest] def heaviest (rs : Array Route) : Option Url :=
  (rs.foldl (fun (best : Option Route) r =>
    match best with
    | none => some r
    | some b => if r.weight > b.weight then some r else some b) none).map (·.url)
@[export route_bump] def bump (r : Route) : Route := { r with weight := r.weight + 1 }
@[export link_url] def linkUrl (l : Link) : Option Url :=
  match l with
  | .absent => none
  | .page u _ => some u
  | .both _ s => some s
@[export link_of] def linkOf (o : Option Url) (title : String) : Link :=
  match o with
  | none => .absent
  | some u => .page u title
@[export link_both] def linkBoth (u : Url) : Link := .both u u

/-- Containers. -/
@[export urls_reverse] def reverse (us : Array Url) : Array Url := us.reverse
@[export urls_doubled] def doubled (us : Array Url) : Array Url := us ++ us
@[export urls_to_list] def toList (us : Array Url) : List Url := us.toList
@[export urls_of_list] def ofList (us : List Url) : Array Url := us.toArray.reverse
@[export urls_grid] def grid (g : Array (Array Url)) : Array (Array Url) := (g.map (·.reverse)).push #[]
@[export urls_head] def head (us : List Url) : Option Url := us.head?
@[export urls_or] def orElse (o : Option Url) (u : Url) : Url := o.getD u
@[export urls_swap] def swap (p : Url × String) : String × Url := (p.2, p.1)
@[export urls_check] def check (u : Url) (ok : Bool) : Except String Url :=
  if ok then .ok u else .error "rejected"
@[export urls_fail] def fail (u : Url) (n : Nat) : Except Url Nat :=
  if n == 0 then .error u else .ok n
@[export urls_index] def index (ks : Array String) (vs : Array Url) : Std.HashMap String Url :=
  (ks.zip vs).foldl (fun m (k, v) => m.insert k v) {}
@[export urls_lookup] def lookup (m : Std.HashMap String Url) (k : String) : Option Url := m.get? k

/-- A type aligned to 16 bytes and a zero-sized type. -/
@[export wide_push] def widePush (w : Wide) (ws : Array Wide) : Array Wide := ws.push w
@[export wide_twice] def wideTwice (w : Wide) : Wide × Wide := (w, w)
@[export zst_many] def zstMany (z : Zst) (n : Nat) : Array Zst := (List.replicate n z).toArray
@[export zst_keep] def zstKeep (z : Zst) : Zst := z

/-- An `Rc` of the crate's, through a type alias. -/
@[export shared_keep] def sharedKeep (s : Shared) : Shared := s
@[export shared_twice] def sharedTwice (s : Shared) : Shared × Array Shared := (s, #[s, s])

/-- A type whose `Clone` panics on a marker. -/
@[export fragile_second] def fragileSecond (_a b : Fragile) : Fragile := b
@[export fragile_twice] def fragileTwice (f : Fragile) : Fragile × Fragile := (f, f)

/-- An opaque type that the crate also maps to a primitive type of its own. -/
@[export token_keep] def tokenKeep (t : Token) : Token := t
@[export token_twice] def tokenTwice (t : Token) : Array Token := #[t, t]

/-- Values a caller lends, kept in what is returned. -/
@[export url_some] def urlSome (u : Url) : Option Url := some u
@[export url_in_array] def urlInArray (u : Url) : Array Url := #[u, u]
@[export url_count_down] def countDown (u : Url) : Nat → Nat
  | 0 => 0
  | n + 1 => countDown u n + 1
