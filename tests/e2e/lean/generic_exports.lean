/-
Exported functions with type parameters, checked by `tests/generic_exports.rs`. The Rust caller
chooses the types, Lean carries their values, and a theorem here holds for every such type.
-/

universe u

/-- Returns its argument. -/
@[export ge_ident] def ident {α : Type} (a : α) : α := a
@[export ge_pick] def pick {α : Type} (a b : α) (first : Bool) : α := if first then a else b
@[export ge_dup] def dup {α : Type} (a : α) : α × α := (a, a)
@[export ge_discard] def discard {α : Type} (_a : α) (n : UInt8) : UInt8 := n + 1

-- The forms a type parameter can take.

@[export ge_explicit] def explicit (α : Type) (a : α) : α := a
@[export ge_universe] def inUniverse {α : Type u} (a : α) : α := a
@[export ge_sort] def inSort {α : Sort u} (a : α) : α := a
@[export ge_nothing] def nothing {α : Type} : Option α := none

-- Types over a type parameter.

@[export ge_heaviest]
def heaviest {α : Type} (routes : Array (α × UInt32)) : Option α :=
  (routes.foldl (fun (best : Option (α × UInt32)) r =>
    match best with
    | none => some r
    | some b => if r.2 > b.2 then some r else some b) none).map (·.1)

@[export ge_replicate] def replicate {α : Type} (n : UInt8) (a : α) : Array α := Array.replicate n.toNat a
@[export ge_reverse] def reverse {α : Type} (xs : List α) : List α := xs.reverse
@[export ge_or_else] def orElse {α : Type} (o : Option α) (a : α) : α := o.getD a
@[export ge_exchange] def exchange {ε α : Type} (e : Except ε α) : Except α ε :=
  match e with
  | .ok a => .error a
  | .error x => .ok x

/-- The last of `a` and the elements of a list: a loop, which passes the type on. -/
@[export ge_last]
def last {α : Type} (a : α) : (rest : List α) → α
  | [] => a
  | b :: rest => last b rest

structure Pair (α β : Type) where
  first : α
  second : β

@[export ge_swap] def swap {α β : Type} (p : Pair α β) : Pair β α := ⟨p.second, p.first⟩

-- Two structures that Lean represents as their one field.

structure Wrap (α : Type) where
  val : α

structure Many (α : Type) where
  items : Array α

@[export ge_wrap] def wrap {α : Type} (a : α) : Wrap α := ⟨a⟩
@[export ge_unwrap] def unwrap {α : Type} (w : Wrap α) : α := w.val
@[export ge_wrap_all] def wrapAll {α : Type} (m : Many α) : Array (Wrap α) := m.items.map wrap
@[export ge_many] def many {α : Type} (a b : α) : Many α := ⟨#[a, b]⟩

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (value : α) (right : Tree α)

@[export ge_mirror]
def mirror {α : Type} : (t : Tree α) → Tree α
  | .leaf => .leaf
  | .node l v r => .node (mirror r) v (mirror l)

@[export ge_in_order]
def inOrder {α : Type} : (t : Tree α) → List α
  | .leaf => []
  | .node l v r => inOrder l ++ v :: inOrder r

theorem pick_self {α : Type} (a : α) (first : Bool) : pick a a first = a := by simp [pick]

theorem swap_swap {α β : Type} (p : Pair α β) : swap (swap p) = p := rfl

theorem mirror_mirror {α : Type} (t : Tree α) : mirror (mirror t) = t := by
  induction t with
  | leaf => rfl
  | node l v r hl hr => simp [mirror, hl, hr]

theorem inOrder_mirror {α : Type} (t : Tree α) : inOrder (mirror t) = (inOrder t).reverse := by
  induction t with
  | leaf => rfl
  | node l v r hl hr => simp [mirror, inOrder, hl, hr]
