/-
The Lean library of inlean, which a block gets with `import Inlean`.

It holds Rust's standard collections: `Vec`, `VecDeque`, `HashMap` and `HashSet`. In a block
each is the Rust collection itself, held as a Rust value, and its operations run Rust's code.
Here each is defined by a model in plain Lean, which proofs are about.

A collection is used at concrete element types, and each use is declared once in the block:

    instantiate HashMap String UInt64

That line writes the operations for those types, each bound to the Rust function that runs
for it, and an instance of the collection's class. The functions a block calls, such as
`HashMap.insert`, are generic over the class.
-/
import Std.Data.HashMap
import Std.Data.HashSet

namespace Inlean

/-! ## Vec -/

/-- Rust's `Vec<T>`. The model is the array of its elements. -/
structure Vec (α : Type) where
  /-- The elements, first to last. For proofs: compiled code cannot use it. -/
  items : Array α

/-
The model of each operation. They are `noncomputable` so that no compiled code can call one:
what a block holds at run time is the Rust value, which these know nothing about.
-/
namespace Vec.Model
variable {α : Type}
noncomputable def empty : Vec α := ⟨#[]⟩
noncomputable def push (v : Vec α) (a : α) : Vec α := ⟨v.items.push a⟩
noncomputable def pop (v : Vec α) : Vec α := ⟨v.items.pop⟩
noncomputable def back? (v : Vec α) : Option α := v.items.back?
noncomputable def size (v : Vec α) : Nat := v.items.size
noncomputable def get? (v : Vec α) (i : Nat) : Option α := v.items[i]?
noncomputable def get (v : Vec α) (i : Nat) (h : i < v.items.size) : α := v.items[i]
noncomputable def getD (v : Vec α) (i : Nat) (fallback : α) : α := (v.items[i]?).getD fallback
noncomputable def set (v : Vec α) (i : Nat) (a : α) : Vec α := ⟨v.items.setIfInBounds i a⟩
noncomputable def truncate (v : Vec α) (n : Nat) : Vec α := ⟨v.items.extract 0 n⟩
noncomputable def append (v w : Vec α) : Vec α := ⟨v.items ++ w.items⟩
noncomputable def reverse (v : Vec α) : Vec α := ⟨v.items.reverse⟩
noncomputable def toArray (v : Vec α) : Array α := v.items
noncomputable def ofArray (a : Array α) : Vec α := ⟨a⟩
noncomputable def foldl {β : Type} (f : β → α → β) (init : β) (v : Vec α) : β := v.items.foldl f init
noncomputable def any (v : Vec α) (p : α → Bool) : Bool := v.items.any p
noncomputable def all (v : Vec α) (p : α → Bool) : Bool := v.items.all p
noncomputable def filter (v : Vec α) (p : α → Bool) : Vec α := ⟨v.items.filter p⟩
noncomputable def map (v : Vec α) (f : α → α) : Vec α := ⟨v.items.map f⟩
noncomputable def find? (v : Vec α) (p : α → Bool) : Option α := v.items.find? p
end Vec.Model

/--
The operations of a `Vec α`, for one `α`. `instantiate Vec α` makes the instance: each
operation is a declaration bound to Rust, and is its model by definition.
-/
class Vec.Ops (α : Type) where
  empty : Vec α
  push : Vec α → α → Vec α
  pop : Vec α → Vec α
  back? : Vec α → Option α
  size : Vec α → Nat
  get? : Vec α → Nat → Option α
  get : (v : Vec α) → (i : Nat) → i < v.items.size → α
  getD : Vec α → Nat → α → α
  set : Vec α → Nat → α → Vec α
  truncate : Vec α → Nat → Vec α
  append : Vec α → Vec α → Vec α
  reverse : Vec α → Vec α
  toArray : Vec α → Array α
  ofArray : Array α → Vec α
  foldl : {β : Type} → (β → α → β) → β → Vec α → β
  any : Vec α → (α → Bool) → Bool
  all : Vec α → (α → Bool) → Bool
  filter : Vec α → (α → Bool) → Vec α
  map : Vec α → (α → α) → Vec α
  find? : Vec α → (α → Bool) → Option α
  empty_eq : empty = Vec.Model.empty
  push_eq : ∀ v a, push v a = Vec.Model.push v a
  pop_eq : ∀ v, pop v = Vec.Model.pop v
  back?_eq : ∀ v, back? v = Vec.Model.back? v
  size_eq : ∀ v, size v = Vec.Model.size v
  get?_eq : ∀ v i, get? v i = Vec.Model.get? v i
  get_eq : ∀ v i h, get v i h = Vec.Model.get v i h
  getD_eq : ∀ v i fallback, getD v i fallback = Vec.Model.getD v i fallback
  set_eq : ∀ v i a, set v i a = Vec.Model.set v i a
  truncate_eq : ∀ v n, truncate v n = Vec.Model.truncate v n
  append_eq : ∀ v w, append v w = Vec.Model.append v w
  reverse_eq : ∀ v, reverse v = Vec.Model.reverse v
  toArray_eq : ∀ v, toArray v = Vec.Model.toArray v
  ofArray_eq : ∀ a, ofArray a = Vec.Model.ofArray a
  foldl_eq : ∀ {β : Type} (f : β → α → β) (init : β) (v : Vec α), foldl f init v = Vec.Model.foldl f init v
  any_eq : ∀ v p, any v p = Vec.Model.any v p
  all_eq : ∀ v p, all v p = Vec.Model.all v p
  filter_eq : ∀ v p, filter v p = Vec.Model.filter v p
  map_eq : ∀ v f, map v f = Vec.Model.map v f
  find?_eq : ∀ v p, find? v p = Vec.Model.find? v p

namespace Vec
variable {α : Type}

@[ext] theorem ext {v w : Vec α} (h : v.items = w.items) : v = w := by
  cases v; cases w; simp_all

variable [Ops α]

/-- A `Vec` with no elements. -/
@[inline] def empty : Vec α := Ops.empty
/-- `v` with `a` added at the end. -/
@[inline] def push (v : Vec α) (a : α) : Vec α := Ops.push v a
/-- `v` without its last element, or `v` if it is empty. -/
@[inline] def pop (v : Vec α) : Vec α := Ops.pop v
/-- The last element. -/
@[inline] def back? (v : Vec α) : Option α := Ops.back? v
/-- The number of elements. -/
@[inline] def size (v : Vec α) : Nat := Ops.size v
@[inline] def isEmpty (v : Vec α) : Bool := v.size == 0
/-- The element at `i`, counting from 0. -/
@[inline] def get? (v : Vec α) (i : Nat) : Option α := Ops.get? v i
/-- The element at `i`, or `fallback` if there is none. -/
@[inline] def getD (v : Vec α) (i : Nat) (fallback : α) : α := Ops.getD v i fallback
/-- `v` with the element at `i` replaced by `a`, or `v` if there is no such element. -/
@[inline] def set (v : Vec α) (i : Nat) (a : α) : Vec α := Ops.set v i a
/-- The first `n` elements of `v`. -/
@[inline] def truncate (v : Vec α) (n : Nat) : Vec α := Ops.truncate v n
/-- The elements of `v` followed by those of `w`. -/
@[inline] def append (v w : Vec α) : Vec α := Ops.append v w
@[inline] def reverse (v : Vec α) : Vec α := Ops.reverse v
/-- The elements as a Lean array. Each is converted. -/
@[inline] def toArray (v : Vec α) : Array α := Ops.toArray v
/-- A `Vec` of the elements of a Lean array. Each is converted. -/
@[inline] def ofArray (a : Array α) : Vec α := Ops.ofArray a
/--
`foldl` over the `k` elements from `i` on. It is a loop in Lean, and not `Ops.foldl`, so that
Lean compiles it for each `f`: Rust's loop calls `f` as a closure, which takes and returns
every number as an object.
-/
@[specialize] def foldl.go {β : Type} (v : Vec α) (f : β → α → β) : (k i : Nat) → i + k = v.items.size → β → β
  | 0, _, _, acc => acc
  | k + 1, i, h, acc => go v f k (i + 1) (by omega) (f acc (Ops.get v i (by omega)))
/-- `f` applied to what it gave for the elements before and to each element in turn, from `init`. -/
@[inline] def foldl {β : Type} (v : Vec α) (f : β → α → β) (init : β) : β :=
  foldl.go v f v.size 0 (by simp [size, Ops.size_eq, Model.size]) init
/-- Whether `p` holds for some element. -/
@[inline] def any (v : Vec α) (p : α → Bool) : Bool := Ops.any v p
/-- Whether `p` holds for every element. -/
@[inline] def all (v : Vec α) (p : α → Bool) : Bool := Ops.all v p
/-- The elements of `v` that `p` holds for, in their order. -/
@[inline] def filter (v : Vec α) (p : α → Bool) : Vec α := Ops.filter v p
/-- `v` with each element replaced by what `f` gives for it. The elements keep their type. -/
@[inline] def map (v : Vec α) (f : α → α) : Vec α := Ops.map v f
/-- The first element that `p` holds for. -/
@[inline] def find? (v : Vec α) (p : α → Bool) : Option α := Ops.find? v p

instance : EmptyCollection (Vec α) := ⟨empty⟩
instance : Inhabited (Vec α) := ⟨empty⟩
instance : Append (Vec α) := ⟨append⟩
@[simp] theorem size_eq (v : Vec α) : v.size = v.items.size := by simp [size, Ops.size_eq, Model.size]

/-- `v[i]`, for an `i` that is known to be less than `v.size`. -/
instance : GetElem (Vec α) Nat α (fun v i => i < v.size) := ⟨fun v i h => Ops.get v i (size_eq v ▸ h)⟩
instance {m : Type u → Type v} [Monad m] : ForIn m (Vec α) α := ⟨fun v init f => forIn v.toArray init f⟩

@[simp] theorem items_empty : (empty : Vec α).items = #[] := by simp [empty, Ops.empty_eq, Model.empty]
@[simp] theorem items_emptyCollection : (∅ : Vec α).items = #[] := items_empty
@[simp] theorem items_default : (default : Vec α).items = #[] := items_empty
@[simp] theorem items_push (v : Vec α) (a : α) : (v.push a).items = v.items.push a := by
  simp [push, Ops.push_eq, Model.push]
@[simp] theorem items_pop (v : Vec α) : v.pop.items = v.items.pop := by simp [pop, Ops.pop_eq, Model.pop]
@[simp] theorem back?_eq (v : Vec α) : v.back? = v.items.back? := by simp [back?, Ops.back?_eq, Model.back?]
@[simp] theorem isEmpty_eq (v : Vec α) : v.isEmpty = (v.items.size == 0) := by simp [isEmpty]
@[simp] theorem get?_eq (v : Vec α) (i : Nat) : v.get? i = v.items[i]? := by simp [get?, Ops.get?_eq, Model.get?]
@[simp] theorem getD_eq (v : Vec α) (i : Nat) (fallback : α) : v.getD i fallback = (v.items[i]?).getD fallback := by
  simp [getD, Ops.getD_eq, Model.getD]
@[simp] theorem getElem_eq (v : Vec α) (i : Nat) (h : i < v.size) : v[i] = v.items[i]'(size_eq v ▸ h) :=
  Ops.get_eq v i _
@[simp] theorem items_set (v : Vec α) (i : Nat) (a : α) : (v.set i a).items = v.items.setIfInBounds i a := by
  simp [set, Ops.set_eq, Model.set]
@[simp] theorem items_truncate (v : Vec α) (n : Nat) : (v.truncate n).items = v.items.extract 0 n := by
  simp [truncate, Ops.truncate_eq, Model.truncate]
@[simp] theorem items_append (v w : Vec α) : (v ++ w).items = v.items ++ w.items := by
  show (Ops.append v w).items = v.items ++ w.items
  rw [Ops.append_eq]; rfl
@[simp] theorem items_reverse (v : Vec α) : v.reverse.items = v.items.reverse := by
  simp [reverse, Ops.reverse_eq, Model.reverse]
@[simp] theorem toArray_eq (v : Vec α) : v.toArray = v.items := by simp [toArray, Ops.toArray_eq, Model.toArray]
@[simp] theorem items_ofArray (a : Array α) : (ofArray a).items = a := by simp [ofArray, Ops.ofArray_eq, Model.ofArray]
theorem foldl.go_eq {β : Type} (v : Vec α) (f : β → α → β) (k i : Nat) (h : i + k = v.items.size) (acc : β) :
    foldl.go v f k i h acc = (v.items.toList.drop i).foldl f acc := by
  induction k generalizing i acc with
  | zero => simp [foldl.go, List.drop_eq_nil_of_le (show v.items.toList.length ≤ i by simp; omega)]
  | succ k ih =>
    rw [foldl.go, ih, List.drop_eq_getElem_cons (show i < v.items.toList.length by simp; omega)]
    simp [Ops.get_eq, Model.get]
@[simp] theorem foldl_eq {β : Type} (v : Vec α) (f : β → α → β) (init : β) : v.foldl f init = v.items.foldl f init := by
  simp [foldl, foldl.go_eq]
@[simp] theorem any_eq (v : Vec α) (p : α → Bool) : v.any p = v.items.any p := by simp [any, Ops.any_eq, Model.any]
@[simp] theorem all_eq (v : Vec α) (p : α → Bool) : v.all p = v.items.all p := by simp [all, Ops.all_eq, Model.all]
@[simp] theorem items_filter (v : Vec α) (p : α → Bool) : (v.filter p).items = v.items.filter p := by
  simp [filter, Ops.filter_eq, Model.filter]
@[simp] theorem items_map (v : Vec α) (f : α → α) : (v.map f).items = v.items.map f := by
  simp [map, Ops.map_eq, Model.map]
@[simp] theorem find?_eq (v : Vec α) (p : α → Bool) : v.find? p = v.items.find? p := by
  simp [find?, Ops.find?_eq, Model.find?]

end Vec

/-! ## VecDeque -/

/-- Rust's `VecDeque<T>`. The model is the array of its elements, front to back. -/
structure VecDeque (α : Type) where
  /-- The elements, front to back. For proofs: compiled code cannot use it. -/
  items : Array α

namespace VecDeque.Model
variable {α : Type}
noncomputable def empty : VecDeque α := ⟨#[]⟩
noncomputable def pushBack (d : VecDeque α) (a : α) : VecDeque α := ⟨d.items.push a⟩
noncomputable def pushFront (d : VecDeque α) (a : α) : VecDeque α := ⟨#[a] ++ d.items⟩
noncomputable def popBack (d : VecDeque α) : VecDeque α := ⟨d.items.pop⟩
noncomputable def popFront (d : VecDeque α) : VecDeque α := ⟨d.items.extract 1 d.items.size⟩
noncomputable def front? (d : VecDeque α) : Option α := d.items[0]?
noncomputable def back? (d : VecDeque α) : Option α := d.items.back?
noncomputable def size (d : VecDeque α) : Nat := d.items.size
noncomputable def get? (d : VecDeque α) (i : Nat) : Option α := d.items[i]?
noncomputable def getD (d : VecDeque α) (i : Nat) (fallback : α) : α := (d.items[i]?).getD fallback
noncomputable def toArray (d : VecDeque α) : Array α := d.items
noncomputable def ofArray (a : Array α) : VecDeque α := ⟨a⟩
noncomputable def foldl {β : Type} (f : β → α → β) (init : β) (d : VecDeque α) : β := d.items.foldl f init
noncomputable def any (d : VecDeque α) (p : α → Bool) : Bool := d.items.any p
noncomputable def all (d : VecDeque α) (p : α → Bool) : Bool := d.items.all p
noncomputable def filter (d : VecDeque α) (p : α → Bool) : VecDeque α := ⟨d.items.filter p⟩
noncomputable def map (d : VecDeque α) (f : α → α) : VecDeque α := ⟨d.items.map f⟩
noncomputable def find? (d : VecDeque α) (p : α → Bool) : Option α := d.items.find? p
end VecDeque.Model

/-- The operations of a `VecDeque α`, for one `α`. `instantiate VecDeque α` makes the instance. -/
class VecDeque.Ops (α : Type) where
  empty : VecDeque α
  pushBack : VecDeque α → α → VecDeque α
  pushFront : VecDeque α → α → VecDeque α
  popBack : VecDeque α → VecDeque α
  popFront : VecDeque α → VecDeque α
  front? : VecDeque α → Option α
  back? : VecDeque α → Option α
  size : VecDeque α → Nat
  get? : VecDeque α → Nat → Option α
  getD : VecDeque α → Nat → α → α
  toArray : VecDeque α → Array α
  ofArray : Array α → VecDeque α
  foldl : {β : Type} → (β → α → β) → β → VecDeque α → β
  any : VecDeque α → (α → Bool) → Bool
  all : VecDeque α → (α → Bool) → Bool
  filter : VecDeque α → (α → Bool) → VecDeque α
  map : VecDeque α → (α → α) → VecDeque α
  find? : VecDeque α → (α → Bool) → Option α
  empty_eq : empty = VecDeque.Model.empty
  pushBack_eq : ∀ d a, pushBack d a = VecDeque.Model.pushBack d a
  pushFront_eq : ∀ d a, pushFront d a = VecDeque.Model.pushFront d a
  popBack_eq : ∀ d, popBack d = VecDeque.Model.popBack d
  popFront_eq : ∀ d, popFront d = VecDeque.Model.popFront d
  front?_eq : ∀ d, front? d = VecDeque.Model.front? d
  back?_eq : ∀ d, back? d = VecDeque.Model.back? d
  size_eq : ∀ d, size d = VecDeque.Model.size d
  get?_eq : ∀ d i, get? d i = VecDeque.Model.get? d i
  getD_eq : ∀ d i fallback, getD d i fallback = VecDeque.Model.getD d i fallback
  toArray_eq : ∀ d, toArray d = VecDeque.Model.toArray d
  ofArray_eq : ∀ a, ofArray a = VecDeque.Model.ofArray a
  foldl_eq : ∀ {β : Type} (f : β → α → β) (init : β) (d : VecDeque α), foldl f init d = VecDeque.Model.foldl f init d
  any_eq : ∀ d p, any d p = VecDeque.Model.any d p
  all_eq : ∀ d p, all d p = VecDeque.Model.all d p
  filter_eq : ∀ d p, filter d p = VecDeque.Model.filter d p
  map_eq : ∀ d f, map d f = VecDeque.Model.map d f
  find?_eq : ∀ d p, find? d p = VecDeque.Model.find? d p

namespace VecDeque
variable {α : Type}

@[ext] theorem ext {d e : VecDeque α} (h : d.items = e.items) : d = e := by
  cases d; cases e; simp_all

variable [Ops α]

/-- A `VecDeque` with no elements. -/
@[inline] def empty : VecDeque α := Ops.empty
/-- `d` with `a` added at the back. -/
@[inline] def pushBack (d : VecDeque α) (a : α) : VecDeque α := Ops.pushBack d a
/-- `d` with `a` added at the front. -/
@[inline] def pushFront (d : VecDeque α) (a : α) : VecDeque α := Ops.pushFront d a
/-- `d` without its last element, or `d` if it is empty. -/
@[inline] def popBack (d : VecDeque α) : VecDeque α := Ops.popBack d
/-- `d` without its first element, or `d` if it is empty. -/
@[inline] def popFront (d : VecDeque α) : VecDeque α := Ops.popFront d
/-- The first element. -/
@[inline] def front? (d : VecDeque α) : Option α := Ops.front? d
/-- The last element. -/
@[inline] def back? (d : VecDeque α) : Option α := Ops.back? d
/-- The number of elements. -/
@[inline] def size (d : VecDeque α) : Nat := Ops.size d
@[inline] def isEmpty (d : VecDeque α) : Bool := d.size == 0
/-- The element at `i`, counting from the front and from 0. -/
@[inline] def get? (d : VecDeque α) (i : Nat) : Option α := Ops.get? d i
/-- The element at `i`, or `fallback` if there is none. -/
@[inline] def getD (d : VecDeque α) (i : Nat) (fallback : α) : α := Ops.getD d i fallback
/-- The elements as a Lean array, front to back. Each is converted. -/
@[inline] def toArray (d : VecDeque α) : Array α := Ops.toArray d
/-- A `VecDeque` of the elements of a Lean array. Each is converted. -/
@[inline] def ofArray (a : Array α) : VecDeque α := Ops.ofArray a
/-- `f` applied to what it gave for the elements before and to each element in turn, front to back. -/
@[inline] def foldl {β : Type} (d : VecDeque α) (f : β → α → β) (init : β) : β := Ops.foldl f init d
/-- Whether `p` holds for some element. -/
@[inline] def any (d : VecDeque α) (p : α → Bool) : Bool := Ops.any d p
/-- Whether `p` holds for every element. -/
@[inline] def all (d : VecDeque α) (p : α → Bool) : Bool := Ops.all d p
/-- The elements of `d` that `p` holds for, in their order. -/
@[inline] def filter (d : VecDeque α) (p : α → Bool) : VecDeque α := Ops.filter d p
/-- `d` with each element replaced by what `f` gives for it. The elements keep their type. -/
@[inline] def map (d : VecDeque α) (f : α → α) : VecDeque α := Ops.map d f
/-- The first element that `p` holds for, from the front. -/
@[inline] def find? (d : VecDeque α) (p : α → Bool) : Option α := Ops.find? d p

instance : EmptyCollection (VecDeque α) := ⟨empty⟩
instance : Inhabited (VecDeque α) := ⟨empty⟩
instance {m : Type u → Type v} [Monad m] : ForIn m (VecDeque α) α := ⟨fun d init f => forIn d.toArray init f⟩

@[simp] theorem items_empty : (empty : VecDeque α).items = #[] := by simp [empty, Ops.empty_eq, Model.empty]
@[simp] theorem items_emptyCollection : (∅ : VecDeque α).items = #[] := items_empty
@[simp] theorem items_default : (default : VecDeque α).items = #[] := items_empty
@[simp] theorem items_pushBack (d : VecDeque α) (a : α) : (d.pushBack a).items = d.items.push a := by
  simp [pushBack, Ops.pushBack_eq, Model.pushBack]
@[simp] theorem items_pushFront (d : VecDeque α) (a : α) : (d.pushFront a).items = #[a] ++ d.items := by
  simp [pushFront, Ops.pushFront_eq, Model.pushFront]
@[simp] theorem items_popBack (d : VecDeque α) : d.popBack.items = d.items.pop := by
  simp [popBack, Ops.popBack_eq, Model.popBack]
@[simp] theorem items_popFront (d : VecDeque α) : d.popFront.items = d.items.extract 1 d.items.size := by
  simp [popFront, Ops.popFront_eq, Model.popFront]
@[simp] theorem front?_eq (d : VecDeque α) : d.front? = d.items[0]? := by simp [front?, Ops.front?_eq, Model.front?]
@[simp] theorem back?_eq (d : VecDeque α) : d.back? = d.items.back? := by simp [back?, Ops.back?_eq, Model.back?]
@[simp] theorem size_eq (d : VecDeque α) : d.size = d.items.size := by simp [size, Ops.size_eq, Model.size]
@[simp] theorem isEmpty_eq (d : VecDeque α) : d.isEmpty = (d.items.size == 0) := by simp [isEmpty]
@[simp] theorem get?_eq (d : VecDeque α) (i : Nat) : d.get? i = d.items[i]? := by
  simp [get?, Ops.get?_eq, Model.get?]
@[simp] theorem getD_eq (d : VecDeque α) (i : Nat) (fallback : α) : d.getD i fallback = (d.items[i]?).getD fallback := by
  simp [getD, Ops.getD_eq, Model.getD]
@[simp] theorem toArray_eq (d : VecDeque α) : d.toArray = d.items := by simp [toArray, Ops.toArray_eq, Model.toArray]
@[simp] theorem items_ofArray (a : Array α) : (ofArray a).items = a := by
  simp [ofArray, Ops.ofArray_eq, Model.ofArray]
@[simp] theorem foldl_eq {β : Type} (d : VecDeque α) (f : β → α → β) (init : β) :
    d.foldl f init = d.items.foldl f init := by simp [foldl, Ops.foldl_eq, Model.foldl]
@[simp] theorem any_eq (d : VecDeque α) (p : α → Bool) : d.any p = d.items.any p := by simp [any, Ops.any_eq, Model.any]
@[simp] theorem all_eq (d : VecDeque α) (p : α → Bool) : d.all p = d.items.all p := by simp [all, Ops.all_eq, Model.all]
@[simp] theorem items_filter (d : VecDeque α) (p : α → Bool) : (d.filter p).items = d.items.filter p := by
  simp [filter, Ops.filter_eq, Model.filter]
@[simp] theorem items_map (d : VecDeque α) (f : α → α) : (d.map f).items = d.items.map f := by
  simp [map, Ops.map_eq, Model.map]
@[simp] theorem find?_eq (d : VecDeque α) (p : α → Bool) : d.find? p = d.items.find? p := by
  simp [find?, Ops.find?_eq, Model.find?]

end VecDeque

/-! ## The order of a hash table -/

opaque ShapePointed : NonemptyType

/--
What the order in which a Rust hash table lists its entries depends on, beyond the entries:
its hash keys, its capacity, and where earlier entries were. Nothing is known about a shape
but that it is a value, so nothing can be proved of an order but what holds for every order.
-/
def Shape : Type := ShapePointed.type

instance : Nonempty Shape := ShapePointed.property

/-- The shape of a table that an instantiation's `empty` makes. -/
noncomputable opaque Shape.initial : Shape

/--
The shape of a table after a change to it, which `step` says all about. Each kind of table has
a type of its own for its steps, so that two tables of different kinds never have one shape,
whatever was done to them: a set of pairs hashes a pair where a map hashes its key, and lists
the same entries in another order.
-/
noncomputable opaque Shape.next {α : Type} (shape : Shape) (step : α) : Shape

instance {α : Type} (entries : List α) : Nonempty { listed : List α // listed.Perm entries } :=
  ⟨⟨entries, .refl entries⟩⟩

/-- The order in which a table of this shape lists `entries`: some order of them. -/
noncomputable opaque Shape.order {α : Type} (shape : Shape) (entries : List α) :
    { listed : List α // listed.Perm entries }

/-! ## HashMap -/

/--
Rust's `HashMap<K, V>`. The model is what the map holds, as Lean's own map, and the shape
that the order of its listings depends on.
-/
structure HashMap (K V : Type) [BEq K] [Hashable K] where
  /-- What the map holds. For proofs: compiled code cannot use it. -/
  content : Std.HashMap K V
  /-- What the order of `toArray`, `keys` and `values` depends on. -/
  shape : Shape

/-- A change to a `HashMap K V`, as far as its shape goes. -/
inductive HashMap.Step (K V : Type) where
  | insert (k : K) (v : V)
  | erase (k : K)
  | filter (p : K → V → Bool)

namespace HashMap.Model
variable {K V : Type} [BEq K] [Hashable K]
noncomputable def empty [LawfulBEq K] : HashMap K V := ⟨{}, Shape.initial⟩
noncomputable def insert [LawfulBEq K] (m : HashMap K V) (k : K) (v : V) : HashMap K V :=
  ⟨m.content.insert k v, m.shape.next (HashMap.Step.insert k v)⟩
noncomputable def erase [LawfulBEq K] (m : HashMap K V) (k : K) : HashMap K V :=
  ⟨m.content.erase k, m.shape.next (HashMap.Step.erase k : HashMap.Step K V)⟩
noncomputable def get? [LawfulBEq K] (m : HashMap K V) (k : K) : Option V := m.content[k]?
noncomputable def getD [LawfulBEq K] (m : HashMap K V) (k : K) (fallback : V) : V := (m.content[k]?).getD fallback
noncomputable def contains [LawfulBEq K] (m : HashMap K V) (k : K) : Bool := m.content.contains k
noncomputable def size [LawfulBEq K] (m : HashMap K V) : Nat := m.content.size
noncomputable def toArray [LawfulBEq K] (m : HashMap K V) : Array (K × V) :=
  (m.shape.order m.content.toList).val.toArray
noncomputable def keys [LawfulBEq K] (m : HashMap K V) : Array K := (toArray m).map (·.1)
noncomputable def values [LawfulBEq K] (m : HashMap K V) : Array V := (toArray m).map (·.2)
noncomputable def fold [LawfulBEq K] {β : Type} (f : β → K → V → β) (init : β) (m : HashMap K V) : β :=
  (toArray m).foldl (fun acc entry => f acc entry.1 entry.2) init
noncomputable def any [LawfulBEq K] (m : HashMap K V) (p : K → V → Bool) : Bool :=
  m.content.toList.any fun entry => p entry.1 entry.2
noncomputable def all [LawfulBEq K] (m : HashMap K V) (p : K → V → Bool) : Bool :=
  m.content.toList.all fun entry => p entry.1 entry.2
noncomputable def filter [LawfulBEq K] (m : HashMap K V) (p : K → V → Bool) : HashMap K V :=
  ⟨m.content.filter p, m.shape.next (HashMap.Step.filter p)⟩
end HashMap.Model

/--
The operations of a `HashMap K V`, for one `K` and one `V`. `instantiate HashMap K V` makes
the instance. The keys are compared with `==`, which has to be equality, because the Rust
map compares the Rust values.
-/
class HashMap.Ops (K V : Type) [BEq K] [Hashable K] [LawfulBEq K] where
  empty : HashMap K V
  insert : HashMap K V → K → V → HashMap K V
  erase : HashMap K V → K → HashMap K V
  get? : HashMap K V → K → Option V
  getD : HashMap K V → K → V → V
  contains : HashMap K V → K → Bool
  size : HashMap K V → Nat
  toArray : HashMap K V → Array (K × V)
  keys : HashMap K V → Array K
  values : HashMap K V → Array V
  fold : {β : Type} → (β → K → V → β) → β → HashMap K V → β
  any : HashMap K V → (K → V → Bool) → Bool
  all : HashMap K V → (K → V → Bool) → Bool
  filter : HashMap K V → (K → V → Bool) → HashMap K V
  empty_eq : empty = HashMap.Model.empty
  insert_eq : ∀ m k v, insert m k v = HashMap.Model.insert m k v
  erase_eq : ∀ m k, erase m k = HashMap.Model.erase m k
  get?_eq : ∀ m k, get? m k = HashMap.Model.get? m k
  getD_eq : ∀ m k fallback, getD m k fallback = HashMap.Model.getD m k fallback
  contains_eq : ∀ m k, contains m k = HashMap.Model.contains m k
  size_eq : ∀ m, size m = HashMap.Model.size m
  toArray_eq : ∀ m, toArray m = HashMap.Model.toArray m
  keys_eq : ∀ m, keys m = HashMap.Model.keys m
  values_eq : ∀ m, values m = HashMap.Model.values m
  fold_eq : ∀ {β : Type} (f : β → K → V → β) (init : β) (m : HashMap K V), fold f init m = HashMap.Model.fold f init m
  any_eq : ∀ m p, any m p = HashMap.Model.any m p
  all_eq : ∀ m p, all m p = HashMap.Model.all m p
  filter_eq : ∀ m p, filter m p = HashMap.Model.filter m p

namespace HashMap
variable {K V : Type} [BEq K] [Hashable K] [LawfulBEq K] [Ops K V]

/-- A map with no entries. -/
@[inline] def empty : HashMap K V := Ops.empty
/-- `m` with `k` mapped to `v`, in place of what `k` was mapped to. -/
@[inline] def insert (m : HashMap K V) (k : K) (v : V) : HashMap K V := Ops.insert m k v
/-- `m` without an entry for `k`. -/
@[inline] def erase (m : HashMap K V) (k : K) : HashMap K V := Ops.erase m k
/-- What `k` is mapped to. -/
@[inline] def get? (m : HashMap K V) (k : K) : Option V := Ops.get? m k
/-- What `k` is mapped to, or `fallback`. -/
@[inline] def getD (m : HashMap K V) (k : K) (fallback : V) : V := Ops.getD m k fallback
/-- Whether `k` is mapped to anything. -/
@[inline] def contains (m : HashMap K V) (k : K) : Bool := Ops.contains m k
/-- The number of entries. -/
@[inline] def size (m : HashMap K V) : Nat := Ops.size m
@[inline] def isEmpty (m : HashMap K V) : Bool := m.size == 0
/-- The entries, in the order the Rust map lists them, which is not said. Each is converted. -/
@[inline] def toArray (m : HashMap K V) : Array (K × V) := Ops.toArray m
/-- The keys, in the order of `toArray`. -/
@[inline] def keys (m : HashMap K V) : Array K := Ops.keys m
/-- The values, in the order of `toArray`. -/
@[inline] def values (m : HashMap K V) : Array V := Ops.values m
/--
`f` applied to what it gave for the entries before and to each entry in turn, from `init`.
The entries come in the order of `toArray`, which is not said: what can be proved of the
result is what holds for every order.
-/
@[inline] def fold {β : Type} (m : HashMap K V) (f : β → K → V → β) (init : β) : β := Ops.fold f init m
/-- Whether `p` holds for some entry. -/
@[inline] def any (m : HashMap K V) (p : K → V → Bool) : Bool := Ops.any m p
/-- Whether `p` holds for every entry. -/
@[inline] def all (m : HashMap K V) (p : K → V → Bool) : Bool := Ops.all m p
/-- `m` with only the entries that `p` holds for. -/
@[inline] def filter (m : HashMap K V) (p : K → V → Bool) : HashMap K V := Ops.filter m p
/-- The map that inserting the entries of `a` in turn into an empty map makes. -/
def ofArray (a : Array (K × V)) : HashMap K V := a.foldl (fun m entry => m.insert entry.1 entry.2) empty

instance : EmptyCollection (HashMap K V) := ⟨empty⟩
instance : Inhabited (HashMap K V) := ⟨empty⟩
instance {m : Type u → Type v} [Monad m] : ForIn m (HashMap K V) (K × V) :=
  ⟨fun map init f => forIn map.toArray init f⟩
instance : GetElem? (HashMap K V) K V (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

@[simp] theorem content_empty : (empty : HashMap K V).content = {} := by simp [empty, Ops.empty_eq, Model.empty]
@[simp] theorem content_emptyCollection : (∅ : HashMap K V).content = {} := content_empty
@[simp] theorem content_default : (default : HashMap K V).content = {} := content_empty
@[simp] theorem content_insert (m : HashMap K V) (k : K) (v : V) : (m.insert k v).content = m.content.insert k v := by
  simp [insert, Ops.insert_eq, Model.insert]
@[simp] theorem content_erase (m : HashMap K V) (k : K) : (m.erase k).content = m.content.erase k := by
  simp [erase, Ops.erase_eq, Model.erase]
@[simp] theorem get?_eq (m : HashMap K V) (k : K) : m.get? k = m.content[k]? := by
  simp [get?, Ops.get?_eq, Model.get?]
@[simp] theorem getElem?_eq (m : HashMap K V) (k : K) : m[k]? = m.content[k]? := get?_eq m k
@[simp] theorem getD_eq (m : HashMap K V) (k : K) (fallback : V) : m.getD k fallback = (m.content[k]?).getD fallback := by
  simp [getD, Ops.getD_eq, Model.getD]
@[simp] theorem contains_eq (m : HashMap K V) (k : K) : m.contains k = m.content.contains k := by
  simp [contains, Ops.contains_eq, Model.contains]
@[simp] theorem size_eq (m : HashMap K V) : m.size = m.content.size := by simp [size, Ops.size_eq, Model.size]
@[simp] theorem isEmpty_eq (m : HashMap K V) : m.isEmpty = m.content.isEmpty := by
  simp [isEmpty, Std.HashMap.isEmpty_eq_size_eq_zero]

/-- A listing is some order of what the map holds. -/
theorem toArray_perm (m : HashMap K V) : m.toArray.toList.Perm m.content.toList := by
  simpa [toArray, Ops.toArray_eq, Model.toArray] using (m.shape.order m.content.toList).property
@[simp] theorem size_toArray (m : HashMap K V) : m.toArray.size = m.content.size := by
  simpa using (toArray_perm m).length_eq
@[simp] theorem mem_toArray (m : HashMap K V) (k : K) (v : V) : (k, v) ∈ m.toArray ↔ m.content[k]? = some v := by
  rw [← Array.mem_toList_iff, (toArray_perm m).mem_iff]
  simp [Std.HashMap.mem_toList_iff_getElem?_eq_some]
theorem keys_eq (m : HashMap K V) : m.keys = m.toArray.map (·.1) := by
  simp [keys, toArray, Ops.keys_eq, Ops.toArray_eq, Model.keys]
theorem values_eq (m : HashMap K V) : m.values = m.toArray.map (·.2) := by
  simp [values, toArray, Ops.values_eq, Ops.toArray_eq, Model.values]
@[simp] theorem size_keys (m : HashMap K V) : m.keys.size = m.content.size := by simp [keys_eq]
@[simp] theorem size_values (m : HashMap K V) : m.values.size = m.content.size := by simp [values_eq]
theorem fold_eq {β : Type} (m : HashMap K V) (f : β → K → V → β) (init : β) :
    m.fold f init = m.toArray.foldl (fun acc entry => f acc entry.1 entry.2) init := by
  simp [fold, toArray, Ops.fold_eq, Ops.toArray_eq, Model.fold]
@[simp] theorem any_eq (m : HashMap K V) (p : K → V → Bool) :
    m.any p = m.content.toList.any fun entry => p entry.1 entry.2 := by simp [any, Ops.any_eq, Model.any]
@[simp] theorem all_eq (m : HashMap K V) (p : K → V → Bool) :
    m.all p = m.content.toList.all fun entry => p entry.1 entry.2 := by simp [all, Ops.all_eq, Model.all]
@[simp] theorem content_filter (m : HashMap K V) (p : K → V → Bool) : (m.filter p).content = m.content.filter p := by
  simp [filter, Ops.filter_eq, Model.filter]

end HashMap

/-! ## HashSet -/

/--
Rust's `HashSet<K>`. The model is what the set holds, as Lean's own set, and the shape that
the order of its listing depends on.
-/
structure HashSet (K : Type) [BEq K] [Hashable K] where
  /-- What the set holds. For proofs: compiled code cannot use it. -/
  content : Std.HashSet K
  /-- What the order of `toArray` depends on. -/
  shape : Shape

/-- A change to a `HashSet K`, as far as its shape goes. -/
inductive HashSet.Step (K : Type) where
  | insert (k : K)
  | erase (k : K)
  | filter (p : K → Bool)

namespace HashSet.Model
variable {K : Type} [BEq K] [Hashable K]
noncomputable def empty [LawfulBEq K] : HashSet K := ⟨{}, Shape.initial⟩
noncomputable def insert [LawfulBEq K] (s : HashSet K) (k : K) : HashSet K :=
  ⟨s.content.insert k, s.shape.next (HashSet.Step.insert k)⟩
noncomputable def erase [LawfulBEq K] (s : HashSet K) (k : K) : HashSet K :=
  ⟨s.content.erase k, s.shape.next (HashSet.Step.erase k)⟩
noncomputable def contains [LawfulBEq K] (s : HashSet K) (k : K) : Bool := s.content.contains k
noncomputable def size [LawfulBEq K] (s : HashSet K) : Nat := s.content.size
noncomputable def toArray [LawfulBEq K] (s : HashSet K) : Array K := (s.shape.order s.content.toList).val.toArray
noncomputable def fold [LawfulBEq K] {β : Type} (f : β → K → β) (init : β) (s : HashSet K) : β := (toArray s).foldl f init
noncomputable def any [LawfulBEq K] (s : HashSet K) (p : K → Bool) : Bool := s.content.toList.any p
noncomputable def all [LawfulBEq K] (s : HashSet K) (p : K → Bool) : Bool := s.content.toList.all p
noncomputable def filter [LawfulBEq K] (s : HashSet K) (p : K → Bool) : HashSet K :=
  ⟨s.content.filter p, s.shape.next (HashSet.Step.filter p)⟩
end HashSet.Model

/--
The operations of a `HashSet K`, for one `K`. `instantiate HashSet K` makes the instance. The
elements are compared with `==`, which has to be equality.
-/
class HashSet.Ops (K : Type) [BEq K] [Hashable K] [LawfulBEq K] where
  empty : HashSet K
  insert : HashSet K → K → HashSet K
  erase : HashSet K → K → HashSet K
  contains : HashSet K → K → Bool
  size : HashSet K → Nat
  toArray : HashSet K → Array K
  fold : {β : Type} → (β → K → β) → β → HashSet K → β
  any : HashSet K → (K → Bool) → Bool
  all : HashSet K → (K → Bool) → Bool
  filter : HashSet K → (K → Bool) → HashSet K
  empty_eq : empty = HashSet.Model.empty
  insert_eq : ∀ s k, insert s k = HashSet.Model.insert s k
  erase_eq : ∀ s k, erase s k = HashSet.Model.erase s k
  contains_eq : ∀ s k, contains s k = HashSet.Model.contains s k
  size_eq : ∀ s, size s = HashSet.Model.size s
  toArray_eq : ∀ s, toArray s = HashSet.Model.toArray s
  fold_eq : ∀ {β : Type} (f : β → K → β) (init : β) (s : HashSet K), fold f init s = HashSet.Model.fold f init s
  any_eq : ∀ s p, any s p = HashSet.Model.any s p
  all_eq : ∀ s p, all s p = HashSet.Model.all s p
  filter_eq : ∀ s p, filter s p = HashSet.Model.filter s p

namespace HashSet
variable {K : Type} [BEq K] [Hashable K] [LawfulBEq K] [Ops K]

/-- A set with no elements. -/
@[inline] def empty : HashSet K := Ops.empty
/-- `s` with `k` in it. -/
@[inline] def insert (s : HashSet K) (k : K) : HashSet K := Ops.insert s k
/-- `s` without `k`. -/
@[inline] def erase (s : HashSet K) (k : K) : HashSet K := Ops.erase s k
/-- Whether `k` is in the set. -/
@[inline] def contains (s : HashSet K) (k : K) : Bool := Ops.contains s k
/-- The number of elements. -/
@[inline] def size (s : HashSet K) : Nat := Ops.size s
@[inline] def isEmpty (s : HashSet K) : Bool := s.size == 0
/-- The elements, in the order the Rust set lists them, which is not said. Each is converted. -/
@[inline] def toArray (s : HashSet K) : Array K := Ops.toArray s
/-- `f` applied to what it gave for the elements before and to each element in turn, in the order of `toArray`. -/
@[inline] def fold {β : Type} (s : HashSet K) (f : β → K → β) (init : β) : β := Ops.fold f init s
/-- Whether `p` holds for some element. -/
@[inline] def any (s : HashSet K) (p : K → Bool) : Bool := Ops.any s p
/-- Whether `p` holds for every element. -/
@[inline] def all (s : HashSet K) (p : K → Bool) : Bool := Ops.all s p
/-- `s` with only the elements that `p` holds for. -/
@[inline] def filter (s : HashSet K) (p : K → Bool) : HashSet K := Ops.filter s p
/-- The set that inserting the elements of `a` in turn into an empty set makes. -/
def ofArray (a : Array K) : HashSet K := a.foldl insert empty

instance : EmptyCollection (HashSet K) := ⟨empty⟩
instance : Inhabited (HashSet K) := ⟨empty⟩
instance {m : Type u → Type v} [Monad m] : ForIn m (HashSet K) K := ⟨fun s init f => forIn s.toArray init f⟩

@[simp] theorem content_empty : (empty : HashSet K).content = {} := by simp [empty, Ops.empty_eq, Model.empty]
@[simp] theorem content_emptyCollection : (∅ : HashSet K).content = {} := content_empty
@[simp] theorem content_default : (default : HashSet K).content = {} := content_empty
@[simp] theorem content_insert (s : HashSet K) (k : K) : (s.insert k).content = s.content.insert k := by
  simp [insert, Ops.insert_eq, Model.insert]
@[simp] theorem content_erase (s : HashSet K) (k : K) : (s.erase k).content = s.content.erase k := by
  simp [erase, Ops.erase_eq, Model.erase]
@[simp] theorem contains_eq (s : HashSet K) (k : K) : s.contains k = s.content.contains k := by
  simp [contains, Ops.contains_eq, Model.contains]
@[simp] theorem size_eq (s : HashSet K) : s.size = s.content.size := by simp [size, Ops.size_eq, Model.size]
@[simp] theorem isEmpty_eq (s : HashSet K) : s.isEmpty = s.content.isEmpty := by
  simp [isEmpty, Std.HashSet.isEmpty_eq_size_eq_zero]

/-- A listing is some order of what the set holds. -/
theorem toArray_perm (s : HashSet K) : s.toArray.toList.Perm s.content.toList := by
  simpa [toArray, Ops.toArray_eq, Model.toArray] using (s.shape.order s.content.toList).property
@[simp] theorem size_toArray (s : HashSet K) : s.toArray.size = s.content.size := by
  simpa using (toArray_perm s).length_eq
@[simp] theorem mem_toArray (s : HashSet K) (k : K) : k ∈ s.toArray ↔ s.content.contains k = true := by
  rw [← Array.mem_toList_iff, (toArray_perm s).mem_iff]
  simp
theorem fold_eq {β : Type} (s : HashSet K) (f : β → K → β) (init : β) : s.fold f init = s.toArray.foldl f init := by
  simp [fold, toArray, Ops.fold_eq, Ops.toArray_eq, Model.fold]
@[simp] theorem any_eq (s : HashSet K) (p : K → Bool) : s.any p = s.content.toList.any p := by
  simp [any, Ops.any_eq, Model.any]
@[simp] theorem all_eq (s : HashSet K) (p : K → Bool) : s.all p = s.content.toList.all p := by
  simp [all, Ops.all_eq, Model.all]
@[simp] theorem content_filter (s : HashSet K) (p : K → Bool) : (s.filter p).content = s.content.filter p := by
  simp [filter, Ops.filter_eq, Model.filter]

end HashSet

/-! ## Holders -/

/-- What holds a collection in a block, when it is not the collection itself. -/
inductive Holder where
  /--
  Rust's `Arc`. The collection is shared by a pointer: one kept in two places, read out of
  another collection, or passed to Rust and back is not copied. One of two holders that
  changes it gets a copy of its own first, which is what Lean does with a value held twice.
  -/
  | arc

/--
The mark that `instantiate ... as Arc` leaves in a block: the Rust value that stands for the
collection type `C` is held in `holder`. Nothing in Lean changes with it: the type, its model
and every theorem are the same. inlean reads it to know the Rust type of `C`.
-/
structure HeldIn (C : Type) where
  holder : Holder

/-! ## Instantiation -/

/-- The text of `stx` as it is written in the source, with single spaces. -/
def written (stx : Lean.Syntax) : String :=
  match stx.getSubstring? (withLeading := false) (withTrailing := false) with
  | some text =>
    let step (state : String × Bool) (c : Char) : String × Bool :=
      if c.isWhitespace then (state.1, true)
      else if state.2 && state.1 ≠ "" then ((state.1.push ' ').push c, false)
      else (state.1.push c, false)
    (text.toString.foldl step ("", false)).1
  | none => "?"

/--
`instantiate Vec α`, `instantiate VecDeque α`, `instantiate HashMap K V` and
`instantiate HashSet K` make a collection usable in the block at those element types.

Compiled Lean code does not know the type of an element, and the Rust collection has to. So
each operation at each element type is a declaration of its own, bound to the Rust function
that runs for it. This command writes them, named after the type as it is written here, and
the instance of the collection's class that the functions of the collection use. Each
declaration is its model by definition, which is what inlean checks before it lets the Rust
function run for it.

`instantiate HashMap K V as Arc` does the same, and has the collection held in Rust's `Arc`:
the Rust type of `HashMap K V` in the block is then `Arc<HashMap<K, V>>`. See `Holder.arc`.
-/
syntax (name := instantiate) "instantiate " ident (ppSpace colGt term:max)* (" as " ident)? : command

open Lean in
/-- The names of the declarations of one instantiation: under the collection and its types as written. -/
def instanceName (kind text : String) (part : String) : Ident :=
  mkIdent (`Inlean.Instances ++ Name.mkSimple s!"{kind} {text}" ++ Name.mkSimple part)

open Lean in
def instantiateVec (α : TSyntax `term) (n : String → Ident) : MacroM (TSyntax `command) :=
  `(@[extern "Inlean.Vec.Model.empty"] def $(n "empty") : Inlean.Vec $α := Inlean.Vec.Model.empty
    @[extern "Inlean.Vec.Model.push"] def $(n "push") (v : Inlean.Vec $α) (a : $α) : Inlean.Vec $α :=
      Inlean.Vec.Model.push v a
    @[extern "Inlean.Vec.Model.pop"] def $(n "pop") (v : Inlean.Vec $α) : Inlean.Vec $α := Inlean.Vec.Model.pop v
    @[extern "Inlean.Vec.Model.back?"] def $(n "back?") (v : @& Inlean.Vec $α) : Option $α :=
      Inlean.Vec.Model.back? v
    @[extern "Inlean.Vec.Model.size"] def $(n "size") (v : @& Inlean.Vec $α) : Nat := Inlean.Vec.Model.size v
    @[extern "Inlean.Vec.Model.get?"] def $(n "get?") (v : @& Inlean.Vec $α) (i : @& Nat) : Option $α :=
      Inlean.Vec.Model.get? v i
    @[extern "Inlean.Vec.Model.get"] def $(n "get") (v : @& Inlean.Vec $α) (i : @& Nat) (h : i < v.items.size) : $α :=
      Inlean.Vec.Model.get v i h
    @[extern "Inlean.Vec.Model.getD"] def $(n "getD") (v : @& Inlean.Vec $α) (i : @& Nat) (fallback : @& $α) : $α :=
      Inlean.Vec.Model.getD v i fallback
    @[extern "Inlean.Vec.Model.set"] def $(n "set") (v : Inlean.Vec $α) (i : @& Nat) (a : $α) : Inlean.Vec $α :=
      Inlean.Vec.Model.set v i a
    @[extern "Inlean.Vec.Model.truncate"] def $(n "truncate") (v : Inlean.Vec $α) (n : @& Nat) : Inlean.Vec $α :=
      Inlean.Vec.Model.truncate v n
    @[extern "Inlean.Vec.Model.append"] def $(n "append") (v : Inlean.Vec $α) (w : @& Inlean.Vec $α) : Inlean.Vec $α :=
      Inlean.Vec.Model.append v w
    @[extern "Inlean.Vec.Model.reverse"] def $(n "reverse") (v : Inlean.Vec $α) : Inlean.Vec $α :=
      Inlean.Vec.Model.reverse v
    @[extern "Inlean.Vec.Model.toArray"] def $(n "toArray") (v : Inlean.Vec $α) : Array $α :=
      Inlean.Vec.Model.toArray v
    @[extern "Inlean.Vec.Model.ofArray"] def $(n "ofArray") (a : Array $α) : Inlean.Vec $α :=
      Inlean.Vec.Model.ofArray a
    @[extern "Inlean.Vec.Model.foldl"] def $(n "foldl") {β : Type} (f : @& (β → $α → β)) (init : β)
        (v : @& Inlean.Vec $α) : β := Inlean.Vec.Model.foldl f init v
    @[extern "Inlean.Vec.Model.any"] def $(n "any") (v : @& Inlean.Vec $α) (p : @& ($α → Bool)) : Bool :=
      Inlean.Vec.Model.any v p
    @[extern "Inlean.Vec.Model.all"] def $(n "all") (v : @& Inlean.Vec $α) (p : @& ($α → Bool)) : Bool :=
      Inlean.Vec.Model.all v p
    @[extern "Inlean.Vec.Model.filter"] def $(n "filter") (v : Inlean.Vec $α) (p : @& ($α → Bool)) : Inlean.Vec $α :=
      Inlean.Vec.Model.filter v p
    @[extern "Inlean.Vec.Model.map"] def $(n "map") (v : Inlean.Vec $α) (f : @& ($α → $α)) : Inlean.Vec $α :=
      Inlean.Vec.Model.map v f
    @[extern "Inlean.Vec.Model.find?"] def $(n "find?") (v : @& Inlean.Vec $α) (p : @& ($α → Bool)) : Option $α :=
      Inlean.Vec.Model.find? v p
    instance $(n "ops"):ident : Inlean.Vec.Ops $α where
      empty := $(n "empty")
      push := $(n "push")
      pop := $(n "pop")
      back? := $(n "back?")
      size := $(n "size")
      get? := $(n "get?")
      get := $(n "get")
      getD := $(n "getD")
      set := $(n "set")
      truncate := $(n "truncate")
      append := $(n "append")
      reverse := $(n "reverse")
      toArray := $(n "toArray")
      ofArray := $(n "ofArray")
      foldl := $(n "foldl")
      any := $(n "any")
      all := $(n "all")
      filter := $(n "filter")
      map := $(n "map")
      find? := $(n "find?")
      empty_eq := rfl
      push_eq := fun _ _ => rfl
      pop_eq := fun _ => rfl
      back?_eq := fun _ => rfl
      size_eq := fun _ => rfl
      get?_eq := fun _ _ => rfl
      get_eq := fun _ _ _ => rfl
      getD_eq := fun _ _ _ => rfl
      set_eq := fun _ _ _ => rfl
      truncate_eq := fun _ _ => rfl
      append_eq := fun _ _ => rfl
      reverse_eq := fun _ => rfl
      toArray_eq := fun _ => rfl
      ofArray_eq := fun _ => rfl
      foldl_eq := fun _ _ _ => rfl
      any_eq := fun _ _ => rfl
      all_eq := fun _ _ => rfl
      filter_eq := fun _ _ => rfl
      map_eq := fun _ _ => rfl
      find?_eq := fun _ _ => rfl)

open Lean in
def instantiateVecDeque (α : TSyntax `term) (n : String → Ident) : MacroM (TSyntax `command) :=
  `(@[extern "Inlean.VecDeque.Model.empty"] def $(n "empty") : Inlean.VecDeque $α := Inlean.VecDeque.Model.empty
    @[extern "Inlean.VecDeque.Model.pushBack"] def $(n "pushBack") (d : Inlean.VecDeque $α) (a : $α) :
        Inlean.VecDeque $α := Inlean.VecDeque.Model.pushBack d a
    @[extern "Inlean.VecDeque.Model.pushFront"] def $(n "pushFront") (d : Inlean.VecDeque $α) (a : $α) :
        Inlean.VecDeque $α := Inlean.VecDeque.Model.pushFront d a
    @[extern "Inlean.VecDeque.Model.popBack"] def $(n "popBack") (d : Inlean.VecDeque $α) : Inlean.VecDeque $α :=
      Inlean.VecDeque.Model.popBack d
    @[extern "Inlean.VecDeque.Model.popFront"] def $(n "popFront") (d : Inlean.VecDeque $α) : Inlean.VecDeque $α :=
      Inlean.VecDeque.Model.popFront d
    @[extern "Inlean.VecDeque.Model.front?"] def $(n "front?") (d : @& Inlean.VecDeque $α) : Option $α :=
      Inlean.VecDeque.Model.front? d
    @[extern "Inlean.VecDeque.Model.back?"] def $(n "back?") (d : @& Inlean.VecDeque $α) : Option $α :=
      Inlean.VecDeque.Model.back? d
    @[extern "Inlean.VecDeque.Model.size"] def $(n "size") (d : @& Inlean.VecDeque $α) : Nat :=
      Inlean.VecDeque.Model.size d
    @[extern "Inlean.VecDeque.Model.get?"] def $(n "get?") (d : @& Inlean.VecDeque $α) (i : @& Nat) : Option $α :=
      Inlean.VecDeque.Model.get? d i
    @[extern "Inlean.VecDeque.Model.getD"] def $(n "getD") (d : @& Inlean.VecDeque $α) (i : @& Nat)
        (fallback : @& $α) : $α := Inlean.VecDeque.Model.getD d i fallback
    @[extern "Inlean.VecDeque.Model.toArray"] def $(n "toArray") (d : Inlean.VecDeque $α) : Array $α :=
      Inlean.VecDeque.Model.toArray d
    @[extern "Inlean.VecDeque.Model.ofArray"] def $(n "ofArray") (a : Array $α) : Inlean.VecDeque $α :=
      Inlean.VecDeque.Model.ofArray a
    @[extern "Inlean.VecDeque.Model.foldl"] def $(n "foldl") {β : Type} (f : @& (β → $α → β)) (init : β)
        (d : @& Inlean.VecDeque $α) : β := Inlean.VecDeque.Model.foldl f init d
    @[extern "Inlean.VecDeque.Model.any"] def $(n "any") (d : @& Inlean.VecDeque $α) (p : @& ($α → Bool)) : Bool :=
      Inlean.VecDeque.Model.any d p
    @[extern "Inlean.VecDeque.Model.all"] def $(n "all") (d : @& Inlean.VecDeque $α) (p : @& ($α → Bool)) : Bool :=
      Inlean.VecDeque.Model.all d p
    @[extern "Inlean.VecDeque.Model.filter"] def $(n "filter") (d : Inlean.VecDeque $α) (p : @& ($α → Bool)) :
        Inlean.VecDeque $α := Inlean.VecDeque.Model.filter d p
    @[extern "Inlean.VecDeque.Model.map"] def $(n "map") (d : Inlean.VecDeque $α) (f : @& ($α → $α)) :
        Inlean.VecDeque $α := Inlean.VecDeque.Model.map d f
    @[extern "Inlean.VecDeque.Model.find?"] def $(n "find?") (d : @& Inlean.VecDeque $α) (p : @& ($α → Bool)) :
        Option $α := Inlean.VecDeque.Model.find? d p
    instance $(n "ops"):ident : Inlean.VecDeque.Ops $α where
      empty := $(n "empty")
      pushBack := $(n "pushBack")
      pushFront := $(n "pushFront")
      popBack := $(n "popBack")
      popFront := $(n "popFront")
      front? := $(n "front?")
      back? := $(n "back?")
      size := $(n "size")
      get? := $(n "get?")
      getD := $(n "getD")
      toArray := $(n "toArray")
      ofArray := $(n "ofArray")
      foldl := $(n "foldl")
      any := $(n "any")
      all := $(n "all")
      filter := $(n "filter")
      map := $(n "map")
      find? := $(n "find?")
      empty_eq := rfl
      pushBack_eq := fun _ _ => rfl
      pushFront_eq := fun _ _ => rfl
      popBack_eq := fun _ => rfl
      popFront_eq := fun _ => rfl
      front?_eq := fun _ => rfl
      back?_eq := fun _ => rfl
      size_eq := fun _ => rfl
      get?_eq := fun _ _ => rfl
      getD_eq := fun _ _ _ => rfl
      toArray_eq := fun _ => rfl
      ofArray_eq := fun _ => rfl
      foldl_eq := fun _ _ _ => rfl
      any_eq := fun _ _ => rfl
      all_eq := fun _ _ => rfl
      filter_eq := fun _ _ => rfl
      map_eq := fun _ _ => rfl
      find?_eq := fun _ _ => rfl)

open Lean in
def instantiateHashMap (κ α : TSyntax `term) (n : String → Ident) : MacroM (TSyntax `command) :=
  `(@[extern "Inlean.HashMap.Model.empty"] def $(n "empty") : Inlean.HashMap $κ $α := Inlean.HashMap.Model.empty
    @[extern "Inlean.HashMap.Model.insert"] def $(n "insert") (m : Inlean.HashMap $κ $α) (k : $κ) (v : $α) :
        Inlean.HashMap $κ $α := Inlean.HashMap.Model.insert m k v
    @[extern "Inlean.HashMap.Model.erase"] def $(n "erase") (m : Inlean.HashMap $κ $α) (k : @& $κ) :
        Inlean.HashMap $κ $α := Inlean.HashMap.Model.erase m k
    @[extern "Inlean.HashMap.Model.get?"] def $(n "get?") (m : @& Inlean.HashMap $κ $α) (k : @& $κ) : Option $α :=
      Inlean.HashMap.Model.get? m k
    @[extern "Inlean.HashMap.Model.getD"] def $(n "getD") (m : @& Inlean.HashMap $κ $α) (k : @& $κ)
        (fallback : @& $α) : $α := Inlean.HashMap.Model.getD m k fallback
    @[extern "Inlean.HashMap.Model.contains"] def $(n "contains") (m : @& Inlean.HashMap $κ $α) (k : @& $κ) : Bool :=
      Inlean.HashMap.Model.contains m k
    @[extern "Inlean.HashMap.Model.size"] def $(n "size") (m : @& Inlean.HashMap $κ $α) : Nat :=
      Inlean.HashMap.Model.size m
    @[extern "Inlean.HashMap.Model.toArray"] def $(n "toArray") (m : Inlean.HashMap $κ $α) : Array ($κ × $α) :=
      Inlean.HashMap.Model.toArray m
    @[extern "Inlean.HashMap.Model.keys"] def $(n "keys") (m : @& Inlean.HashMap $κ $α) : Array $κ :=
      Inlean.HashMap.Model.keys m
    @[extern "Inlean.HashMap.Model.values"] def $(n "values") (m : @& Inlean.HashMap $κ $α) : Array $α :=
      Inlean.HashMap.Model.values m
    @[extern "Inlean.HashMap.Model.fold"] def $(n "fold") {β : Type} (f : @& (β → $κ → $α → β)) (init : β)
        (m : @& Inlean.HashMap $κ $α) : β := Inlean.HashMap.Model.fold f init m
    @[extern "Inlean.HashMap.Model.any"] def $(n "any") (m : @& Inlean.HashMap $κ $α) (p : @& ($κ → $α → Bool)) : Bool :=
      Inlean.HashMap.Model.any m p
    @[extern "Inlean.HashMap.Model.all"] def $(n "all") (m : @& Inlean.HashMap $κ $α) (p : @& ($κ → $α → Bool)) : Bool :=
      Inlean.HashMap.Model.all m p
    @[extern "Inlean.HashMap.Model.filter"] def $(n "filter") (m : Inlean.HashMap $κ $α) (p : @& ($κ → $α → Bool)) :
        Inlean.HashMap $κ $α := Inlean.HashMap.Model.filter m p
    instance $(n "ops"):ident : Inlean.HashMap.Ops $κ $α where
      empty := $(n "empty")
      insert := $(n "insert")
      erase := $(n "erase")
      get? := $(n "get?")
      getD := $(n "getD")
      contains := $(n "contains")
      size := $(n "size")
      toArray := $(n "toArray")
      keys := $(n "keys")
      values := $(n "values")
      fold := $(n "fold")
      any := $(n "any")
      all := $(n "all")
      filter := $(n "filter")
      empty_eq := rfl
      insert_eq := fun _ _ _ => rfl
      erase_eq := fun _ _ => rfl
      get?_eq := fun _ _ => rfl
      getD_eq := fun _ _ _ => rfl
      contains_eq := fun _ _ => rfl
      size_eq := fun _ => rfl
      toArray_eq := fun _ => rfl
      keys_eq := fun _ => rfl
      values_eq := fun _ => rfl
      fold_eq := fun _ _ _ => rfl
      any_eq := fun _ _ => rfl
      all_eq := fun _ _ => rfl
      filter_eq := fun _ _ => rfl)

open Lean in
def instantiateHashSet (κ : TSyntax `term) (n : String → Ident) : MacroM (TSyntax `command) :=
  `(@[extern "Inlean.HashSet.Model.empty"] def $(n "empty") : Inlean.HashSet $κ := Inlean.HashSet.Model.empty
    @[extern "Inlean.HashSet.Model.insert"] def $(n "insert") (s : Inlean.HashSet $κ) (k : $κ) : Inlean.HashSet $κ :=
      Inlean.HashSet.Model.insert s k
    @[extern "Inlean.HashSet.Model.erase"] def $(n "erase") (s : Inlean.HashSet $κ) (k : @& $κ) : Inlean.HashSet $κ :=
      Inlean.HashSet.Model.erase s k
    @[extern "Inlean.HashSet.Model.contains"] def $(n "contains") (s : @& Inlean.HashSet $κ) (k : @& $κ) : Bool :=
      Inlean.HashSet.Model.contains s k
    @[extern "Inlean.HashSet.Model.size"] def $(n "size") (s : @& Inlean.HashSet $κ) : Nat :=
      Inlean.HashSet.Model.size s
    @[extern "Inlean.HashSet.Model.toArray"] def $(n "toArray") (s : Inlean.HashSet $κ) : Array $κ :=
      Inlean.HashSet.Model.toArray s
    @[extern "Inlean.HashSet.Model.fold"] def $(n "fold") {β : Type} (f : @& (β → $κ → β)) (init : β)
        (s : @& Inlean.HashSet $κ) : β := Inlean.HashSet.Model.fold f init s
    @[extern "Inlean.HashSet.Model.any"] def $(n "any") (s : @& Inlean.HashSet $κ) (p : @& ($κ → Bool)) : Bool :=
      Inlean.HashSet.Model.any s p
    @[extern "Inlean.HashSet.Model.all"] def $(n "all") (s : @& Inlean.HashSet $κ) (p : @& ($κ → Bool)) : Bool :=
      Inlean.HashSet.Model.all s p
    @[extern "Inlean.HashSet.Model.filter"] def $(n "filter") (s : Inlean.HashSet $κ) (p : @& ($κ → Bool)) :
        Inlean.HashSet $κ := Inlean.HashSet.Model.filter s p
    instance $(n "ops"):ident : Inlean.HashSet.Ops $κ where
      empty := $(n "empty")
      insert := $(n "insert")
      erase := $(n "erase")
      contains := $(n "contains")
      size := $(n "size")
      toArray := $(n "toArray")
      fold := $(n "fold")
      any := $(n "any")
      all := $(n "all")
      filter := $(n "filter")
      empty_eq := rfl
      insert_eq := fun _ _ => rfl
      erase_eq := fun _ _ => rfl
      contains_eq := fun _ _ => rfl
      size_eq := fun _ => rfl
      toArray_eq := fun _ => rfl
      fold_eq := fun _ _ _ => rfl
      any_eq := fun _ _ => rfl
      all_eq := fun _ _ => rfl
      filter_eq := fun _ _ => rfl)

open Lean in
macro_rules
  | `(instantiate $collection:ident $types:term* $[as $holder:ident]?) => do
    let text := " ".intercalate (types.toList.map (written ·.raw))
    let takes (kind expected : String) : MacroM (TSyntax `command × TSyntax `term) :=
      Macro.throwErrorAt collection s!"`instantiate {kind}` takes {expected}"
    let name := collection.getId.eraseMacroScopes
    let other := s!"`instantiate` is for `Vec`, `VecDeque`, `HashMap` and `HashSet`, not `{name}`"
    -- The declarations, with the name of the collection and its type at these element types.
    let (commands, kind, type) ← match name, types with
      | `Vec, #[α] | `Inlean.Vec, #[α] =>
        pure (← instantiateVec α (instanceName "Vec" text), "Vec", ← `(Inlean.Vec $α))
      | `Vec, _ | `Inlean.Vec, _ =>
        let (c, t) ← takes "Vec" "one type, the type of an element"; pure (c, "", t)
      | `VecDeque, #[α] | `Inlean.VecDeque, #[α] =>
        pure (← instantiateVecDeque α (instanceName "VecDeque" text), "VecDeque", ← `(Inlean.VecDeque $α))
      | `VecDeque, _ | `Inlean.VecDeque, _ =>
        let (c, t) ← takes "VecDeque" "one type, the type of an element"; pure (c, "", t)
      | `HashMap, #[κ, α] | `Inlean.HashMap, #[κ, α] =>
        pure (← instantiateHashMap κ α (instanceName "HashMap" text), "HashMap", ← `(Inlean.HashMap $κ $α))
      | `HashMap, _ | `Inlean.HashMap, _ =>
        let (c, t) ← takes "HashMap" "two types, of a key and of a value"; pure (c, "", t)
      | `HashSet, #[κ] | `Inlean.HashSet, #[κ] =>
        pure (← instantiateHashSet κ (instanceName "HashSet" text), "HashSet", ← `(Inlean.HashSet $κ))
      | `HashSet, _ | `Inlean.HashSet, _ =>
        let (c, t) ← takes "HashSet" "one type, the type of an element"; pure (c, "", t)
      | _, _ => Macro.throwErrorAt collection other
    let some holder := holder | return commands
    unless holder.getId.eraseMacroScopes == `Arc do
      Macro.throwErrorAt holder s!"a collection is held `as Arc` or as itself, not as `{holder.getId.eraseMacroScopes}`"
    let mark ← `(def $(instanceName kind text "held") : Inlean.HeldIn $type := ⟨Inlean.Holder.arc⟩)
    return mkNullNode #[commands, mark]

end Inlean
