/-
The Lean library of inlean: types whose operations run on Rust's own data structures.

A block uses it with `import Inlean`. Each type here is defined by a small model in plain
Lean, which is what proofs are about, and its operations are marked `@[extern]`, so compiled
code runs the Rust implementation in inlean's runtime instead. That the implementation agrees
with the model is trusted, in the way Lean trusts its runtime's `Array` to agree with `List`;
inlean's tests check it against this file.
-/

namespace Inlean

/-!
The model of a map: its entries in insertion order. The functions below say what each
operation does, and are what a proof about a map unfolds to.
-/
namespace Map.Model

variable {κ α : Type}

/-- Binds `k` to `v`: replaces the first entry whose key equals `k`, or adds one at the end. -/
def insert [BEq κ] : List (κ × α) → κ → α → List (κ × α)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' == k then (k, v) :: rest else (k', v') :: insert rest k v

/-- The value of the first entry whose key equals `k`. -/
def get? [BEq κ] (entries : List (κ × α)) (k : κ) : Option α :=
  (entries.find? (·.1 == k)).map (·.2)

/-- Removes the entries whose key equals `k`. -/
def erase [BEq κ] (entries : List (κ × α)) (k : κ) : List (κ × α) :=
  entries.filter (fun entry => !(entry.1 == k))

/-- Keeps the entries that satisfy `p`. -/
def filter (p : κ → α → Bool) (entries : List (κ × α)) : List (κ × α) :=
  entries.filter (fun entry => p entry.1 entry.2)

/-- Replaces every value by `f` of its key and itself. -/
def mapValues {β : Type} (f : κ → α → β) (entries : List (κ × α)) : List (κ × β) :=
  entries.map (fun entry => (entry.1, f entry.1 entry.2))

theorem get?_nil [BEq κ] (k : κ) : get? ([] : List (κ × α)) k = none := rfl

theorem get?_insert_self [BEq κ] [ReflBEq κ] (entries : List (κ × α)) (k : κ) (v : α) :
    get? (insert entries k v) k = some v := by
  induction entries with
  | nil => simp [insert, get?]
  | cons entry rest ih =>
    obtain ⟨k', v'⟩ := entry
    by_cases h : k' == k
    · simp [insert, get?, h]
    · simp [insert, get?, h] at ih ⊢
      exact ih

theorem get?_insert_of_ne [BEq κ] [LawfulBEq κ] (entries : List (κ × α)) {k k' : κ} (v : α)
    (h : k ≠ k') : get? (insert entries k v) k' = get? entries k' := by
  induction entries with
  | nil => simp [insert, get?, h]
  | cons entry rest ih =>
    obtain ⟨k'', v''⟩ := entry
    by_cases hk : k'' = k
    · subst hk; simp [insert, get?, h]
    · by_cases hk' : k'' = k'
      · subst hk'; simp [insert, get?, hk]
      · simp [insert, get?, hk, hk'] at ih ⊢
        exact ih

theorem get?_erase_self [BEq κ] [ReflBEq κ] (entries : List (κ × α)) (k : κ) :
    get? (erase entries k) k = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k', v'⟩ := entry
    by_cases h : k' == k <;> simp [erase, get?, h] at ih ⊢ <;> try exact ih

theorem get?_erase_of_ne [BEq κ] [LawfulBEq κ] (entries : List (κ × α)) {k k' : κ}
    (h : k ≠ k') : get? (erase entries k) k' = get? entries k' := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k'', v''⟩ := entry
    by_cases hk : k'' = k
    · subst hk; simp [erase, get?, h] at ih ⊢
      exact ih
    · by_cases hk' : k'' = k'
      · subst hk'; simp [erase, get?, hk]
      · simp [erase, get?, hk, hk'] at ih ⊢
        exact ih

end Map.Model

/--
A hash map kept in Rust's `HashMap`.

Entries are listed in the order their keys were first inserted. The key type needs a hash
that agrees with its equality (`LawfulHashable`), which is what lets a hash table stand in
for the list of the model.
-/
structure Map (κ : Type) (α : Type) where
  private ofEntries ::
  private entries : List (κ × α)

namespace Map

variable {κ α : Type}

/-- The entries in insertion order. -/
@[extern "inlean_map_to_list"]
def toList (m : @& Map κ α) : List (κ × α) := m.entries

@[extern "inlean_map_empty"]
def empty : Map κ α := ⟨[]⟩

instance : EmptyCollection (Map κ α) := ⟨empty⟩
instance : Inhabited (Map κ α) := ⟨empty⟩

/-- Binds `k` to `v`, replacing an entry with an equal key. -/
@[extern "inlean_map_insert"]
def insert [@& BEq κ] [@& Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) (v : α) : Map κ α :=
  ⟨Model.insert m.entries k v⟩

/-- The value bound to `k`. -/
@[extern "inlean_map_get_opt"]
def get? [@& BEq κ] [@& Hashable κ] [LawfulHashable κ] (m : @& Map κ α) (k : @& κ) : Option α :=
  Model.get? m.entries k

/-- Removes the entry for `k`. -/
@[extern "inlean_map_erase"]
def erase [@& BEq κ] [@& Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : @& κ) : Map κ α :=
  ⟨Model.erase m.entries k⟩

/-- The number of entries. -/
@[extern "inlean_map_size"]
def size (m : @& Map κ α) : Nat := m.entries.length

/-- Keeps the entries that satisfy `p`, in their order. -/
@[extern "inlean_map_filter"]
def filter (p : @& (κ → α → Bool)) (m : Map κ α) : Map κ α :=
  ⟨Model.filter p m.entries⟩

/-- Replaces every value by `f` of its key and itself. Keys and their order stay. -/
@[extern "inlean_map_map_values"]
def mapValues {β : Type} (f : @& (κ → α → β)) (m : @& Map κ α) : Map κ β :=
  ⟨Model.mapValues f m.entries⟩

def isEmpty (m : Map κ α) : Bool := m.size == 0

def getD [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) (default : α) : α :=
  (m.get? k).getD default

def contains [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) : Bool :=
  (m.get? k).isSome

def toArray (m : Map κ α) : Array (κ × α) := m.toList.toArray

def keys (m : Map κ α) : List κ := m.toList.map (·.1)

def values (m : Map κ α) : List α := m.toList.map (·.2)

/-- Folds over the entries in insertion order. -/
def fold {β : Type} (f : β → κ → α → β) (init : β) (m : Map κ α) : β :=
  m.toList.foldl (fun acc entry => f acc entry.1 entry.2) init

/-- Binds every key of `entries` to its value, in order. -/
def insertMany [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (entries : List (κ × α)) : Map κ α :=
  entries.foldl (fun m entry => m.insert entry.1 entry.2) m

/-- Applies `f` to the value bound to `k`, if there is one. -/
def modify [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) (f : α → α) : Map κ α :=
  match m.get? k with
  | some v => m.insert k (f v)
  | none => m

/-- Sets, changes or removes the binding of `k`: `f` gets the current value, if any, and returns the new one. -/
def alter [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) (f : Option α → Option α) : Map κ α :=
  match f (m.get? k) with
  | some v => m.insert k v
  | none => m.erase k

def ofList [BEq κ] [Hashable κ] [LawfulHashable κ] (entries : List (κ × α)) : Map κ α :=
  insertMany empty entries

def ofArray [BEq κ] [Hashable κ] [LawfulHashable κ] (entries : Array (κ × α)) : Map κ α :=
  entries.foldl (fun m entry => m.insert entry.1 entry.2) empty

/-! What each operation does to the entries. Each holds by definition. -/

@[simp] theorem toList_empty : (empty : Map κ α).toList = [] := rfl

@[simp] theorem toList_insert [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) (v : α) :
    (m.insert k v).toList = Model.insert m.toList k v := rfl

@[simp] theorem toList_erase [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) :
    (m.erase k).toList = Model.erase m.toList k := rfl

theorem get?_eq [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) :
    m.get? k = Model.get? m.toList k := rfl

theorem size_eq (m : Map κ α) : m.size = m.toList.length := rfl

@[simp] theorem toList_emptyc : (∅ : Map κ α).toList = [] := rfl

@[simp] theorem toList_filter (p : κ → α → Bool) (m : Map κ α) :
    (m.filter p).toList = Model.filter p m.toList := rfl

@[simp] theorem toList_mapValues {β : Type} (f : κ → α → β) (m : Map κ α) :
    (m.mapValues f).toList = Model.mapValues f m.toList := rfl

theorem getD_eq [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) (d : α) :
    m.getD k d = (m.get? k).getD d := rfl

theorem contains_eq [BEq κ] [Hashable κ] [LawfulHashable κ] (m : Map κ α) (k : κ) :
    m.contains k = (m.get? k).isSome := rfl

/-! Looking a key up after a change. -/

@[simp] theorem get?_empty [BEq κ] [Hashable κ] [LawfulHashable κ] (k : κ) :
    (∅ : Map κ α).get? k = none := rfl

@[simp] theorem get?_insert_self [BEq κ] [ReflBEq κ] [Hashable κ] [LawfulHashable κ]
    (m : Map κ α) (k : κ) (v : α) : (m.insert k v).get? k = some v :=
  Model.get?_insert_self _ _ _

theorem get?_insert_of_ne [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]
    (m : Map κ α) {k k' : κ} (v : α) (h : k ≠ k') : (m.insert k v).get? k' = m.get? k' :=
  Model.get?_insert_of_ne _ _ h

theorem get?_insert [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]
    (m : Map κ α) (k k' : κ) (v : α) :
    (m.insert k v).get? k' = if k == k' then some v else m.get? k' := by
  by_cases h : k = k'
  · subst h; simp
  · simp [h, get?_insert_of_ne m v h]

@[simp] theorem get?_erase_self [BEq κ] [ReflBEq κ] [Hashable κ] [LawfulHashable κ]
    (m : Map κ α) (k : κ) : (m.erase k).get? k = none :=
  Model.get?_erase_self _ _

theorem get?_erase_of_ne [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]
    (m : Map κ α) {k k' : κ} (h : k ≠ k') : (m.erase k).get? k' = m.get? k' :=
  Model.get?_erase_of_ne _ h

theorem get?_erase [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]
    (m : Map κ α) (k k' : κ) :
    (m.erase k).get? k' = if k == k' then none else m.get? k' := by
  by_cases h : k = k'
  · subst h; simp
  · simp [h, get?_erase_of_ne m h]

end Map

/--
An unsigned integer of `w` bits whose operations run as native code.

The value is a `BitVec w`, and every operation is defined by the `BitVec` operation of the
same meaning, which is what proofs are about: `toBitVec_add` and its like hold by `rfl`, so
`BitVec` lemmas and tactics apply. Compiled code runs inlean's implementation instead, which
works on the limbs directly where `BitVec` computes on unbounded naturals and then divides.
-/
structure UInt (w : Nat) where
  ofBitVec ::
  toBitVec : BitVec w
  deriving DecidableEq

abbrev UInt128 := UInt 128
abbrev UInt256 := UInt 256
abbrev UInt512 := UInt 512

namespace UInt

variable {w : Nat}

/-- The number the integer stands for. -/
def toNat (a : UInt w) : Nat := a.toBitVec.toNat

/-- `n` modulo `2 ^ w`. -/
@[extern "inlean_uint_of_nat"]
def ofNat (w : @& Nat) (n : @& Nat) : UInt w := ⟨BitVec.ofNat w n⟩

/-- Addition modulo `2 ^ w`. -/
@[extern "inlean_uint_add"]
protected def add {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec + b.toBitVec⟩

/-- Subtraction modulo `2 ^ w`. -/
@[extern "inlean_uint_sub"]
protected def sub {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec - b.toBitVec⟩

/-- Multiplication modulo `2 ^ w`. -/
@[extern "inlean_uint_mul"]
protected def mul {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec * b.toBitVec⟩

/-- Division rounding down; zero when the divisor is zero. -/
@[extern "inlean_uint_div"]
protected def div {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec / b.toBitVec⟩

/-- Remainder; the dividend when the divisor is zero. -/
@[extern "inlean_uint_mod"]
protected def mod {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec % b.toBitVec⟩

@[extern "inlean_uint_land"]
protected def land {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec &&& b.toBitVec⟩

@[extern "inlean_uint_lor"]
protected def lor {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec ||| b.toBitVec⟩

@[extern "inlean_uint_xor"]
protected def xor {w : @& Nat} (a b : @& UInt w) : UInt w := ⟨a.toBitVec ^^^ b.toBitVec⟩

/-- Every bit flipped. -/
@[extern "inlean_uint_complement"]
protected def complement {w : @& Nat} (a : @& UInt w) : UInt w := ⟨~~~a.toBitVec⟩

/-- `2 ^ w - a`, and zero for zero. -/
@[extern "inlean_uint_neg"]
protected def neg {w : @& Nat} (a : @& UInt w) : UInt w := ⟨-a.toBitVec⟩

/-- Shifts left by `n` bits; the bits that leave the width are lost. -/
@[extern "inlean_uint_shift_left"]
protected def shiftLeft {w : @& Nat} (a : @& UInt w) (n : @& Nat) : UInt w := ⟨a.toBitVec <<< n⟩

/-- Shifts right by `n` bits. -/
@[extern "inlean_uint_shift_right"]
protected def shiftRight {w : @& Nat} (a : @& UInt w) (n : @& Nat) : UInt w := ⟨a.toBitVec >>> n⟩

/-- The same number at width `v`, modulo `2 ^ v`. -/
@[extern "inlean_uint_resize"]
def resize {w : @& Nat} (a : @& UInt w) (v : @& Nat) : UInt v := ⟨a.toBitVec.setWidth v⟩

/-- Whether `a + b` as natural numbers does not fit `w` bits. -/
@[extern "inlean_uint_add_overflow"]
def addOverflow {w : @& Nat} (a b : @& UInt w) : Bool := decide (2 ^ w ≤ a.toNat + b.toNat)

/-- Whether `a * b` as natural numbers does not fit `w` bits. -/
@[extern "inlean_uint_mul_overflow"]
def mulOverflow {w : @& Nat} (a b : @& UInt w) : Bool := decide (2 ^ w ≤ a.toNat * b.toNat)

/--
`a * b / c` with the product computed in full: none when `c` is zero or the quotient does
not fit `w` bits.
-/
@[extern "inlean_uint_mul_div"]
def mulDiv {w : @& Nat} (a b c : @& UInt w) : Option (UInt w) :=
  if c.toNat = 0 ∨ 2 ^ w ≤ a.toNat * b.toNat / c.toNat then none
  else some (ofNat w (a.toNat * b.toNat / c.toNat))

instance : OfNat (UInt w) n := ⟨ofNat w n⟩
instance : Inhabited (UInt w) := ⟨ofNat w 0⟩
instance : Add (UInt w) := ⟨UInt.add⟩
instance : Sub (UInt w) := ⟨UInt.sub⟩
instance : Mul (UInt w) := ⟨UInt.mul⟩
instance : Div (UInt w) := ⟨UInt.div⟩
instance : Mod (UInt w) := ⟨UInt.mod⟩
instance : AndOp (UInt w) := ⟨UInt.land⟩
instance : OrOp (UInt w) := ⟨UInt.lor⟩
instance : XorOp (UInt w) := ⟨UInt.xor⟩
instance : Complement (UInt w) := ⟨UInt.complement⟩
instance : Neg (UInt w) := ⟨UInt.neg⟩
instance : HShiftLeft (UInt w) Nat (UInt w) := ⟨UInt.shiftLeft⟩
instance : HShiftRight (UInt w) Nat (UInt w) := ⟨UInt.shiftRight⟩
instance : LT (UInt w) := ⟨fun a b => a.toNat < b.toNat⟩
instance : LE (UInt w) := ⟨fun a b => a.toNat ≤ b.toNat⟩
instance (a b : UInt w) : Decidable (a < b) := inferInstanceAs (Decidable (a.toNat < b.toNat))
instance (a b : UInt w) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
instance : Ord (UInt w) := ⟨fun a b => compare a.toNat b.toNat⟩
instance : Max (UInt w) := maxOfLe
instance : Min (UInt w) := minOfLe
instance : Hashable (UInt w) := ⟨fun a => hash a.toNat⟩
instance : ToString (UInt w) := ⟨fun a => toString a.toNat⟩
instance : Repr (UInt w) := ⟨fun a _ => repr a.toNat⟩

/-- `a + b`, or none when it does not fit `w` bits. -/
@[extern "inlean_uint_checked_add"]
def checkedAdd {w : @& Nat} (a b : @& UInt w) : Option (UInt w) := if a.addOverflow b then none else some (a + b)

/-- `a - b`, or none when `b` is the larger. -/
@[extern "inlean_uint_checked_sub"]
def checkedSub {w : @& Nat} (a b : @& UInt w) : Option (UInt w) := if a < b then none else some (a - b)

/-- `a * b`, or none when it does not fit `w` bits. -/
@[extern "inlean_uint_checked_mul"]
def checkedMul {w : @& Nat} (a b : @& UInt w) : Option (UInt w) := if a.mulOverflow b then none else some (a * b)

/-- `a / b`, or none when `b` is zero. -/
@[extern "inlean_uint_checked_div"]
def checkedDiv {w : @& Nat} (a b : @& UInt w) : Option (UInt w) := if b.toNat = 0 then none else some (a / b)

@[ext] theorem ext {a b : UInt w} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b; simp_all

theorem toNat_lt (a : UInt w) : a.toNat < 2 ^ w := a.toBitVec.isLt

theorem eq_of_toNat_eq {a b : UInt w} (h : a.toNat = b.toNat) : a = b :=
  ext (BitVec.eq_of_toNat_eq h)

@[simp] theorem toBitVec_ofNat (n : Nat) : (ofNat w n).toBitVec = BitVec.ofNat w n := rfl
@[simp] theorem toBitVec_add (a b : UInt w) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
@[simp] theorem toBitVec_sub (a b : UInt w) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
@[simp] theorem toBitVec_mul (a b : UInt w) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl
@[simp] theorem toBitVec_div (a b : UInt w) : (a / b).toBitVec = a.toBitVec / b.toBitVec := rfl
@[simp] theorem toBitVec_mod (a b : UInt w) : (a % b).toBitVec = a.toBitVec % b.toBitVec := rfl
@[simp] theorem toBitVec_and (a b : UInt w) : (a &&& b).toBitVec = a.toBitVec &&& b.toBitVec := rfl
@[simp] theorem toBitVec_or (a b : UInt w) : (a ||| b).toBitVec = a.toBitVec ||| b.toBitVec := rfl
@[simp] theorem toBitVec_xor (a b : UInt w) : (a ^^^ b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl
@[simp] theorem toBitVec_not (a : UInt w) : (~~~a).toBitVec = ~~~a.toBitVec := rfl
@[simp] theorem toBitVec_neg (a : UInt w) : (-a).toBitVec = -a.toBitVec := rfl
@[simp] theorem toBitVec_shiftLeft (a : UInt w) (n : Nat) : (a <<< n).toBitVec = a.toBitVec <<< n := rfl
@[simp] theorem toBitVec_shiftRight (a : UInt w) (n : Nat) : (a >>> n).toBitVec = a.toBitVec >>> n := rfl
@[simp] theorem toBitVec_resize (a : UInt w) (v : Nat) : (a.resize v).toBitVec = a.toBitVec.setWidth v := rfl

theorem toNat_ofNat (n : Nat) : (ofNat w n).toNat = n % 2 ^ w := BitVec.toNat_ofNat ..
theorem toNat_add (a b : UInt w) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ w := BitVec.toNat_add ..
theorem toNat_mul (a b : UInt w) : (a * b).toNat = a.toNat * b.toNat % 2 ^ w := BitVec.toNat_mul ..
theorem toNat_div (a b : UInt w) : (a / b).toNat = a.toNat / b.toNat := BitVec.toNat_udiv
theorem toNat_mod (a b : UInt w) : (a % b).toNat = a.toNat % b.toNat := BitVec.toNat_umod
theorem lt_iff_toNat_lt {a b : UInt w} : a < b ↔ a.toNat < b.toNat := Iff.rfl
theorem le_iff_toNat_le {a b : UInt w} : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

/-- A checked sum that exists is the sum of the numbers. -/
theorem toNat_of_checkedAdd {a b c : UInt w} (h : a.checkedAdd b = some c) :
    c.toNat = a.toNat + b.toNat := by
  by_cases hlt : a.toNat + b.toNat < 2 ^ w
  · have h : a + b = c := by simpa [checkedAdd, addOverflow, Nat.not_le.mpr hlt] using h
    subst h
    rw [toNat_add, Nat.mod_eq_of_lt hlt]
  · simp [checkedAdd, addOverflow, Nat.le_of_not_lt hlt] at h

/-- A checked product that exists is the product of the numbers. -/
theorem toNat_of_checkedMul {a b c : UInt w} (h : a.checkedMul b = some c) :
    c.toNat = a.toNat * b.toNat := by
  by_cases hlt : a.toNat * b.toNat < 2 ^ w
  · have h : a * b = c := by simpa [checkedMul, mulOverflow, Nat.not_le.mpr hlt] using h
    subst h
    rw [toNat_mul, Nat.mod_eq_of_lt hlt]
  · simp [checkedMul, mulOverflow, Nat.le_of_not_lt hlt] at h

/-- A checked difference that exists is the difference of the numbers. -/
theorem toNat_of_checkedSub {a b c : UInt w} (h : a.checkedSub b = some c) :
    c.toNat = a.toNat - b.toNat ∧ b.toNat ≤ a.toNat := by
  simp only [checkedSub] at h
  split at h
  · simp at h
  · rename_i hle
    simp at h
    subst h
    have hle : b.toNat ≤ a.toNat := Nat.le_of_not_lt hle
    exact ⟨BitVec.toNat_sub_of_le hle, hle⟩

/-- `mulDiv` that succeeds is the exact quotient of the full product. -/
theorem toNat_of_mulDiv {a b c d : UInt w} (h : a.mulDiv b c = some d) :
    d.toNat = a.toNat * b.toNat / c.toNat ∧ c.toNat ≠ 0 := by
  simp only [mulDiv] at h
  split at h
  · simp at h
  · rename_i hok
    simp at h
    subst h
    have hok := not_or.mp hok
    exact ⟨by rw [toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_not_le hok.2)], hok.1⟩

end UInt

end Inlean
