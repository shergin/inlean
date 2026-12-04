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

def ofList [BEq κ] [Hashable κ] [LawfulHashable κ] (entries : List (κ × α)) : Map κ α :=
  entries.foldl (fun m entry => m.insert entry.1 entry.2) empty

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

end Map

end Inlean
