import Std.Data.HashMap
import Std.Data.HashSet
/-
Declarations bound to Rust functions of this crate that take a `Std.HashMap` or a `Std.HashSet`,
checked by `tests/maps.rs`. Such a value goes to Rust and does not come back: a bound declaration
cannot return one. Rust's map lists its entries in an order of its own, so what each function
returns is the same for every order. As in `foreign.lean`, the export `x` runs the Rust function
and `x_model` the model.
-/

structure Page where
  entries : Std.HashMap Nat String
  wanted : Std.HashSet Nat

def textLengthModel (m : Std.HashMap Nat String) : Nat := m.fold (fun n _ s => n + s.length) 0
@[extern "text_length"] def textLength (m : @& Std.HashMap Nat String) : Nat := textLengthModel m

def sortedKeysModel (m : Std.HashMap Nat String) : Array Nat := (m.toList.map (·.1)).mergeSort.toArray
@[extern "sorted_keys"] def sortedKeys (m : Std.HashMap Nat String) : Array Nat := sortedKeysModel m

def allInModel (p : Page) : Bool := p.wanted.toList.all p.entries.contains
@[extern "all_in"] def allIn (p : @& Page) : Bool := allInModel p

def sortedEntriesModel (m : Std.HashMap Nat String) : Array (Nat × String) :=
  (m.toList.mergeSort fun a b => a.1 ≤ b.1).toArray
@[extern "sorted_entries"] def sortedEntries (m : Std.HashMap Nat String) : Array (Nat × String) :=
  sortedEntriesModel m

@[export text_length] def textLengthRun (m : Std.HashMap Nat String) : Nat := textLength m
@[export text_length_model] def textLengthOf (m : Std.HashMap Nat String) : Nat := textLengthModel m
@[export sorted_keys] def sortedKeysRun (m : Std.HashMap Nat String) : Array Nat := sortedKeys m
@[export sorted_keys_model] def sortedKeysOf (m : Std.HashMap Nat String) : Array Nat := sortedKeysModel m
@[export all_in] def allInRun (p : Page) : Bool := allIn p
@[export all_in_model] def allInOf (p : Page) : Bool := allInModel p
@[export sorted_entries] def sortedEntriesRun (m : Std.HashMap Nat String) : Array (Nat × String) := sortedEntries m
@[export sorted_entries_model] def sortedEntriesOf (m : Std.HashMap Nat String) : Array (Nat × String) :=
  sortedEntriesModel m

/-- A map used after it was lent, and one that Lean changed before it is given up. -/
@[export longer_by] def longerBy (m : Std.HashMap Nat String) (k : Nat) (s : String) : Nat :=
  let before := textLength m
  textLength (m.insert k s) - before

/-- A map built in Lean from what a Rust function returns. Whatever order the Rust map has, the
array is one value, and so is the map. -/
def rebuilt (m : Std.HashMap Nat String) : Std.HashMap Nat String := Std.HashMap.ofList (sortedEntries m).toList
@[export rebuilt_same] def rebuiltSame (m : Std.HashMap Nat String) : Bool :=
  (rebuilt m).toList.map (·.1) == (rebuilt m).toList.map (·.1) &&
    (rebuilt m).toList.map (·.1) == (Std.HashMap.ofList (sortedEntriesModel m).toList).toList.map (·.1)

theorem rebuiltSame_true (m : Std.HashMap Nat String) : rebuiltSame m = true := by
  simp [rebuiltSame, rebuilt, sortedEntries]
