import Inlean
/-
Declarations bound to Rust functions of this crate that take an `Inlean.HashMap` or an
`Inlean.HashSet` and return it changed, checked by `tests/tables.rs`. The model is Lean code over
the collection's operations, so it is compiled as well, and exported as `<name>_model`.

A model says of a map what it holds and what the order of its listing depends on: the map it was
made from and each change. So the Rust function makes the same changes, in the same order, to the
map it is given. A new map is made from the empty map that Lean passes, `{}`.
-/

open Inlean

instantiate HashMap String UInt64
instantiate HashSet UInt64

def insertAllModel (m : HashMap String UInt64) (entries : Array (String × UInt64)) : HashMap String UInt64 :=
  entries.foldl (fun m e => m.insert e.1 e.2) m
@[extern "insert_all"] def insertAll (m : HashMap String UInt64) (entries : @& Array (String × UInt64)) :
    HashMap String UInt64 := insertAllModel m entries

def addAllModel (s : HashSet UInt64) (keys : Array UInt64) : HashSet UInt64 := keys.foldl (·.insert ·) s
@[extern "add_all"] def addAll (s : HashSet UInt64) (keys : @& Array UInt64) : HashSet UInt64 := addAllModel s keys

/-! To a map that comes from Rust. -/

@[export insert_all] def insertAllRun (m : HashMap String UInt64) (entries : Array (String × UInt64)) :
    HashMap String UInt64 := insertAll m entries
@[export insert_all_model] def insertAllOf (m : HashMap String UInt64) (entries : Array (String × UInt64)) :
    HashMap String UInt64 := insertAllModel m entries
@[export add_all] def addAllRun (s : HashSet UInt64) (keys : Array UInt64) : HashSet UInt64 := addAll s keys
@[export add_all_model] def addAllOf (s : HashSet UInt64) (keys : Array UInt64) : HashSet UInt64 := addAllModel s keys

/-! To a new map. -/

@[export made] def made (entries : Array (String × UInt64)) : HashMap String UInt64 := insertAll {} entries
@[export made_model] def madeModel (entries : Array (String × UInt64)) : HashMap String UInt64 :=
  insertAllModel {} entries
@[export set_made] def setMade (keys : Array UInt64) : HashSet UInt64 := addAll {} keys
@[export set_made_model] def setMadeModel (keys : Array UInt64) : HashSet UInt64 := addAllModel {} keys

/-! What is proved of listings, in one computation. -/

/-- `first`, then without the keys `gone`, then with `entries`: by Rust and by the model. -/
@[export same_listing] def sameListing (first : Array (String × UInt64)) (gone : Array String)
    (entries : Array (String × UInt64)) : Bool :=
  (insertAll (gone.foldl (·.erase ·) (insertAll {} first)) entries).keys ==
    (insertAllModel (gone.foldl (·.erase ·) (insertAllModel {} first)) entries).keys
@[export same_set_listing] def sameSetListing (s : HashSet UInt64) (keys : Array UInt64) : Bool :=
  (addAll s keys).toArray == (addAllModel s keys).toArray && (addAll {} keys).toArray == (addAll {} keys).toArray

theorem sameListing_true (first : Array (String × UInt64)) (gone : Array String) (entries : Array (String × UInt64)) :
    sameListing first gone entries = true := by simp [sameListing, insertAll]
theorem sameSetListing_true (s : HashSet UInt64) (keys : Array UInt64) : sameSetListing s keys = true := by
  simp [sameSetListing, addAll]
