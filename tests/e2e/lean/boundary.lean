import Std.Data.HashMap
import Std.Data.HashSet

/-
`List`, `ByteArray`, `FloatArray`, `Std.HashMap` and `Std.HashSet` at the boundary, and the
move semantics of strings and byte arrays, checked against Lean by `tests/boundary.rs`.
-/

open Std

-- Lists, where arrays were tested.

@[export bd_list_sum] def listSum (xs : List Nat) : Nat := xs.foldl (· + ·) 0
@[export bd_list_map] def listMap (xs : List String) : List String := xs.map (· ++ "!")
@[export bd_array_of_lists] def arrayOfLists (xss : Array (List Nat)) : Array (List Nat) :=
  xss.map (fun xs => xs.reverse ++ [xs.length])
@[export bd_list_of_arrays] def listOfArrays (xss : List (Array UInt8)) : List (Array UInt8) :=
  xss.map (fun xs => xs.push (xs.size.toUInt8)) |>.reverse
@[export bd_list_opt] def listOpt (xs : List (Option Int)) : Option (List Int) :=
  xs.foldr (fun o acc => match o, acc with | some x, some ys => some (x :: ys) | _, _ => none) (some [])
@[export bd_list_pairs] def listPairs (xs : List (String × UInt64)) : List (UInt64 × String) := xs.map (fun p => (p.2 * 3, p.1))

structure Polyline where
  name : String
  points : List (Int × Int)
  tags : Array (List String)

@[export bd_polyline] def polyline (p : Polyline) (dx : Int) : Polyline :=
  { p with points := p.points.map (fun q => (q.1 + dx, q.2 - dx)), tags := p.tags.push [p.name] }

inductive Chain (α : Type)
  | link (items : List α) (next : Option (Chain α))

def Chain.flatten {α : Type} : Chain α → List α
  | .link items none => items
  | .link items (some c) => items ++ c.flatten

@[export bd_chain] def chain (c : Chain Nat) (extra : List Nat) : Chain Nat × List Nat :=
  (.link extra (some c), c.flatten)

-- ByteArray and FloatArray.

@[export bd_bytes_ops]
def bytesOps (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray × Nat × UInt64 :=
  let b2 := if i < b.size then b.set! i v else b.push v
  (b2 ++ b, b2.foldl (fun acc x => acc + x.toNat) 0, hash b2)

@[export bd_bytes_get] def bytesGet (b : ByteArray) (i : Nat) : UInt8 := b.get! i

@[export bd_bytes_extract] def bytesExtract (b : ByteArray) (s e : Nat) : ByteArray := b.extract s e

@[export bd_bytes_copy]
def bytesCopy (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (destOff len : Nat) : ByteArray :=
  src.copySlice srcOff dest destOff len

@[export bd_bytes_cmp] def bytesCmp (a b : ByteArray) : Bool × Bool := (a == b, decide (a.toList < b.toList))

@[export bd_bytes_of_array] def bytesOfArray (xs : Array UInt8) : ByteArray × Array UInt8 := (⟨xs⟩, (ByteArray.mk xs).data.reverse)

@[export bd_floats_ops]
def floatsOps (f : FloatArray) (i : Nat) (v : Float) : FloatArray × Float :=
  let f2 := if i < f.size then f.set! i v else f.push v
  (f2, f2.foldl (· + ·) 0.0)

@[export bd_floats_get] def floatsGet (f : FloatArray) (i : Nat) : Float := f.get! i

-- Moves: an argument returned unchanged, and an array held twice.

@[export bd_same_bytes] def sameBytes (b : ByteArray) : ByteArray := b
@[export bd_same_string] def sameString (s : String) : String := s

structure Twice where
  first : ByteArray
  second : ByteArray
  text : String
  again : String

@[export bd_twice] def twice (b : ByteArray) (s : String) : Twice := ⟨b, b, s, s⟩
@[export bd_twice_changed] def twiceChanged (b : ByteArray) (s : String) : Twice := ⟨b, b.push 7, s, s.push 'x'⟩

-- Maps and sets at the boundary.

@[export bd_map_string] def mapString (m : HashMap String Nat) (k : String) : HashMap String Nat × Nat × Option Nat :=
  (m.insert k (m.getD k 0 + 1), m.size, m.get? k)
@[export bd_map_nat] def mapNat (m : HashMap Nat (Array Int)) : Nat × HashMap Nat (Array Int) :=
  (m.fold (fun acc k v => acc + k + v.size) 0, m.filter (fun k _ => k % 2 == 0))
@[export bd_map_int] def mapInt (m : HashMap Int (Option String)) : HashMap Int (Option String) :=
  m.fold (fun acc k v => acc.insert (-k) (v.map (· ++ "?"))) {}
@[export bd_map_u64] def mapU64 (keys : Array UInt64) : HashMap UInt64 Polyline :=
  keys.foldl (fun m k => m.insert k { name := toString k, points := [(k.toNat, -(k.toNat : Int))], tags := #[] }) {}
@[export bd_map_digest] def mapDigest (m : HashMap String Nat) : String :=
  ",".intercalate ((m.toList.map (fun p => p.1 ++ "=" ++ toString p.2)).mergeSort (· ≤ ·))
@[export bd_set] def setOps (s : HashSet String) (t : HashSet Nat) : HashSet String × Nat × Bool :=
  (s.insert "new", t.fold (· + ·) 0, s.contains "")
@[export bd_map_empty] def mapEmpty (n : Nat) : HashMap String Nat × HashSet Int := ({}, if n == 0 then {} else {(n : Int)})

structure Registry where
  owner : String
  scores : HashMap String Int
  seen : HashSet UInt64

@[export bd_registry] def registry (r : Registry) (who : String) (score : Int) : Registry :=
  { r with scores := r.scores.insert who score, seen := r.seen.insert who.length.toUInt64 }
@[export bd_maps_nested] def mapsNested (ms : Array (HashMap Nat String)) (o : Option (HashSet String)) : Array Nat × Nat :=
  (ms.map (·.size), match o with | some s => s.size | none => 0)

@[export bd_floats_eq] def floatsEq (a b : FloatArray) : Bool := a == b
@[export bd_bytes_eq] def bytesEq (a b : ByteArray) : Bool := a == b
