import Std.Data.HashMap
import Std.Data.HashSet

/-
Generated types as keys of maps and sets at the boundary, checked against Lean by
`tests/keys.rs`.
-/

open Std

structure Coord where
  x : Int32
  y : Int32
  label : String
  deriving Hashable, BEq

inductive Dir | north | east | south | west
  deriving Hashable, BEq

inductive Cell
  | empty
  | wall (height : UInt8)
  | item (name : String) (count : Nat)
  deriving Hashable, BEq

structure Tagged (α : Type) where
  tag : α
  id : UInt64
  deriving Hashable, BEq

def Coord.show (c : Coord) : String := s!"{c.x}/{c.y}/{c.label}"
def Dir.show : Dir → String | .north => "North" | .east => "East" | .south => "South" | .west => "West"
def Cell.show : Cell → String
  | .empty => "Empty"
  | .wall h => s!"Wall {h}"
  | .item n c => s!"Item {n} {c}"

def sortedShow (xs : List String) : String := "{" ++ ",".intercalate (xs.mergeSort (· ≤ ·)) ++ "}"

/-- Every entry of a map keyed by a structure, read in Lean. -/
@[export ky_coords_digest]
def coordsDigest (m : HashMap Coord Nat) : String :=
  sortedShow (m.toList.map (fun p => p.1.show ++ "=" ++ toString p.2))

/-- A map keyed by a structure, built in Lean. -/
@[export ky_coords_build]
def coordsBuild (n : Nat) : HashMap Coord Nat :=
  (List.range n).foldl (fun m i => m.insert ⟨Int32.ofNat i - 50, -(Int32.ofNat (i * 7 % 13)), "c" ++ toString (i % 9)⟩ (i * i)) {}

@[export ky_dirs]
def dirs (m : HashMap Dir (Array Cell)) (d : Dir) : HashMap Dir (Array Cell) × String :=
  (m.insert d (m.getD d #[] |>.push .empty),
   sortedShow (m.toList.map (fun p => p.1.show ++ "=" ++ ",".intercalate (p.2.toList.map Cell.show))))

@[export ky_cells]
def cells (s : HashSet Cell) (extra : Cell) : HashSet Cell × String × Bool :=
  (s.insert extra, sortedShow (s.toList.map Cell.show), s.contains .empty)

@[export ky_tagged]
def tagged (m : HashMap (Tagged String) (Tagged Nat)) : HashMap (Tagged Nat) String × String :=
  (m.fold (fun acc k v => acc.insert v (k.tag ++ "#" ++ toString k.id)) {},
   sortedShow (m.toList.map (fun p => p.1.tag ++ ":" ++ toString p.1.id ++ "=" ++ toString p.2.tag ++ ":" ++ toString p.2.id)))
