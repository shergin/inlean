import Std.Data.HashMap

/-
Identity functions, one per type, so that a call measures a value crossing into Lean and back
out. Used by `src/main.rs`.
-/

structure UserId where
  raw : UInt64

structure Record where
  first : String
  second : String
  count : UInt32

structure Amount where
  bits : BitVec 256

structure Name where
  text : String

opaque Label : Type
opaque Node : Type
opaque Blob : Type

@[export same_u64] def sameU64 (x : UInt64) : UInt64 := x
@[export same_user_id] def sameUserId (x : UserId) : UserId := x
@[export same_string] def sameString (s : String) : String := s
@[export same_strings] def sameStrings (xs : Array String) : Array String := xs
@[export same_record] def sameRecord (r : Record) : Record := r
@[export same_option] def sameOption (o : Option String) : Option String := o
@[export same_bytes] def sameBytes (b : ByteArray) : ByteArray := b
@[export same_bitvec] def sameBitVec (x : BitVec 256) : BitVec 256 := x
@[export same_amount] def sameAmount (x : Amount) : Amount := x
@[export same_name] def sameName (x : Name) : Name := x
@[export same_nat] def sameNat (n : Nat) : Nat := n
@[export same_list] def sameList (xs : List Nat) : List Nat := xs
@[export same_map] def sameMap (m : Std.HashMap String Nat) : Std.HashMap String Nat := m
@[export same_label] def sameLabel (x : Label) : Label := x
@[export same_node] def sameNode (x : Node) : Node := x
@[export same_blob] def sameBlob (x : Blob) : Blob := x
