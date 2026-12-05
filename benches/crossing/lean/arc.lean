import Inlean

/-
Collections held in an `Arc`. The functions are those of `crossing.lean` with the collection
types instantiated `as Arc`, which holds a type that way throughout a block; so they are a block
of their own, and `src/main.rs` sets each against its counterpart there.
-/

open Inlean

instantiate HashMap String UInt64 as Arc
instantiate Vec UInt64 as Arc
instantiate Vec (Vec UInt64)

-- Maps from `keys[i]` to `i`, built by inserting in order.
def arcBuildMap (keys : Array String) : HashMap String UInt64 :=
  keys.size.fold (fun i h m => m.insert keys[i] i.toUInt64) {}

@[export arc_map_strings_get] def arcMapStringsGet (n : Nat) (keys : Array String) : UInt64 :=
  let m := arcBuildMap keys
  n.fold (fun i _ acc => acc + m.getD keys[i % keys.size]! 0) (0 : UInt64)
@[export arc_map_strings_insert] def arcMapStringsInsert (keys : Array String) : UInt64 :=
  (arcBuildMap keys).size.toUInt64
@[export arc_map_strings_count] def arcMapStringsCount (n : Nat) (keys : Array String) : UInt64 :=
  let m := n.fold (fun i _ (m : HashMap String UInt64) =>
    let k := keys[i % keys.size]!
    m.insert k (m.getD k 0 + 1)) {}
  m.size.toUInt64 * (1000000 : UInt64) + m.getD keys[0]! 0
@[export arc_map_bump] def arcMapBump (n : Nat) (keys : Array String) (m : HashMap String UInt64) : HashMap String UInt64 :=
  n.fold (fun i _ m => let k := keys[i % keys.size]!; m.insert k (m.getD k 0 + 1)) m
@[export arc_map_bump_shared] def arcMapBumpShared (n : Nat) (keys : Array String) (m : HashMap String UInt64) : HashMap String UInt64 :=
  let sum := n.fold (fun i _ acc =>
    let k := keys[i % keys.size]!
    acc + (m.insert k (m.getD k 0 + acc)).getD k 0) (0 : UInt64)
  m.insert "sum" sum

@[export arc_vec_push_sum] def arcVecPushSum (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let v := n.fold (fun i _ (v : Vec UInt64) => v.push (seed + i.toUInt64)) {}
  let mut sum : UInt64 := 0
  for h : i in [0:v.size] do sum := sum + v[i]
  return sum

@[export arc_same_hash_map] def arcSameHashMap (m : HashMap String UInt64) : HashMap String UInt64 := m

-- `n` reads of one number out of a row of `rows`, rows and numbers in turn.
@[export arc_rows_read] def arcRowsRead (n : Nat) (rows : Vec (Vec UInt64)) : UInt64 :=
  n.fold (fun i _ acc => acc + (rows.getD (i % 64) {}).getD (i % 1024) 0) (0 : UInt64)

-- A map and a changed copy of it.
@[export arc_map_and_changed] def arcMapAndChanged (m : HashMap String UInt64) (k : String) (v : UInt64) :
    HashMap String UInt64 × HashMap String UInt64 :=
  (m, m.insert k v)
