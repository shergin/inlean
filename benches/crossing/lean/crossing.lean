import Std.Data.HashMap
import Std.Data.HashSet
import Inlean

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

/-
The foreign level. Each `loop*` export runs a loop of `n` iterations inside one call, so that
`src/main.rs` reports the cost of one iteration: a call from Lean into a trusted Rust function,
against the same loop over a Lean definition that Lean compiles.
-/

-- The loop alone, for reference: `Nat.fold` counts down a `Nat`.
@[export loop_alone] def loopAlone (n : Nat) (x : UInt64) : UInt64 :=
  n.fold (fun _ _ acc => acc + 1) x

-- A step of a 64-bit mixer, in Rust and in Lean.
@[extern "mix"] def mix (x : UInt64) : UInt64 := (x ^^^ (x >>> 29)) * 0xbf58476d1ce4e5b9
def mixModel (x : UInt64) : UInt64 := (x ^^^ (x >>> 29)) * 0xbf58476d1ce4e5b9

@[export loop_mix_rust] def loopMixRust (n : Nat) (x : UInt64) : UInt64 :=
  n.fold (fun _ _ acc => mix acc) x
@[export loop_mix_lean] def loopMixLean (n : Nat) (x : UInt64) : UInt64 :=
  n.fold (fun _ _ acc => mixModel acc) x

-- `a * b / c` when it fits 64 bits: in Rust over `u128`, in Lean over `Nat`.
@[extern "mul_div"] def mulDiv (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))
def mulDivModel (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))

-- The rest of the step alone, for reference: a `BitVec 64` is a `Nat` to Lean.
@[export loop_bitvec_alone] def loopBitVecAlone (n : Nat) (x : BitVec 64) : BitVec 64 :=
  n.fold (fun _ _ acc => acc + 0x9e3779b97f4a7c15#64) x
@[export loop_mul_div_rust] def loopMulDivRust (n : Nat) (x : BitVec 64) : BitVec 64 :=
  n.fold (fun _ _ acc =>
    (mulDiv acc 0xf000000000000000#64 0xffffffffffffffc5#64).getD 0 + 0x9e3779b97f4a7c15#64) x
@[export loop_mul_div_lean] def loopMulDivLean (n : Nat) (x : BitVec 64) : BitVec 64 :=
  n.fold (fun _ _ acc =>
    (mulDivModel acc 0xf000000000000000#64 0xffffffffffffffc5#64).getD 0 + 0x9e3779b97f4a7c15#64) x

-- The length of a string in bytes, lent and given up.
@[extern "str_size_lent"] def strSizeLent (s : @& String) : UInt64 := s.utf8ByteSize.toUInt64
@[extern "str_size_owned"] def strSizeOwned (s : String) : UInt64 := s.utf8ByteSize.toUInt64

@[export loop_str_lent] def loopStrLent (n : Nat) (s : String) : UInt64 :=
  n.fold (fun _ _ acc => acc + strSizeLent s) 0
@[export loop_str_owned] def loopStrOwned (n : Nat) (s : String) : UInt64 :=
  n.fold (fun _ _ acc => acc + strSizeOwned s) 0
@[export loop_str_lean] def loopStrLean (n : Nat) (s : String) : UInt64 :=
  n.fold (fun _ _ acc => acc + s.utf8ByteSize.toUInt64) 0

-- The low 64 bits of a `Nat`, lent and given up.
@[extern "nat_low_lent"] def natLowLent (k : @& Nat) : UInt64 := k.toUInt64
@[extern "nat_low_owned"] def natLowOwned (k : Nat) : UInt64 := k.toUInt64

@[export loop_nat_lent] def loopNatLent (n : Nat) (k : Nat) : UInt64 :=
  n.fold (fun _ _ acc => acc + natLowLent k) 0
@[export loop_nat_owned] def loopNatOwned (n : Nat) (k : Nat) : UInt64 :=
  n.fold (fun _ _ acc => acc + natLowOwned k) 0
@[export loop_nat_lean] def loopNatLean (n : Nat) (k : Nat) : UInt64 :=
  n.fold (fun _ _ acc => acc + k.toUInt64) 0

-- A counter held as a Rust value (a foreign type), and the same structure compiled by Lean.
structure Counter where
  n : Nat

@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n

structure LeanCounter where
  n : Nat

def LeanCounter.incr (c : LeanCounter) : LeanCounter := ⟨c.n + 1⟩
def LeanCounter.value (c : LeanCounter) : Nat := c.n

@[export same_counter] def sameCounter (c : Counter) : Counter := c
@[export loop_counter_foreign] def loopCounterForeign (n : Nat) (c : Counter) : Nat :=
  (n.fold (fun _ _ acc => acc.incr) c).value
@[export loop_counter_lean] def loopCounterLean (n : Nat) (start : Nat) : Nat :=
  (n.fold (fun _ _ acc => acc.incr) (LeanCounter.mk start)).value

-- A vector of numbers held as a Rust value, updated by a trusted function that takes it by
-- value; and the same updates on a Lean array.
structure Bag where
  xs : Array UInt64

@[extern "bag_bump"] def Bag.bump (b : Bag) (i : UInt64) : Bag :=
  if b.xs.size = 0 then b else ⟨b.xs.modify (i.toNat % b.xs.size) (· + 1)⟩

@[export loop_bag] def loopBag (n : Nat) (b : Bag) : Bag :=
  n.fold (fun i _ acc => acc.bump i.toUInt64) b
@[export loop_array] def loopArray (n : Nat) (xs : Array UInt64) : Array UInt64 :=
  n.fold (fun i _ acc => acc.modify (i % acc.size) (· + 1)) xs

/-
Collections. `Inlean.Vec`, `VecDeque`, `HashMap` and `HashSet` are Rust's own, held by Lean as
they are: they cross without conversion, and their operations run Rust's code. Each is set
against what Lean code would use in its place: `Array`, `Std.HashMap`, `Std.HashSet`.
-/

open Inlean

instantiate HashMap String UInt64
instantiate HashMap UInt64 UInt64
instantiate HashSet UInt64
instantiate Vec String
instantiate Vec UInt64
instantiate VecDeque UInt64

@[export same_hash_map] def sameHashMap (m : HashMap String UInt64) : HashMap String UInt64 := m
@[export same_std_map_u64] def sameStdMapU64 (m : Std.HashMap String UInt64) : Std.HashMap String UInt64 := m
@[export same_vec_strings] def sameVecStrings (v : Vec String) : Vec String := v
@[export same_vec_u64] def sameVecU64 (v : Vec UInt64) : Vec UInt64 := v
@[export same_array_u64] def sameArrayU64 (xs : Array UInt64) : Array UInt64 := xs

-- Push `n` numbers, then add them up by index.
@[export vec_push_sum] def vecPushSum (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let v := n.fold (fun i _ (v : Vec UInt64) => v.push (seed + i.toUInt64)) {}
  let mut sum : UInt64 := 0
  for h : i in [0:v.size] do sum := sum + v[i]
  return sum
@[export array_push_sum] def arrayPushSum (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let xs := n.fold (fun i _ (xs : Array UInt64) => xs.push (seed + i.toUInt64)) #[]
  let mut sum : UInt64 := 0
  for h : i in [0:xs.size] do sum := sum + xs[i]
  return sum

-- Read `n` elements in turn and add up their lengths.
@[export vec_strings_get_d] def vecStringsGetD (n : Nat) (v : Vec String) : UInt64 :=
  let size := v.size
  n.fold (fun i _ acc => acc + (v.getD (i % size) "").utf8ByteSize.toUInt64) (0 : UInt64)
@[export array_strings_get_d] def arrayStringsGetD (n : Nat) (xs : Array String) : UInt64 :=
  let size := xs.size
  n.fold (fun i _ acc => acc + (xs.getD (i % size) "").utf8ByteSize.toUInt64) (0 : UInt64)

-- The loop over the keys alone, for reference.
@[export keys_alone] def keysAlone (n : Nat) (keys : Array String) : UInt64 :=
  n.fold (fun i _ acc => acc + keys[i % keys.size]!.utf8ByteSize.toUInt64) (0 : UInt64)

-- Maps from `keys[i]` to `i`, built by inserting in order.
def buildMap (keys : Array String) : HashMap String UInt64 :=
  keys.size.fold (fun i h m => m.insert keys[i] i.toUInt64) {}
def buildStd (keys : Array String) : Std.HashMap String UInt64 :=
  keys.size.fold (fun i h m => m.insert keys[i] i.toUInt64) {}
def buildMapU64 (keys : Array UInt64) : HashMap UInt64 UInt64 :=
  keys.size.fold (fun i h m => m.insert keys[i] i.toUInt64) {}
def buildStdU64 (keys : Array UInt64) : Std.HashMap UInt64 UInt64 :=
  keys.size.fold (fun i h m => m.insert keys[i] i.toUInt64) {}

-- `n` lookups of present keys, in turn, in a map built from `keys`.
@[export map_strings_get] def mapStringsGet (n : Nat) (keys : Array String) : UInt64 :=
  let m := buildMap keys
  n.fold (fun i _ acc => acc + m.getD keys[i % keys.size]! 0) (0 : UInt64)
@[export std_strings_get] def stdStringsGet (n : Nat) (keys : Array String) : UInt64 :=
  let m := buildStd keys
  n.fold (fun i _ acc => acc + m.getD keys[i % keys.size]! 0) (0 : UInt64)
@[export map_u64_get] def mapU64Get (n : Nat) (keys : Array UInt64) : UInt64 :=
  let m := buildMapU64 keys
  n.fold (fun i _ acc => acc + m.getD keys[i % keys.size]! 0) (0 : UInt64)
@[export std_u64_get] def stdU64Get (n : Nat) (keys : Array UInt64) : UInt64 :=
  let m := buildStdU64 keys
  n.fold (fun i _ acc => acc + m.getD keys[i % keys.size]! 0) (0 : UInt64)

-- One insertion of each key into a map that starts empty.
@[export map_strings_insert] def mapStringsInsert (keys : Array String) : UInt64 :=
  (buildMap keys).size.toUInt64
@[export std_strings_insert] def stdStringsInsert (keys : Array String) : UInt64 :=
  (buildStd keys).size.toUInt64
@[export map_u64_insert] def mapU64Insert (keys : Array UInt64) : UInt64 :=
  (buildMapU64 keys).size.toUInt64
@[export std_u64_insert] def stdU64Insert (keys : Array UInt64) : UInt64 :=
  (buildStdU64 keys).size.toUInt64

-- `n` counts of the keys in turn: a lookup and an insertion each.
@[export map_strings_count] def mapStringsCount (n : Nat) (keys : Array String) : UInt64 :=
  let m := n.fold (fun i _ (m : HashMap String UInt64) =>
    let k := keys[i % keys.size]!
    m.insert k (m.getD k 0 + 1)) {}
  m.size.toUInt64 * (1000000 : UInt64) + m.getD keys[0]! 0
@[export std_strings_count] def stdStringsCount (n : Nat) (keys : Array String) : UInt64 :=
  let m := n.fold (fun i _ (m : Std.HashMap String UInt64) =>
    let k := keys[i % keys.size]!
    m.insert k (m.getD k 0 + 1)) {}
  m.size.toUInt64 * (1000000 : UInt64) + m.getD keys[0]! 0

-- Sets: one insertion of each key; and `n` tests of keys in turn, of which the first half are
-- in the set.
@[export set_insert] def setInsert (keys : Array UInt64) : UInt64 :=
  (keys.foldl (fun (s : HashSet UInt64) k => s.insert k) {}).size.toUInt64
@[export std_set_insert] def stdSetInsert (keys : Array UInt64) : UInt64 :=
  (keys.foldl (fun (s : Std.HashSet UInt64) k => s.insert k) {}).size.toUInt64
@[export set_contains] def setContains (n : Nat) (keys : Array UInt64) : UInt64 :=
  let s := (keys.extract 0 (keys.size / 2)).foldl (fun (s : HashSet UInt64) k => s.insert k) {}
  n.fold (fun i _ acc => if s.contains keys[i % keys.size]! then acc + 1 else acc) (0 : UInt64)
@[export std_set_contains] def stdSetContains (n : Nat) (keys : Array UInt64) : UInt64 :=
  let s := (keys.extract 0 (keys.size / 2)).foldl (fun (s : Std.HashSet UInt64) k => s.insert k) {}
  n.fold (fun i _ acc => if s.contains keys[i % keys.size]! then acc + 1 else acc) (0 : UInt64)

-- A queue of 64 numbers: each step takes the one at the front and puts a new one at the back.
@[export deque_queue] def dequeQueue (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let mut d : VecDeque UInt64 := {}
  for i in [0:64] do d := d.pushBack (seed + i.toUInt64)
  let mut sum : UInt64 := 0
  for i in [0:n] do
    let x := d.getD 0 0
    d := d.popFront.pushBack (x + i.toUInt64)
    sum := sum + x
  return sum
-- The same on an array and the index of its front; the array drops the taken half of itself
-- when that half is the larger.
@[export array_queue] def arrayQueue (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let mut xs : Array UInt64 := #[]
  for i in [0:64] do xs := xs.push (seed + i.toUInt64)
  let mut front := 0
  let mut sum : UInt64 := 0
  for i in [0:n] do
    let x := xs[front]!
    front := front + 1
    xs := xs.push (x + i.toUInt64)
    sum := sum + x
    if front * 2 ≥ xs.size then
      xs := xs.extract front xs.size
      front := 0
  return sum

-- `rounds` listings of a map built from `keys`, each after one insertion, adding up the values.
@[export map_strings_list] def mapStringsList (rounds : Nat) (keys : Array String) : UInt64 := Id.run do
  let mut m := buildMap keys
  let mut sum : UInt64 := 0
  for r in [0:rounds] do
    m := m.insert keys[r % keys.size]! r.toUInt64
    sum := m.toArray.foldl (fun acc (_, v) => acc + v) sum
  return sum
@[export map_strings_values] def mapStringsValues (rounds : Nat) (keys : Array String) : UInt64 := Id.run do
  let mut m := buildMap keys
  let mut sum : UInt64 := 0
  for r in [0:rounds] do
    m := m.insert keys[r % keys.size]! r.toUInt64
    sum := m.values.foldl (· + ·) sum
  return sum
@[export std_strings_list] def stdStringsList (rounds : Nat) (keys : Array String) : UInt64 := Id.run do
  let mut m := buildStd keys
  let mut sum : UInt64 := 0
  for r in [0:rounds] do
    m := m.insert keys[r % keys.size]! r.toUInt64
    sum := m.fold (fun acc _ v => acc + v) sum
  return sum
-- One listing of a map that is not used after it.
@[export map_strings_list_once] def mapStringsListOnce (m : HashMap String UInt64) : UInt64 :=
  m.toArray.foldl (fun acc (_, v) => acc + v) (0 : UInt64)

-- `n` counts of `keys` in turn in a map taken and returned at each step.
@[export map_bump] def mapBump (n : Nat) (keys : Array String) (m : HashMap String UInt64) : HashMap String UInt64 :=
  n.fold (fun i _ m => let k := keys[i % keys.size]!; m.insert k (m.getD k 0 + 1)) m
@[export std_bump] def stdBump (n : Nat) (keys : Array String) (m : Std.HashMap String UInt64) : Std.HashMap String UInt64 :=
  n.fold (fun i _ m => let k := keys[i % keys.size]!; m.insert k (m.getD k 0 + 1)) m
-- The same when every step updates the map it was given, which stays: each step has a map of
-- its own to update.
@[export map_bump_shared] def mapBumpShared (n : Nat) (keys : Array String) (m : HashMap String UInt64) : HashMap String UInt64 :=
  let sum := n.fold (fun i _ acc =>
    let k := keys[i % keys.size]!
    acc + (m.insert k (m.getD k 0 + acc)).getD k 0) (0 : UInt64)
  m.insert "sum" sum
@[export std_bump_shared] def stdBumpShared (n : Nat) (keys : Array String) (m : Std.HashMap String UInt64) : Std.HashMap String UInt64 :=
  let sum := n.fold (fun i _ acc =>
    let k := keys[i % keys.size]!
    acc + (m.insert k (m.getD k 0 + acc)).getD k 0) (0 : UInt64)
  m.insert "sum" sum

/-
Lending. A held value (an opaque or foreign value, a collection) that Rust passes by reference
is lent to the call: what only reads it reads the caller's own value, and Lean clones it only
where it needs one of its own. Each read below is set against the same read of Lean's own
types, which are converted on the way in whichever way they are passed.
-/

@[export map_get_d] def mapGetD (m : HashMap String UInt64) (k : String) : UInt64 := m.getD k 0
@[export std_get_d] def stdGetD (m : Std.HashMap String UInt64) (k : String) : UInt64 := m.getD k 0
@[export vec_strings_size] def vecStringsSize (v : Vec String) : UInt64 := v.size.toUInt64
@[export array_strings_size] def arrayStringsSize (xs : Array String) : UInt64 := xs.size.toUInt64
@[export vec_string_at] def vecStringAt (v : Vec String) (i : UInt64) : String := v.getD i.toNat ""
@[export array_string_at] def arrayStringAt (xs : Array String) (i : UInt64) : String := xs.getD i.toNat ""
@[export vec_sum] def vecSum (v : Vec UInt64) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for h : i in [0:v.size] do sum := sum + v[i]
  return sum
@[export array_sum] def arraySum (xs : Array UInt64) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for h : i in [0:xs.size] do sum := sum + xs[i]
  return sum

-- Operations that take a function, each next to what a block wrote before they existed: a sum
-- by index, a listing folded in Lean, a collection rebuilt from a filtered listing.
@[export vec_fold_sum] def vecFoldSum (v : Vec UInt64) : UInt64 := v.foldl (· + ·) 0
@[export array_fold_sum] def arrayFoldSum (xs : Array UInt64) : UInt64 := xs.foldl (· + ·) 0
@[export vec_strings_fold_length] def vecStringsFoldLength (v : Vec String) : Nat := v.foldl (fun n s => n + s.length) 0
@[export vec_strings_length_by_index] def vecStringsLengthByIndex (v : Vec String) : Nat := Id.run do
  let mut n := 0
  for h : i in [0:v.size] do n := n + v[i].length
  return n
@[export map_fold_sum] def mapFoldSum (m : HashMap String UInt64) : UInt64 := m.fold (fun acc _ v => acc + v) 0
@[export std_fold_sum] def stdFoldSum (m : Std.HashMap String UInt64) : UInt64 := m.fold (fun acc _ v => acc + v) 0
@[export vec_filter_even] def vecFilterEven (v : Vec UInt64) : Vec UInt64 := v.filter (· % 2 == 0)
@[export vec_filter_even_rebuilt] def vecFilterEvenRebuilt (v : Vec UInt64) : Vec UInt64 :=
  Vec.ofArray (v.toArray.filter (· % 2 == 0))
@[export array_filter_even] def arrayFilterEven (xs : Array UInt64) : Array UInt64 := xs.filter (· % 2 == 0)
@[export map_filter_even] def mapFilterEven (m : HashMap String UInt64) : HashMap String UInt64 :=
  m.filter (fun _ v => v % 2 == 0)
@[export map_filter_even_rebuilt] def mapFilterEvenRebuilt (m : HashMap String UInt64) : HashMap String UInt64 :=
  HashMap.ofArray (m.toArray.filter (·.2 % 2 == 0))
@[export std_filter_even] def stdFilterEven (m : Std.HashMap String UInt64) : Std.HashMap String UInt64 :=
  m.filter (fun _ v => v % 2 == 0)

-- Reads through a lent parameter of a trusted function.
@[extern "label_size"] opaque Label.size (l : @& Label) : UInt64
@[export label_size] def labelSize (l : Label) : UInt64 := l.size
@[export counter_value] def counterValue (c : Counter) : Nat := c.value

-- A change to a map: one of a lent map's own is made for it.
@[export map_insert] def mapInsert (m : HashMap String UInt64) (k : String) (v : UInt64) : HashMap String UInt64 :=
  m.insert k v

/-
The counterparts of the functions of `arc.lean`, on collections held as themselves.
-/

instantiate Vec (Vec UInt64)

@[export rows_read] def rowsRead (n : Nat) (rows : Vec (Vec UInt64)) : UInt64 :=
  n.fold (fun i _ acc => acc + (rows.getD (i % 64) {}).getD (i % 1024) 0) (0 : UInt64)

@[export map_and_changed] def mapAndChanged (m : HashMap String UInt64) (k : String) (v : UInt64) :
    HashMap String UInt64 × HashMap String UInt64 :=
  (m, m.insert k v)

/-
Numbers in Rust's collections. A `Nat` too large for the pointer bits is copied where Lean
still holds it and Rust takes it; each row is set against the same work on `UInt64`.
-/

instantiate Vec Nat
instantiate HashMap Nat UInt64

@[export nat_pair] def natPair (n : Nat) : Nat × Nat := (n, n)

-- Push `n` numbers from `seed` on, then add them up by index.
@[export vec_nat_push_sum] def vecNatPushSum (n : Nat) (seed : Nat) : Nat := Id.run do
  let v := n.fold (fun i _ (v : Vec Nat) => v.push (seed + i)) {}
  let mut sum : Nat := 0
  for h : i in [0:v.size] do sum := sum + v[i]
  return sum

def buildNatMap (keys : Array Nat) : HashMap Nat UInt64 :=
  keys.size.fold (fun i h m => m.insert keys[i] i.toUInt64) {}
@[export map_nat_get] def mapNatGet (n : Nat) (keys : Array Nat) : UInt64 :=
  let m := buildNatMap keys
  n.fold (fun i _ acc => acc + m.getD keys[i % keys.size]! 0) (0 : UInt64)
@[export map_nat_insert] def mapNatInsert (keys : Array Nat) : UInt64 :=
  (buildNatMap keys).size.toUInt64
