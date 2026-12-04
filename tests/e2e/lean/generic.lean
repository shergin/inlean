/-
Types with type parameters crossing into Rust, checked against Lean by `tests/generic.rs`
(generated, with this file, by `scripts/gen_generic.py`). Each instantiation has an export
that builds a value (`gx_mk_...`) and one that prints every field of a value
(`gx_digest_...`).
-/

inductive Suit | hearts | spades | clubs

structure Pt where
  x : Int32
  label : String

/-- Two parameters, and fixed scalar fields next to them. -/
structure Box2 (α β : Type) where
  first : α
  tag : UInt16
  second : β
  ok : Bool

/-- A trivial generic structure: represented as its field. -/
structure Wrapper (α : Type) where
  val : α

inductive GList (α : Type)
  | nil
  | cons (h : α) (t : GList α)

inductive GTree (α : Type)
  | leaf
  | node (l : GTree α) (v : α) (r : GTree α)

inductive Either (α β : Type)
  | left (a : α)
  | right (b : β) (k : UInt32)
  | neither

def mkBox2 {α β : Type} (fa : Nat → α) (fb : Nat → β) (n : Nat) : Box2 α β :=
  { first := fa n, second := fb (n + 1), tag := (n * 3).toUInt16, ok := n % 2 == 0 }

def Box2.digest {α β : Type} (fa : α → String) (fb : β → String) (x : Box2 α β) : String :=
  "<" ++ fa x.first ++ "|" ++ fb x.second ++ "|" ++ toString x.tag ++ "|" ++ toString x.ok ++ ">"

def GList.build {α : Type} (f : Nat → α) : Nat → Nat → GList α
  | 0, _ => .nil
  | k + 1, s => .cons (f s) (GList.build f k (s + 1))

def GList.digest {α : Type} (f : α → String) : GList α → String
  | .nil => "nil"
  | .cons h t => f h ++ "::" ++ GList.digest f t

def GTree.build {α : Type} (f : Nat → α) : Nat → Nat → GTree α
  | 0, _ => .leaf
  | d + 1, s => .node (GTree.build f d (s * 2)) (f s) (GTree.build f (d / 2) (s * 2 + 1))

def GTree.digest {α : Type} (f : α → String) : GTree α → String
  | .leaf => "."
  | .node l v r => "(" ++ GTree.digest f l ++ " " ++ f v ++ " " ++ GTree.digest f r ++ ")"

@[export gx_mk_box2_u8_i8] def gxMk_box2_u8_i8 (n : Nat) : Box2 (UInt8) (Int8) := (mkBox2 (fun n => (n * 7).toUInt8) (fun n => -(Int8.ofNat n))) n
@[export gx_digest_box2_u8_i8] def gxDigest_box2_u8_i8 (x : Box2 (UInt8) (Int8)) : String := (Box2.digest (fun x => toString x) (fun x => toString x.toUInt8)) x

@[export gx_mk_box2_u16_i16] def gxMk_box2_u16_i16 (n : Nat) : Box2 (UInt16) (Int16) := (mkBox2 (fun n => (n * 31).toUInt16) (fun n => -(Int16.ofNat (n * 13)))) n
@[export gx_digest_box2_u16_i16] def gxDigest_box2_u16_i16 (x : Box2 (UInt16) (Int16)) : String := (Box2.digest (fun x => toString x) (fun x => toString x.toUInt16)) x

@[export gx_mk_box2_u32_i32] def gxMk_box2_u32_i32 (n : Nat) : Box2 (UInt32) (Int32) := (mkBox2 (fun n => (n * 2654435761).toUInt32) (fun n => -(Int32.ofNat (n * 100003)))) n
@[export gx_digest_box2_u32_i32] def gxDigest_box2_u32_i32 (x : Box2 (UInt32) (Int32)) : String := (Box2.digest (fun x => toString x) (fun x => toString x.toUInt32)) x

@[export gx_mk_box2_u64_i64] def gxMk_box2_u64_i64 (n : Nat) : Box2 (UInt64) (Int64) := (mkBox2 (fun n => (n * 11400714819323198485).toUInt64) (fun n => -(Int64.ofNat (n * 1000003)))) n
@[export gx_digest_box2_u64_i64] def gxDigest_box2_u64_i64 (x : Box2 (UInt64) (Int64)) : String := (Box2.digest (fun x => toString x) (fun x => toString x.toUInt64)) x

@[export gx_mk_box2_usz_isz] def gxMk_box2_usz_isz (n : Nat) : Box2 (USize) (ISize) := (mkBox2 (fun n => (n * 3).toUSize) (fun n => -(ISize.ofNat (n * 17)))) n
@[export gx_digest_box2_usz_isz] def gxDigest_box2_usz_isz (x : Box2 (USize) (ISize)) : String := (Box2.digest (fun x => toString x) (fun x => toString x.toUSize)) x

@[export gx_mk_box2_bool_char] def gxMk_box2_bool_char (n : Nat) : Box2 (Bool) (Char) := (mkBox2 (fun n => n % 2 == 0) (fun n => Char.ofNat (0x3b1 + n % 20))) n
@[export gx_digest_box2_bool_char] def gxDigest_box2_bool_char (x : Box2 (Bool) (Char)) : String := (Box2.digest (fun x => toString x) (fun x => toString x.toNat)) x

@[export gx_mk_box2_f64_f32] def gxMk_box2_f64_f32 (n : Nat) : Box2 (Float) (Float32) := (mkBox2 (fun n => Float.ofNat n / 3.0) (fun n => (Float.ofNat n).toFloat32 * 0.5)) n
@[export gx_digest_box2_f64_f32] def gxDigest_box2_f64_f32 (x : Box2 (Float) (Float32)) : String := (Box2.digest (fun x => toString x.toBits) (fun x => toString x.toBits)) x

@[export gx_mk_box2_nat_str] def gxMk_box2_nat_str (n : Nat) : Box2 (Nat) (String) := (mkBox2 (fun n => n * n * n * 1000000007) (fun n => "é" ++ toString n ++ "🦀")) n
@[export gx_digest_box2_nat_str] def gxDigest_box2_nat_str (x : Box2 (Nat) (String)) : String := (Box2.digest (fun x => toString x) (fun x => x)) x

@[export gx_mk_box2_arr_nat_opt_str] def gxMk_box2_arr_nat_opt_str (n : Nat) : Box2 (Array (Nat)) (Option (String)) := (mkBox2 (fun n => (List.range (n % 4)).toArray.map (fun i => (fun n => n * n * n * 1000000007) (n + i))) (fun n => if n % 2 == 0 then some ((fun n => "é" ++ toString n ++ "🦀") n) else none)) n
@[export gx_digest_box2_arr_nat_opt_str] def gxDigest_box2_arr_nat_opt_str (x : Box2 (Array (Nat)) (Option (String))) : String := (Box2.digest (fun xs => "[" ++ ",".intercalate (xs.toList.map (fun x => toString x)) ++ "]") (fun o => match o with | some v => "S(" ++ (fun x => x) v ++ ")" | none => "N")) x

@[export gx_mk_box2_suit_pt] def gxMk_box2_suit_pt (n : Nat) : Box2 (Suit) (Pt) := (mkBox2 (fun n => match n % 3 with | 0 => .hearts | 1 => .spades | _ => .clubs) (fun n => { x := -(Int32.ofNat (n * 5)), label := "p" ++ toString n })) n
@[export gx_digest_box2_suit_pt] def gxDigest_box2_suit_pt (x : Box2 (Suit) (Pt)) : String := (Box2.digest (fun x => match x with | .hearts => "Hearts" | .spades => "Spades" | .clubs => "Clubs") (fun p => toString p.x.toUInt32 ++ "@" ++ p.label)) x

@[export gx_mk_box2_wrap_u64_box2_u8_str] def gxMk_box2_wrap_u64_box2_u8_str (n : Nat) : Box2 (Wrapper (UInt64)) (Box2 (UInt8) (String)) := (mkBox2 (fun n => Wrapper.mk ((fun n => (n * 11400714819323198485).toUInt64) n)) (mkBox2 (fun n => (n * 7).toUInt8) (fun n => "é" ++ toString n ++ "🦀"))) n
@[export gx_digest_box2_wrap_u64_box2_u8_str] def gxDigest_box2_wrap_u64_box2_u8_str (x : Box2 (Wrapper (UInt64)) (Box2 (UInt8) (String))) : String := (Box2.digest (fun w => "W(" ++ (fun x => toString x) w.val ++ ")") (Box2.digest (fun x => toString x) (fun x => x))) x

@[export gx_mk_box2_str_nat] def gxMk_box2_str_nat (n : Nat) : Box2 (String) (Nat) := (mkBox2 (fun n => "é" ++ toString n ++ "🦀") (fun n => n * n * n * 1000000007)) n
@[export gx_digest_box2_str_nat] def gxDigest_box2_str_nat (x : Box2 (String) (Nat)) : String := (Box2.digest (fun x => x) (fun x => toString x)) x

@[export gx_mk_wrap_u64] def gxMk_wrap_u64 (n : Nat) : Wrapper (UInt64) := (fun n => Wrapper.mk ((fun n => (n * 11400714819323198485).toUInt64) n)) n
@[export gx_digest_wrap_u64] def gxDigest_wrap_u64 (x : Wrapper (UInt64)) : String := (fun w => "W(" ++ (fun x => toString x) w.val ++ ")") x

@[export gx_mk_wrap_f64] def gxMk_wrap_f64 (n : Nat) : Wrapper (Float) := (fun n => Wrapper.mk ((fun n => Float.ofNat n / 3.0) n)) n
@[export gx_digest_wrap_f64] def gxDigest_wrap_f64 (x : Wrapper (Float)) : String := (fun w => "W(" ++ (fun x => toString x.toBits) w.val ++ ")") x

@[export gx_mk_wrap_u8] def gxMk_wrap_u8 (n : Nat) : Wrapper (UInt8) := (fun n => Wrapper.mk ((fun n => (n * 7).toUInt8) n)) n
@[export gx_digest_wrap_u8] def gxDigest_wrap_u8 (x : Wrapper (UInt8)) : String := (fun w => "W(" ++ (fun x => toString x) w.val ++ ")") x

@[export gx_mk_wrap_f32] def gxMk_wrap_f32 (n : Nat) : Wrapper (Float32) := (fun n => Wrapper.mk ((fun n => (Float.ofNat n).toFloat32 * 0.5) n)) n
@[export gx_digest_wrap_f32] def gxDigest_wrap_f32 (x : Wrapper (Float32)) : String := (fun w => "W(" ++ (fun x => toString x.toBits) w.val ++ ")") x

@[export gx_mk_wrap_char] def gxMk_wrap_char (n : Nat) : Wrapper (Char) := (fun n => Wrapper.mk ((fun n => Char.ofNat (0x3b1 + n % 20)) n)) n
@[export gx_digest_wrap_char] def gxDigest_wrap_char (x : Wrapper (Char)) : String := (fun w => "W(" ++ (fun x => toString x.toNat) w.val ++ ")") x

@[export gx_mk_wrap_nat] def gxMk_wrap_nat (n : Nat) : Wrapper (Nat) := (fun n => Wrapper.mk ((fun n => n * n * n * 1000000007) n)) n
@[export gx_digest_wrap_nat] def gxDigest_wrap_nat (x : Wrapper (Nat)) : String := (fun w => "W(" ++ (fun x => toString x) w.val ++ ")") x

@[export gx_mk_wrap_str] def gxMk_wrap_str (n : Nat) : Wrapper (String) := (fun n => Wrapper.mk ((fun n => "é" ++ toString n ++ "🦀") n)) n
@[export gx_digest_wrap_str] def gxDigest_wrap_str (x : Wrapper (String)) : String := (fun w => "W(" ++ (fun x => x) w.val ++ ")") x

@[export gx_mk_wrap_wrap_u64] def gxMk_wrap_wrap_u64 (n : Nat) : Wrapper (Wrapper (UInt64)) := (fun n => Wrapper.mk ((fun n => Wrapper.mk ((fun n => (n * 11400714819323198485).toUInt64) n)) n)) n
@[export gx_digest_wrap_wrap_u64] def gxDigest_wrap_wrap_u64 (x : Wrapper (Wrapper (UInt64))) : String := (fun w => "W(" ++ (fun w => "W(" ++ (fun x => toString x) w.val ++ ")") w.val ++ ")") x

@[export gx_mk_wrap_wrap_str] def gxMk_wrap_wrap_str (n : Nat) : Wrapper (Wrapper (String)) := (fun n => Wrapper.mk ((fun n => Wrapper.mk ((fun n => "é" ++ toString n ++ "🦀") n)) n)) n
@[export gx_digest_wrap_wrap_str] def gxDigest_wrap_wrap_str (x : Wrapper (Wrapper (String))) : String := (fun w => "W(" ++ (fun w => "W(" ++ (fun x => x) w.val ++ ")") w.val ++ ")") x

@[export gx_mk_arr_wrap_f64] def gxMk_arr_wrap_f64 (n : Nat) : Array (Wrapper (Float)) := (fun n => (List.range (n % 4)).toArray.map (fun i => (fun n => Wrapper.mk ((fun n => Float.ofNat n / 3.0) n)) (n + i))) n
@[export gx_digest_arr_wrap_f64] def gxDigest_arr_wrap_f64 (x : Array (Wrapper (Float))) : String := (fun xs => "[" ++ ",".intercalate (xs.toList.map (fun w => "W(" ++ (fun x => toString x.toBits) w.val ++ ")")) ++ "]") x

@[export gx_mk_arr_wrap_u64] def gxMk_arr_wrap_u64 (n : Nat) : Array (Wrapper (UInt64)) := (fun n => (List.range (n % 4)).toArray.map (fun i => (fun n => Wrapper.mk ((fun n => (n * 11400714819323198485).toUInt64) n)) (n + i))) n
@[export gx_digest_arr_wrap_u64] def gxDigest_arr_wrap_u64 (x : Array (Wrapper (UInt64))) : String := (fun xs => "[" ++ ",".intercalate (xs.toList.map (fun w => "W(" ++ (fun x => toString x) w.val ++ ")")) ++ "]") x

@[export gx_mk_opt_wrap_u32] def gxMk_opt_wrap_u32 (n : Nat) : Option (Wrapper (UInt32)) := (fun n => if n % 2 == 0 then some ((fun n => Wrapper.mk ((fun n => (n * 2654435761).toUInt32) n)) n) else none) n
@[export gx_digest_opt_wrap_u32] def gxDigest_opt_wrap_u32 (x : Option (Wrapper (UInt32))) : String := (fun o => match o with | some v => "S(" ++ (fun w => "W(" ++ (fun x => toString x) w.val ++ ")") v ++ ")" | none => "N") x

@[export gx_mk_wrap_pt] def gxMk_wrap_pt (n : Nat) : Wrapper (Pt) := (fun n => Wrapper.mk ((fun n => { x := -(Int32.ofNat (n * 5)), label := "p" ++ toString n }) n)) n
@[export gx_digest_wrap_pt] def gxDigest_wrap_pt (x : Wrapper (Pt)) : String := (fun w => "W(" ++ (fun p => toString p.x.toUInt32 ++ "@" ++ p.label) w.val ++ ")") x

@[export gx_mk_wrap_box2_u16_f64] def gxMk_wrap_box2_u16_f64 (n : Nat) : Wrapper (Box2 (UInt16) (Float)) := (fun n => Wrapper.mk ((mkBox2 (fun n => (n * 31).toUInt16) (fun n => Float.ofNat n / 3.0)) n)) n
@[export gx_digest_wrap_box2_u16_f64] def gxDigest_wrap_box2_u16_f64 (x : Wrapper (Box2 (UInt16) (Float))) : String := (fun w => "W(" ++ (Box2.digest (fun x => toString x) (fun x => toString x.toBits)) w.val ++ ")") x

@[export gx_mk_wrap_arr_str] def gxMk_wrap_arr_str (n : Nat) : Wrapper (Array (String)) := (fun n => Wrapper.mk ((fun n => (List.range (n % 4)).toArray.map (fun i => (fun n => "é" ++ toString n ++ "🦀") (n + i))) n)) n
@[export gx_digest_wrap_arr_str] def gxDigest_wrap_arr_str (x : Wrapper (Array (String))) : String := (fun w => "W(" ++ (fun xs => "[" ++ ",".intercalate (xs.toList.map (fun x => x)) ++ "]") w.val ++ ")") x

@[export gx_mk_glist_u32] def gxMk_glist_u32 (n : Nat) : GList (UInt32) := (fun n => GList.build (fun n => (n * 2654435761).toUInt32) (n % 5) n) n
@[export gx_digest_glist_u32] def gxDigest_glist_u32 (x : GList (UInt32)) : String := (GList.digest (fun x => toString x)) x

@[export gx_mk_glist_str] def gxMk_glist_str (n : Nat) : GList (String) := (fun n => GList.build (fun n => "é" ++ toString n ++ "🦀") (n % 5) n) n
@[export gx_digest_glist_str] def gxDigest_glist_str (x : GList (String)) : String := (GList.digest (fun x => x)) x

@[export gx_mk_glist_f64] def gxMk_glist_f64 (n : Nat) : GList (Float) := (fun n => GList.build (fun n => Float.ofNat n / 3.0) (n % 5) n) n
@[export gx_digest_glist_f64] def gxDigest_glist_f64 (x : GList (Float)) : String := (GList.digest (fun x => toString x.toBits)) x

@[export gx_mk_glist_box2_u8_nat] def gxMk_glist_box2_u8_nat (n : Nat) : GList (Box2 (UInt8) (Nat)) := (fun n => GList.build (mkBox2 (fun n => (n * 7).toUInt8) (fun n => n * n * n * 1000000007)) (n % 5) n) n
@[export gx_digest_glist_box2_u8_nat] def gxDigest_glist_box2_u8_nat (x : GList (Box2 (UInt8) (Nat))) : String := (GList.digest (Box2.digest (fun x => toString x) (fun x => toString x))) x

@[export gx_mk_gtree_nat] def gxMk_gtree_nat (n : Nat) : GTree (Nat) := (fun n => GTree.build (fun n => n * n * n * 1000000007) (n % 4) n) n
@[export gx_digest_gtree_nat] def gxDigest_gtree_nat (x : GTree (Nat)) : String := (GTree.digest (fun x => toString x)) x

@[export gx_mk_gtree_f32] def gxMk_gtree_f32 (n : Nat) : GTree (Float32) := (fun n => GTree.build (fun n => (Float.ofNat n).toFloat32 * 0.5) (n % 4) n) n
@[export gx_digest_gtree_f32] def gxDigest_gtree_f32 (x : GTree (Float32)) : String := (GTree.digest (fun x => toString x.toBits)) x

@[export gx_mk_gtree_wrap_u64] def gxMk_gtree_wrap_u64 (n : Nat) : GTree (Wrapper (UInt64)) := (fun n => GTree.build (fun n => Wrapper.mk ((fun n => (n * 11400714819323198485).toUInt64) n)) (n % 4) n) n
@[export gx_digest_gtree_wrap_u64] def gxDigest_gtree_wrap_u64 (x : GTree (Wrapper (UInt64))) : String := (GTree.digest (fun w => "W(" ++ (fun x => toString x) w.val ++ ")")) x

@[export gx_mk_either_u64_str] def gxMk_either_u64_str (n : Nat) : Either (UInt64) (String) := (fun n => match n % 3 with | 0 => Either.left ((fun n => (n * 11400714819323198485).toUInt64) n) | 1 => Either.right ((fun n => "é" ++ toString n ++ "🦀") n) (n * 7).toUInt32 | _ => Either.neither) n
@[export gx_digest_either_u64_str] def gxDigest_either_u64_str (x : Either (UInt64) (String)) : String := (fun e => match e with | .left a => "L(" ++ (fun x => toString x) a ++ ")" | .right b k => "R(" ++ (fun x => x) b ++ "," ++ toString k ++ ")" | .neither => "0") x

@[export gx_mk_either_f32_pt] def gxMk_either_f32_pt (n : Nat) : Either (Float32) (Pt) := (fun n => match n % 3 with | 0 => Either.left ((fun n => (Float.ofNat n).toFloat32 * 0.5) n) | 1 => Either.right ((fun n => { x := -(Int32.ofNat (n * 5)), label := "p" ++ toString n }) n) (n * 7).toUInt32 | _ => Either.neither) n
@[export gx_digest_either_f32_pt] def gxDigest_either_f32_pt (x : Either (Float32) (Pt)) : String := (fun e => match e with | .left a => "L(" ++ (fun x => toString x.toBits) a ++ ")" | .right b k => "R(" ++ (fun p => toString p.x.toUInt32 ++ "@" ++ p.label) b ++ "," ++ toString k ++ ")" | .neither => "0") x

@[export gx_mk_either_suit_glist_i16] def gxMk_either_suit_glist_i16 (n : Nat) : Either (Suit) (GList (Int16)) := (fun n => match n % 3 with | 0 => Either.left ((fun n => match n % 3 with | 0 => .hearts | 1 => .spades | _ => .clubs) n) | 1 => Either.right ((fun n => GList.build (fun n => -(Int16.ofNat (n * 13))) (n % 5) n) n) (n * 7).toUInt32 | _ => Either.neither) n
@[export gx_digest_either_suit_glist_i16] def gxDigest_either_suit_glist_i16 (x : Either (Suit) (GList (Int16))) : String := (fun e => match e with | .left a => "L(" ++ (fun x => match x with | .hearts => "Hearts" | .spades => "Spades" | .clubs => "Clubs") a ++ ")" | .right b k => "R(" ++ (GList.digest (fun x => toString x.toUInt16)) b ++ "," ++ toString k ++ ")" | .neither => "0") x
