/-
Strings and byte arrays moving through Lean at every depth, and every form an argument can
take, checked by `tests/moves.rs`. Most functions return their argument unchanged, so a value
passed by value can come back in the very buffers it went in with.
-/

@[export mv_strings] def strings (xs : Array String) : Array String := xs
@[export mv_list] def list (xs : List String) : List String := xs
@[export mv_list_bytes] def listBytes (xs : List ByteArray) : List ByteArray := xs
@[export mv_nested] def nested (xss : Array (Array String)) : Array (Array String) := xss
@[export mv_option] def option (o : Option String) : Option String := o
@[export mv_pair] def pair (p : String × ByteArray) : String × ByteArray := p
@[export mv_except] def except (e : Except String ByteArray) : Except String ByteArray := e

structure Bag where
  name : String
  data : ByteArray
  tags : Array String
  count : UInt32
  note : Option String

@[export mv_bag] def bag (b : Bag) : Bag := b
@[export mv_bags] def bags (bs : Array Bag) : Array Bag := bs

inductive Item
  | text (s : String)
  | blob (data : ByteArray) (label : String)
  | empty

@[export mv_item] def item (i : Item) : Item := i
@[export mv_items] def items (is : List Item) : List Item := is

-- The same values, changed on the way, so that a moved value is also one Lean updates.

@[export mv_touch_strings] def touchStrings (xs : Array String) : Array String := xs.map (· ++ "!")
@[export mv_touch_bag] def touchBag (b : Bag) : Bag :=
  { b with name := b.name ++ "?", data := b.data.push 1, tags := b.tags.push b.name, count := b.count + 1 }
@[export mv_touch_item] def touchItem : Item → Item
  | .text s => .blob (ByteArray.mk #[s.length.toUInt8]) s
  | .blob d l => .text (l ++ toString d.size)
  | .empty => .text ""

-- Taking an argument without returning it: the forms of `Pass`.

@[export mv_length] def length (s : String) : Nat := s.length
@[export mv_total] def total (xs : Array String) : Nat := xs.foldl (fun n s => n + s.length) 0
@[export mv_sum] def sum (xs : Array UInt32) : UInt64 := xs.foldl (fun n x => n + x.toUInt64) 0
@[export mv_bag_size] def bagSize (b : Bag) : Nat := b.name.length + b.data.size + b.tags.size + b.count.toNat

-- A string held twice by the result, in a structure, an array and a pair.

structure Both where
  first : String
  second : String

@[export mv_both] def both (s : String) : Both := ⟨s, s⟩
@[export mv_thrice] def thrice (s : String) : Array String := #[s, s, s]
@[export mv_dup] def dup (b : ByteArray) : ByteArray × ByteArray := (b, b)
