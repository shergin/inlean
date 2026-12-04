/-
Functions over strings, arrays, options and pairs, checked against Lean by
`tests/differential_text.rs` and translated by `lean_file!` in `src/lib.rs`.
-/

@[export t_words]
def words (s : String) : Array String := ((s.splitOn " ").filter (fun w => !w.isEmpty)).toArray

@[export t_join]
def join (xs : Array String) (sep : String) : String := sep.intercalate xs.toList

@[export t_reverse_words]
def reverseWords (s : String) : String := " ".intercalate (s.splitOn " ").reverse

@[export t_count_char]
def countChar (s : String) (c : Char) : Nat := Id.run do
  let mut n := 0
  for d in s.toList do
    if d == c then n := n + 1
  return n

@[export t_upper]
def upper (s : String) : String := s.map Char.toUpper

@[export t_hash]
def hashString (s : String) : UInt64 := hash s

@[export t_hash_pair]
def hashPair (s : String) (n : Nat) : UInt64 := mixHash (hash s) (hash n)

@[export t_find]
def find (xs : Array String) (needle : String) : Option Nat := xs.findIdx? (· == needle)

@[export t_stats]
def stats (xs : Array Nat) : Nat × Nat := Id.run do
  let mut total := 0
  let mut largest := 0
  for x in xs do
    total := total + x
    largest := max largest x
  return (total, largest)

@[export t_nested]
def nested (xss : Array (Array Nat)) : Array Nat := xss.map (fun xs => xs.foldl (· + ·) 0)

@[export t_option]
def optionText (o : Option String) : String := o.getD "none" ++ "!"

@[export t_swap]
def swap (p : Nat × String) : String × Nat := (p.2, p.1)

@[export t_lengths]
def lengths (s : String) : Nat × Nat := (s.length, s.utf8ByteSize)

@[export t_set_or_push]
def setOrPush (xs : Array Nat) (i v : Nat) : Array Nat := if i < xs.size then xs.set! i v else xs.push v

@[export t_get_bang]
def getBang (xs : Array Nat) (i : Nat) : Nat := xs[i]!

@[export t_starts]
def starts (s p : String) : Bool := s.startsWith p

@[export t_to_nat]
def toNat? (s : String) : Option Nat := s.toNat?

@[export t_show]
def showNat (n : Nat) : String := toString n ++ "/" ++ toString (n * 2)

@[export t_chars]
def chars (s : String) : Array Char := s.toList.toArray.reverse

@[export t_pairs]
def pairs (xs : Array String) : Array (Nat × String) := xs.mapIdx (fun i s => (i, s ++ s))

-- Functions that need the string primitives added later.

@[export t_replace]
def replace (s pattern replacement : String) : String := s.replace pattern replacement

@[export t_trim]
def trim (s : String) : String := s.trimAscii.toString

@[export t_drop_take]
def dropTake (s : String) (n : Nat) : String := (s.drop n).toString ++ "|" ++ (s.take n).toString

@[export t_array_to_string]
def arrayToString (xs : Array Nat) : String := toString xs

@[export t_to_nat_bang]
def toNatBang (s : String) : Nat := s.toNat!

@[export t_split]
def split (s : String) : Array String := (s.split (· == ',')).toArray.map toString

-- Lean's `panic!`, which the Rust translation turns into a Rust panic.

@[export t_checked]
def checked (n : Nat) : Nat := if n == 0 then panic! "zero is not allowed" else n * 2
