/-
Declarations bound to Rust functions of this crate, and types that Rust values stand for,
checked by the tests in `tests/`. `Cargo.toml` names the Rust function for each `@[extern]`
declaration under `[package.metadata.inlean.trusted]`, and the Rust type for each type a Rust
value stands for under `[package.metadata.inlean.opaque]`.

A bound declaration written with `def` has a model, its Lean definition: the proofs are about
the model and the Rust function runs. Each model here is also exported on its own, as
`<name>_model`, so that the tests can compare what the Rust function computes with what the
model says, over many arguments. The pattern is:

  @[export x_model] def xModel ... := <the model>
  @[extern "x"] def x ... := xModel ...
  @[export x] def xRun ... := x ...
-/

/-! Scalars. -/

@[export mix_model] def mixModel (a : UInt32) (b : UInt8) (flip : Bool) (c : Char) : UInt64 :=
  let base := a.toUInt64 * 256 + b.toUInt64
  (if flip then base ^^^ 0xFFFF else base) + c.toNat.toUInt64
@[extern "mix"] def mix (a : UInt32) (b : UInt8) (flip : Bool) (c : Char) : UInt64 := mixModel a b flip c
@[export mix] def mixRun (a : UInt32) (b : UInt8) (flip : Bool) (c : Char) : UInt64 := mix a b flip c

@[export halve_model] def halveModel (x : Float) : Float := x / 2
@[extern "halve"] def halve (x : Float) : Float := halveModel x
@[export halve] def halveRun (x : Float) : Float := halve x

/-- `a * b / c` without overflow in between, or `none` when `c` is zero or the result does not fit. -/
@[export mul_div_model] def mulDivModel (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))
@[extern "mul_div"] def mulDiv (a b c : BitVec 64) : Option (BitVec 64) := mulDivModel a b c
@[export mul_div] def mulDivRun (a b c : BitVec 64) : Option (BitVec 64) := mulDiv a b c

/-- The high half of a lent bit vector; Lean passes a `BitVec 64` as an object, and the Rust
function receives a copy of the number. -/
@[export high_half_model] def highHalfModel (a : BitVec 64) : UInt32 := (a >>> 32).toNat.toUInt32
@[extern "high_half"] def highHalf (a : @& BitVec 64) : UInt32 := highHalfModel a
@[export high_half] def highHalfRun (a : BitVec 64) : UInt32 := highHalf a

theorem mulDiv_zero (a b : BitVec 64) : mulDiv a b 0 = none := by simp [mulDiv, mulDivModel]

/-! `Nat` and `Int`, given up and lent. -/

@[export shift_word_model] def shiftWordModel (n : Nat) : Nat := n * 2 ^ 64
@[extern "shift_word"] def shiftWord (n : Nat) : Nat := shiftWordModel n
@[export shift_word] def shiftWordRun (n : Nat) : Nat := shiftWord n

@[export digit_count_model] def digitCountModel (n : Nat) : Nat := (Nat.toDigits 10 n).length
@[extern "digit_count"] def digitCount (n : @& Nat) : Nat := digitCountModel n
@[export digit_count] def digitCountRun (n : Nat) : Nat := digitCount n

@[export int_abs_model] def intAbsModel (i : Int) : Nat := i.natAbs
@[extern "int_abs"] def intAbs (i : @& Int) : Nat := intAbsModel i
@[export int_abs] def intAbsRun (i : Int) : Nat := intAbs i

/-! Strings, byte arrays, float arrays and arrays, given up and lent. -/

@[export reverse_model] def reverseModel (s : String) : String := String.ofList s.toList.reverse
@[extern "reverse"] def reverse (s : String) : String := reverseModel s
@[export reverse] def reverseRun (s : String) : String := reverse s

@[export shout_model] def shoutModel (text : String) (times : UInt8) : String :=
  times.toNat.fold (fun _ _ acc => acc ++ text.toUpper) ""
@[extern "shout"] def shout (text : @& String) (times : UInt8) : String := shoutModel text times
@[export shout] def shoutRun (text : String) (times : UInt8) : String := shout text times

@[export checksum_model] def checksumModel (b : ByteArray) : UInt32 :=
  b.foldl (fun acc x => acc * 31 + x.toUInt32) 7
@[extern "checksum"] def checksum (b : @& ByteArray) : UInt32 := checksumModel b
@[export checksum] def checksumRun (b : ByteArray) : UInt32 := checksum b

@[export float_sum_model] def floatSumModel (xs : FloatArray) : Float := xs.foldl (· + ·) 0
@[extern "float_sum"] def floatSum (xs : @& FloatArray) : Float := floatSumModel xs
@[export float_sum] def floatSumRun (xs : FloatArray) : Float := floatSum xs

@[export double_all_model] def doubleAllModel (xs : Array UInt64) : Array UInt64 := xs.map (· * 2)
@[extern "double_all"] def doubleAll (xs : Array UInt64) : Array UInt64 := doubleAllModel xs
@[export double_all] def doubleAllRun (xs : Array UInt64) : Array UInt64 := doubleAll xs

@[export longest_model] def longestModel (xs : Array String) : Nat := xs.foldl (fun m s => max m s.length) 0
@[extern "longest"] def longest (xs : @& Array String) : Nat := longestModel xs
@[export longest] def longestRun (xs : Array String) : Nat := longest xs

/-! `Except` and `Option` results. -/

@[export checked_sub_model] def checkedSubModel (a b : UInt64) : Except String UInt64 :=
  if b ≤ a then .ok (a - b) else .error s!"{a} < {b}"
@[extern "checked_sub"] def checkedSub (a b : UInt64) : Except String UInt64 := checkedSubModel a b
@[export checked_sub] def checkedSubRun (a b : UInt64) : Except String UInt64 := checkedSub a b

/-! A structure of the block, which crosses as a generated Rust type, as argument and result. -/

structure Point where
  x : Int32
  y : Int32

@[export point_swap_model] def Point.swapModel (p : Point) : Point := ⟨p.y, p.x⟩
@[extern "point_swap"] def Point.swap (p : Point) : Point := p.swapModel
@[export point_swap] def pointSwapRun (p : Point) : Point := p.swap

@[export point_dot_model] def Point.dotModel (p q : Point) : Int32 := p.x * q.x + p.y * q.y
@[extern "point_dot"] def Point.dot (p q : @& Point) : Int32 := p.dotModel q
@[export point_dot] def pointDotRun (p q : Point) : Int32 := p.dot q

theorem Point.swap_swap (p : Point) : p.swap.swap = p := rfl

/-! A proof parameter, which the Rust function does not receive; the caller proves it. -/

@[export scale_model] def scaleModel (x : UInt64) (k : Nat) : UInt64 := x * k.toUInt64
@[extern "scale"] def scale (x : UInt64) (k : @& Nat) (_h : k ≠ 0) : UInt64 := scaleModel x k
@[export scale] def scaleRun (x : UInt64) (k : Nat) : UInt64 :=
  if h : k = 0 then 0 else scale x k h
@[export scaled_by_three] def scaledByThree (x : UInt64) : UInt64 := scale x 3 (by decide)

/-! A declaration with no parameters. -/

@[export answer_model] def answerModel : Nat := 42
@[extern "answer"] def answer : Nat := answerModel
@[export answer] def answerRun : Nat := answer
@[export answer_plus] def answerPlus (n : Nat) : Nat := answer + n

theorem answer_eq : answer = 42 := rfl

/-! A bound declaration passed as a function. -/

@[export step_model] def stepModel (acc x : UInt64) : UInt64 := acc * 31 + x
@[extern "step"] def step (acc x : UInt64) : UInt64 := stepModel acc x
@[export fold_step] def foldStep (xs : Array UInt64) : UInt64 := xs.foldl step 7
@[export fold_step_model] def foldStepModel (xs : Array UInt64) : UInt64 := xs.foldl stepModel 7
@[export shouted_all] def shoutedAll (xs : Array String) : Array String := xs.map (shout · 2)

/-! An opaque type, `opaque Url : Type`, with functions that have no model. -/

opaque Url : Type

@[extern "url_host"] opaque Url.host (u : @& Url) : String
@[extern "url_into_text"] opaque Url.intoText (u : Url) : String
@[extern "url_hosts"] opaque Url.hosts (us : @& Array Url) : Array String

@[export url_host] def urlHost (u : Url) : String := u.host
@[export url_host_len] def urlHostLen (u : Url) : Nat := u.host.length
@[export url_into_text] def urlIntoText (u : Url) : String := u.intoText
@[export url_hosts] def urlHosts (us : Array Url) : Array String := Url.hosts us
@[export url_keep_host] def urlKeepHost (u : Url) : Url × String := (u, u.host)

/-! An opaque type that a Rust function returns, through Lean's `NonemptyType` idiom. -/

opaque TokenPointed : NonemptyType
def Token : Type := TokenPointed.type
instance : Nonempty Token := TokenPointed.property

@[extern "token_parse"] opaque Token.parse (s : @& String) : Token
@[extern "token_text"] opaque Token.text (t : @& Token) : String
@[extern "token_append"] opaque Token.append (t : Token) (s : @& String) : Token

@[export token_parse] def tokenParse (s : String) : Token := Token.parse s
@[export token_trimmed] def tokenTrimmed (s : String) : String := (Token.parse s).text
@[export token_all] def tokenAll (ss : Array String) : Array Token := ss.map Token.parse
@[export token_append] def tokenAppend (t : Token) (s : String) : Token := t.append s
@[export token_texts] def tokenTexts (ts : Array Token) : Array String := ts.map Token.text

/-! An opaque type made with the `NonemptyType` idiom, which a Rust function with no
parameters returns. -/

opaque SharedPointed : NonemptyType
def Shared : Type := SharedPointed.type
instance : Nonempty Shared := SharedPointed.property

@[extern "shared_make"] opaque Shared.make : Shared
@[extern "shared_name"] opaque Shared.name (s : @& Shared) : String

@[export shared_name] def sharedName (_u : UInt8) : String := Shared.make.name
@[export shared_made] def sharedMade : Shared := Shared.make

/-! A structure a Rust value stands for, `Counter`, whose model is a structure over `Nat`. -/

structure Counter where
  n : Nat

@[extern "counter_zero"] def Counter.zero : Counter := ⟨0⟩
@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_add"] def Counter.add (c : Counter) (k : @& Nat) : Counter := ⟨c.n + k⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n
@[extern "counter_same"] def Counter.same (a b : @& Counter) : Bool := a.n == b.n
instance : Inhabited Counter := ⟨Counter.zero⟩

theorem Counter.incr_value (c : Counter) : c.incr.value = c.value + 1 := rfl
theorem Counter.add_value (c : Counter) (k : Nat) : (c.add k).value = c.value + k := rfl
theorem Counter.zero_value : Counter.zero.value = 0 := rfl
theorem Counter.same_self (c : Counter) : c.same c = true := by simp [Counter.same]

@[export counter_value] def counterValue (c : Counter) : Nat := c.value
@[export counter_incr] def counterIncr (c : Counter) : Counter := c.incr
@[export counter_add] def counterAdd (c : Counter) (k : Nat) : Counter := c.add k
@[export counter_same] def counterSame (a b : Counter) : Bool := a.same b
@[export counter_bump] def bump (c : Counter) (times : Nat) : Counter :=
  times.fold (fun _ _ acc => acc.incr) c
@[export counter_fresh] def fresh (_u : UInt8) : Counter := Counter.zero.incr
@[export counter_fresh_value] def freshValue (_u : UInt8) : Nat := Counter.zero.incr.value
@[export counter_total] def total (cs : Array Counter) : Nat := cs.foldl (fun acc c => acc + c.value) 0
@[export counter_first_or_zero] def firstOrZero (cs : Array Counter) : Counter := cs[0]!
@[export counter_incr_all] def incrAll (cs : Array Counter) : Array Counter := cs.map Counter.incr
@[export counter_incr_some] def incrSome (o : Option Counter) : Option Counter := o.map Counter.incr
@[export counter_pair] def pair (c : Counter) : Counter × Nat := (c.incr, c.value)
@[export counter_twice] def twice (c : Counter) : Counter × Counter := (c, c)
@[export counter_max] def maxOf (cs : List Counter) : Option Counter :=
  cs.foldl (fun best c => match best with
    | none => some c
    | some b => if b.value < c.value then some c else some b) none

theorem bump_value (c : Counter) (k : Nat) : (bump c k).value = c.value + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bump, Nat.fold_succ] at *; rw [Counter.incr_value, ih]; rfl

/-- A structure of the block that is a generated Rust type, with a field a Rust value stands for. -/
structure Tally where
  label : String
  counter : Counter

@[export tally_new] def Tally.new (label : String) : Tally := { label, counter := Counter.zero }
@[export tally_tick] def Tally.tick (t : Tally) : Tally := { t with counter := t.counter.incr }
@[export tally_value] def Tally.value (t : Tally) : Nat := t.counter.value

/-! A structure with several fields as the model of a Rust value. -/

structure Account where
  owner : String
  cents : Nat

@[extern "account_open"] def Account.open (owner : String) : Account := ⟨owner, 0⟩
@[extern "account_deposit"] def Account.deposit (a : Account) (cents : UInt64) : Account :=
  { a with cents := a.cents + cents.toNat }
@[extern "account_balance"] def Account.balance (a : @& Account) : Nat := a.cents
@[extern "account_holder"] def Account.holder (a : @& Account) : String := a.owner

theorem Account.deposit_balance (a : Account) (c : UInt64) :
    (a.deposit c).balance = a.balance + c.toNat := rfl
theorem Account.deposit_holder (a : Account) (c : UInt64) : (a.deposit c).holder = a.holder := rfl

@[export account_open] def accountOpen (owner : String) (deposits : Array UInt64) : Account :=
  deposits.foldl Account.deposit (Account.open owner)
@[export account_balance] def accountBalance (a : Account) : Nat := a.balance
@[export account_summary] def accountSummary (a : Account) : String := s!"{a.holder}: {a.balance}"

/-! An inductive type with constructors that carry fields, as the model of a Rust enum. -/

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

@[extern "shape_circle"] def Shape.mkCircle (r : Nat) : Shape := .circle r
@[extern "shape_rect"] def Shape.mkRect (w h : Nat) : Shape := .rect w h
@[extern "shape_size"] def Shape.size (s : @& Shape) : Nat :=
  match s with
  | .circle r => r
  | .rect w h => w + h
@[extern "shape_scale"] def Shape.scale (s : Shape) (k : Nat) : Shape :=
  match s with
  | .circle r => .circle (r * k)
  | .rect w h => .rect (w * k) (h * k)

theorem Shape.scale_size (s : Shape) (k : Nat) : (s.scale k).size = s.size * k := by
  cases s <;> simp [Shape.scale, Shape.size, Nat.add_mul]

@[export shape_circle] def shapeCircle (r : Nat) : Shape := Shape.mkCircle r
@[export shape_rect] def shapeRect (w h : Nat) : Shape := Shape.mkRect w h
@[export shape_size] def shapeSize (s : Shape) : Nat := s.size
@[export shape_scaled_sizes] def shapeScaledSizes (ss : Array Shape) (k : Nat) : Array Nat :=
  ss.map fun s => (s.scale k).size

/-! A structure over one `String` as a model: Lean passes a `Name` as its one field, an object. -/

structure Name where
  raw : String

@[extern "name_of_string"] def Name.ofString (s : String) : Name := ⟨s⟩
@[extern "name_length"] def Name.length (n : @& Name) : Nat := n.raw.length
@[extern "name_greet"] def Name.greet (n : @& Name) : String := "hello, " ++ n.raw

theorem Name.ofString_length (s : String) : (Name.ofString s).length = s.length := rfl

@[export name_of] def nameOf (s : String) : Name := Name.ofString s
@[export name_length] def nameLength (n : Name) : Nat := n.length
@[export name_greet] def nameGreet (n : Name) : String := n.greet
@[export name_greet_all] def nameGreetAll (ss : Array String) : Array String :=
  ss.map fun s => (Name.ofString s).greet

/-! Values the caller lends: an argument passed by reference stands for the caller's own value
until Lean needs one of its own. `address` tells where the value a Rust function is given
lives, so that the tests can check it is the caller's. -/

@[extern "url_address"] opaque Url.address (u : @& Url) : UInt64
@[extern "counter_address"] opaque Counter.address (c : @& Counter) : UInt64

@[export url_address] def urlAddress (u : Url) : UInt64 := u.address
@[export counter_address] def counterAddress (c : Counter) : UInt64 := c.address
@[export counter_addresses] def counterAddresses (a b : Counter) : UInt64 × UInt64 := (a.address, b.address)
@[export counter_some] def counterSome (c : Counter) : Option Counter := some c
@[export counter_in_array] def counterInArray (c : Counter) : Array Counter := #[c]
@[export counter_ignored] def counterIgnored (_c : Counter) (k : UInt8) : UInt8 := k + 1
@[export tally_of] def Tally.of (c : Counter) : Tally := { label := "lent", counter := c }
/-- `c.value` added up `times` times, by recursion over the lent value. -/
@[export counter_value_times] def valueTimes (c : Counter) : Nat → Nat
  | 0 => 0
  | n + 1 => c.value + valueTimes c n

/-! A Rust value that holds a `Nat`, which is `Send` and `Sync`: a counter with no overflow.
A Rust function returns it, so it may be kept for every thread. -/

structure BigCounter where
  n : Nat

@[extern "big_counter_zero"] def BigCounter.zero : BigCounter := ⟨0⟩
@[extern "big_counter_add"] def BigCounter.add (c : BigCounter) (k : @& Nat) : BigCounter := ⟨c.n + k⟩
@[extern "big_counter_value"] def BigCounter.value (c : @& BigCounter) : Nat := c.n

theorem BigCounter.add_value (c : BigCounter) (k : Nat) : (c.add k).value = c.value + k := rfl

@[export big_counter_count] def BigCounter.count (k : Nat) (times : Nat) : BigCounter :=
  times.fold (fun _ _ c => c.add k) BigCounter.zero
@[export big_counter_add] def bigCounterAdd (c : BigCounter) (k : Nat) : BigCounter := c.add k
@[export big_counter_value] def bigCounterValue (c : BigCounter) : Nat := c.value
@[export big_counter_zero_value] def bigCounterZeroValue (k : Nat) : Nat := (BigCounter.zero.add k).value
