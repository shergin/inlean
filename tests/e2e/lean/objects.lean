/-
Functions over heap objects (`Nat`, structures, lists, closures), checked against Lean by
`tests/differential_objects.rs` and translated by `lean_file!` in `src/lib.rs`.
Every exported name is also the name of the Rust function.
-/

-- `Nat` arithmetic, recursion and loops.

@[export o_factorial]
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

@[export o_fib]
def fib (n : Nat) : Nat :=
  go n 0 1
where
  go : Nat → Nat → Nat → Nat
    | 0, a, _ => a
    | k + 1, a, b => go k b (a + b)

@[export o_gcd]
def gcdExport (a b : Nat) : Nat := Nat.gcd a b

@[export o_digit_sum]
partial def digitSum (n acc : Nat) : Nat :=
  if n == 0 then acc else digitSum (n / 10) (acc + n % 10)

@[export o_arith]
def arith (a b : Nat) : Nat :=
  (a * b + a / (b + 1) + a % (b + 1)) ^^^ (a - b) + (a &&& b) + (a ||| b) + (a <<< 3) + (b >>> 2)

@[export o_pow_mod]
def powMod (a e m : Nat) : Nat := a ^ (e % 64) % (m + 1)

@[export o_log2] def log2Export (n : Nat) : Nat := Nat.log2 n

@[export o_cmp]
def cmp (a b : Nat) : UInt8 :=
  if a < b then 0 else if a == b then 1 else 2

-- Mutual recursion over `Nat`.

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

@[export o_is_even] def isEvenExport (n : Nat) : Bool := isEven (n % 500)

-- Structures, `Option`, `Prod` and `List`, used inside the functions.

structure Stats where
  sum : Nat
  count : Nat
  largest : Nat

def stats (xs : List Nat) : Stats :=
  xs.foldl (fun s x => { sum := s.sum + x, count := s.count + 1, largest := max s.largest x }) ⟨0, 0, 0⟩

@[export o_stats]
def statsExport (n seed : Nat) : Nat :=
  let xs := (List.range (n % 200)).map (fun i => (i * seed + 7) % 100003)
  let s := stats xs
  s.sum * 1000000000 + s.count * 1000000 + s.largest

def safeDiv (a b : Nat) : Option Nat := if b == 0 then none else some (a / b)

@[export o_safe_div]
def safeDivExport (a b : Nat) : Nat :=
  match safeDiv a b with
  | some q => q + 1
  | none => 0

def swapSum (p : Nat × Nat) : Nat × Nat := (p.2 + p.1, p.1)

@[export o_pairs]
def pairs (a b : Nat) : Nat :=
  let p := swapSum (swapSum (a, b))
  p.1 * 3 + p.2

@[export o_list_ops]
def listOps (n k : Nat) : Nat :=
  let xs := (List.range (n % 100)).map (· * k)
  let ys := xs.filter (fun x => x % 3 == 0)
  let zs := ys.reverse.zip xs
  zs.foldl (fun acc (p : Nat × Nat) => acc + p.1 * 2 + p.2) (xs.length + ys.length)

-- Closures: partial application, a function returning a function, composition.

def adder (k : Nat) : Nat → Nat := fun x => x + k

@[export o_apply_later]
def applyLater (k x : Nat) : Nat :=
  let f := adder k
  let g := f ∘ f ∘ adder (k * 2)
  g x + (List.map (Nat.add k) [x, x + 1, k]).foldl (· + ·) 0

def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

@[export o_twice]
def twiceExport (k x : Nat) : Nat := twice (twice (fun y => y * k + 1)) x

-- Constants: a list and a big number, computed once.

def table : List Nat := [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880]

def big : Nat := 2 ^ 200 + 12345

@[export o_table]
def tableLookup (i : Nat) : Nat := table.getD (i % 12) 0 + big % (i + 1)

@[export o_big] def bigExport : Nat := big

-- Mixed scalar and `Nat` parameters and results; a borrowed `Nat`.

@[export o_mixed]
def mixed (x : UInt32) (n : Nat) (b : Bool) : UInt64 :=
  if b then n.toUInt64 + x.toUInt64 else (n >>> x.toNat).toUInt64

@[export o_of_scalars]
def ofScalars (a : UInt64) (b : UInt8) (c : USize) : Nat :=
  a.toNat * b.toNat + c.toNat

-- Lean refuses `@&` on an exported function's parameters, so the borrowing function is an
-- internal one.
def borrowedImpl (n : @& Nat) (m : @& Nat) : Nat := n.log2 + n % 7 + m

@[export o_borrowed]
def borrowed (n m : Nat) : Nat := borrowedImpl n m + borrowedImpl m n

-- Float literals, which Lean builds from `Nat` values at run time.

@[export o_circle]
def circle (r : Float) : Float := 3.14159 * r * r + 0.5 - 1e-3 * r + 2.5e10

@[export o_float_of_nat]
def floatOfNat (n : Nat) : Float := n.toFloat / 3.0
