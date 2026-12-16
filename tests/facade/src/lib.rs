//! End-to-end tests of the `lean` crate: every block here is written with `lean::` and this crate
//! does not depend on `inlean`, so each kind of code a block expands to is compiled once in a
//! crate that cannot name `::inlean`. The blocks are kept small: the semantics are tested in
//! the other crates. The assertions are in `tests/`. `src/bin/` holds the example of the `lean`
//! crate's README, which `tests/docs.rs` checks as `tests/docs` checks the other documents.

/// Fixed-width scalars only, for which a block generates safe Rust and no object runtime.
pub mod scalars {
    lean::lean! {
        @[export midpoint]
        def midpoint (lo hi : UInt32) : UInt32 := lo + (hi - lo) / 2

        theorem midpoint_ge (lo hi : UInt32) (h : lo <= hi) : lo <= midpoint lo hi := by
          grind [midpoint]

        @[export clamp_add]
        def clampAdd (a b : UInt8) : UInt8 := if a.toNat + b.toNat < 256 then a + b else 255
    }
}

/// Values of the object runtime: strings, arrays, `Nat` and `Int`, a structure and an inductive
/// type that become a Rust struct and enum, `Option` and `Except`.
pub mod objects {
    lean::lean! {
        inductive Priority where
          | low | high

        structure Job where
          title : String
          priority : Priority
          minutes : Nat

        inductive Shape where
          | dot
          | rect (w h : Nat)

        @[export greet]
        def greet (name : String) : String := "hello, " ++ name

        @[export urgent]
        def urgent (js : Array Job) : Array String :=
          (js.filter (fun j => match j.priority with | .high => true | .low => false)).map (fun j => j.title)

        @[export total_minutes]
        def totalMinutes (js : Array Job) : Nat := js.foldl (fun s j => s + j.minutes) 0

        @[export lengthen]
        def lengthen (j : Job) (by_ : Nat) : Job := { j with minutes := j.minutes + by_ }

        @[export area]
        def area : Shape -> Nat
          | .dot => 0
          | .rect w h => w * h

        @[export square]
        def square (n : Nat) : Shape := .rect n n

        @[export nat_pow]
        def natPow (b e : Nat) : Nat := b ^ e

        @[export int_diff]
        def intDiff (a b : Int) : Int := a - b

        @[export first_long]
        def firstLong (xs : Array String) (n : Nat) : Option String := xs.find? (fun s => s.length >= n)

        @[export parse_digits]
        def parseDigits (s : String) : Except String Nat :=
          if s.isEmpty then .error "empty"
          else if s.all Char.isDigit then .ok s.toNat!
          else .error s!"not a number: {s}"
    }
}

/// The raw-string form, with Unicode in names, notation and a string literal.
pub mod unicode {
    lean::lean!(r#"
/-- `xs` with each element doubled, as `Nat`s. -/
@[export doubled]
def doubled (xs : Array UInt32) : Array Nat := xs.map (fun x ↦ 2 * x.toNat)

@[export cafe]
def café (n : Nat) : String := "café × " ++ toString n ++ " → ☕"

theorem doubled_size (xs : Array UInt32) : (doubled xs).size = xs.size := by
  simp [doubled]

theorem doubled_even : ∀ (xs : Array UInt32) (i : Nat) (h : i < (doubled xs).size),
    (doubled xs)[i] % 2 = 0 := by
  intro xs i h
  simp [doubled]
"#);
}

/// The form that reads the block from a file, relative to this crate's `Cargo.toml`.
pub mod file {
    lean::lean_file!("lean/facade.lean");
}

/// The macro brought in by `use`, and called unqualified.
pub mod imported {
    use lean::lean;

    lean! {
        @[export succ_nat]
        def succNat (n : Nat) : Nat := n + 1

        @[export pair_sum]
        def pairSum (p : Prod UInt64 UInt64) : UInt64 := p.1 + p.2
    }
}

/// Rust's collections, from `import Inlean`.
pub mod collections {
    lean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap String UInt64
instantiate Vec UInt64

@[export stock_value]
def stockValue (stock : HashMap String UInt64) (price : UInt64) : UInt64 :=
  stock.fold (fun sum _ count => sum + count * price) 0

@[export in_stock]
def inStock (stock : HashMap String UInt64) : HashMap String UInt64 :=
  stock.filter fun _ count => count > 0

@[export evens]
def evens (v : Vec UInt64) : Vec UInt64 := (v.filter (· % 2 == 0)).map (· / 2)

theorem evens_size (v : Vec UInt64) : (evens v).size ≤ v.size := by
  simp [evens, Array.size_filter_le]
"#);
}

/// The Rust value of `opaque Url : Type`, named under `[package.metadata.inlean.opaque]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Url(pub String);

impl Url {
    /// The Rust function behind `Url.host`, named under `[package.metadata.inlean.trusted]`.
    pub fn host(&self) -> String {
        self.0.split("://").nth(1).unwrap_or("").split('/').next().unwrap_or("").to_owned()
    }
}

/// The crate's own point, in place of the `Point` the block declares: it crosses through
/// [`PointPrimitive`], named under `[package.metadata.inlean.types]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pt(pub i64, pub i64);

pub struct PointPrimitive;

impl lean::Primitive for PointPrimitive {
    type Lean = tables::Point;
    type Rust = Pt;

    fn to_lean(p: &Pt) -> tables::Point {
        tables::Point { x: p.0 as u32, y: p.1 as u32 }
    }

    fn from_lean(p: tables::Point) -> Pt {
        Pt(p.x as i64, p.y as i64)
    }
}

/// The tables of `Cargo.toml`: an opaque type, a trusted Rust function and a primitive type.
pub mod tables {
    lean::lean!(r#"
opaque Url : Type

@[extern "url_host"] opaque Url.host (u : @& Url) : String

@[export host]
def host (u : Url) : String := u.host

@[export pick]
def pick (a b : Url) (first : Bool) : Url := if first then a else b

structure Point where
  x : UInt32
  y : UInt32

@[export mid]
def mid (a b : Point) : Point := { x := (a.x + b.x) / 2, y := (a.y + b.y) / 2 }
"#);
}
