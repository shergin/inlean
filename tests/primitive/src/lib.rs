//! End-to-end tests of `inlean::Primitive`: this crate's `Cargo.toml` names its own types for
//! `BitVec 256`, `Nat`, a structure of the block and others, standing in for a third-party library.
//! The assertions are in `tests/`.

// Lets `Cargo.toml` name a primitive by an absolute path, as it would one of another crate.
extern crate self as inlean_primitive;

/// A 256-bit unsigned integer as a library would have it: four limbs, least significant first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct U256(pub [u64; 4]);

pub struct U256Primitive;

impl inlean::Primitive for U256Primitive {
    type Lean = [u64; 4];
    type Rust = U256;

    fn to_lean(value: &U256) -> [u64; 4] {
        value.0
    }

    fn from_lean(limbs: [u64; 4]) -> U256 {
        U256(limbs)
    }
}

/// A number of 64 bits, in place of `BitVec 128`: narrower than its Lean type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Narrow(pub u64);

/// The text of the panic of [`NarrowPrimitive`] at a Lean value that no [`Narrow`] is.
pub const TOO_WIDE: &str = "the number has more than 64 bits";

pub struct NarrowPrimitive;

impl inlean::Primitive for NarrowPrimitive {
    type Lean = u128;
    type Rust = Narrow;

    fn to_lean(value: &Narrow) -> u128 {
        value.0 as u128
    }

    /// Stops at a number that does not fit, and never returns another in its place.
    fn from_lean(value: u128) -> Narrow {
        Narrow(u64::try_from(value).expect(TOO_WIDE))
    }
}

/// An arbitrary-precision natural number of another library, as its limbs. Zero limbs at the end
/// do not change the number, and two values that are the same number are equal.
#[derive(Clone, Debug, Default)]
pub struct Big(pub Vec<u64>);

impl PartialEq for Big {
    fn eq(&self, other: &Big) -> bool {
        self.limbs() == other.limbs()
    }
}

impl Eq for Big {}

impl Big {
    /// The limbs without the zeros at the end.
    pub fn limbs(&self) -> &[u64] {
        let len = self.0.iter().rposition(|&limb| limb != 0).map_or(0, |last| last + 1);
        &self.0[..len]
    }

    pub fn from_u64(value: u64) -> Big {
        Big(if value == 0 { vec![] } else { vec![value] })
    }
}

pub struct BigPrimitive;

impl inlean::Primitive for BigPrimitive {
    type Lean = inlean::Nat;
    type Rust = Big;

    fn to_lean(value: &Big) -> inlean::Nat {
        inlean::Nat::from_limbs(&value.0)
    }

    fn from_lean(nat: inlean::Nat) -> Big {
        Big(nat.to_limbs())
    }
}

/// A point type of the crate's own, in place of the structure the block generates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pt {
    pub x: u32,
    pub y: u32,
}

pub struct PointPrimitive;

impl inlean::Primitive for PointPrimitive {
    type Lean = lean::Point;
    type Rust = Pt;

    fn to_lean(p: &Pt) -> lean::Point {
        lean::Point { x: p.x, y: p.y }
    }

    fn from_lean(p: lean::Point) -> Pt {
        Pt { x: p.x, y: p.y }
    }
}

/// A label of the crate's own, in place of the generated `Tag`, whose conversions panic on
/// the marker [`PANIC`]: a stand-in for a user's conversion that fails half way through a
/// value, which must not leave Lean objects behind. The panics on the way into Lean break the
/// contract of `Primitive` on purpose: this is what happens then.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label(pub String);

/// The text on which every conversion of [`Label`] panics.
pub const PANIC: &str = "PANIC";

pub struct TagPrimitive;

impl inlean::Primitive for TagPrimitive {
    type Lean = lean::Tag;
    type Rust = Label;

    fn to_lean(value: &Label) -> lean::Tag {
        assert_ne!(value.0, PANIC, "to_lean of the marker");
        lean::Tag { text: value.0.clone() }
    }

    fn into_lean(value: Label) -> lean::Tag {
        assert_ne!(value.0, PANIC, "into_lean of the marker");
        lean::Tag { text: value.0 }
    }

    fn from_lean(value: lean::Tag) -> Label {
        assert_ne!(value.text, PANIC, "from_lean of the marker");
        Label(value.text)
    }
}

/// A ticket number of the crate's own, in place of the generated `Ticket`, a structure of one
/// `UInt64` field that Lean passes as that `UInt64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TicketNo(pub u64);

pub struct TicketPrimitive;

impl inlean::Primitive for TicketPrimitive {
    type Lean = lean::Ticket;
    type Rust = TicketNo;

    fn to_lean(value: &TicketNo) -> lean::Ticket {
        lean::Ticket { id: value.0 }
    }

    fn from_lean(value: lean::Ticket) -> TicketNo {
        TicketNo(value.id)
    }
}

pub mod lean {
    inlean::lean_file!("lean/primitive.lean");
}

/// The sum of the size of `v` and two numbers: a function that the crate trusts, which takes and
/// returns the crate's type for `Nat`.
pub fn add_sizes(v: &[U256], n: Big, k: &Big) -> Big {
    let mut limbs = n.0;
    for mut carry in [v.len() as u64].into_iter().chain(k.limbs().first().copied()) {
        for limb in &mut limbs {
            let (sum, over) = limb.overflowing_add(carry);
            (*limb, carry) = (sum, over as u64);
        }
        if carry != 0 {
            limbs.push(carry);
        }
    }
    Big(limbs)
}

/// Collections of `import Inlean` over the crate's types.
pub mod collections {
    inlean::lean_file!("lean/collections.lean");
}
