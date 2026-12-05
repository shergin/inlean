//! End-to-end tests of `inlean::Primitive`: this crate's `Cargo.toml` names its own types for
//! `BitVec 256`, `Nat` and a structure of the block, standing in for a third-party library.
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

/// An arbitrary-precision natural number of another library, as its limbs.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Big(pub Vec<u64>);

impl Big {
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
    pub x: i64,
    pub y: i64,
}

pub struct PointPrimitive;

impl inlean::Primitive for PointPrimitive {
    type Lean = lean::Point;
    type Rust = Pt;

    fn to_lean(p: &Pt) -> lean::Point {
        lean::Point { x: p.x as u32, y: p.y as u32 }
    }

    fn from_lean(p: lean::Point) -> Pt {
        Pt { x: p.x as i64, y: p.y as i64 }
    }
}

/// A label of the crate's own, in place of the generated `Tag`, whose conversions panic on
/// the marker [`PANIC`]: a stand-in for a user's conversion that fails half way through a
/// value, which must not leave Lean objects behind.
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
