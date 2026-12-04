//! Runtime support for Rust code generated from Lean by `inlean`.
//!
//! Generated code calls into this crate for every primitive that Lean implements in its C
//! runtime. Each function here is a port of the C function of the same name in Lean's
//! `lean.h`, minus the `lean_` prefix and split into one module per type:
//! `lean_uint32_shift_left` is [`scalar::uint32::shift_left`].
//!
//! This crate is an implementation detail of `inlean`. Its API follows Lean's runtime, not
//! Rust conventions, and changes with the pinned Lean release.

pub mod scalar;

/// Lean's `unreachable` instruction: a point the Lean compiler proved cannot be reached.
#[cold]
#[inline(never)]
pub fn unreachable() -> ! {
    panic!("inlean: reached code Lean marked unreachable")
}

/// A Lean `Char` as a Rust `char`. Lean's `Char` carries a proof that it is a Unicode
/// scalar value, so a failure here is a bug in the translation, not in the caller.
#[inline]
pub fn char_of_u32(value: u32) -> char {
    match char::from_u32(value) {
        Some(c) => c,
        None => panic!("inlean: Lean returned an invalid Char: {value:#x}"),
    }
}
