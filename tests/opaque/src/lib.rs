//! End-to-end tests of opaque types: this crate's `Cargo.toml` names Rust types for the types
//! the block declares as `opaque Name : Type`, and Lean carries the Rust values themselves.
//! Every type here counts the values made, cloned and dropped on the current thread, so that
//! the tests can check that each value is dropped exactly once. The assertions are in `tests/`.

use std::cell::Cell;
use std::rc::Rc;

/// What the counted types of this crate did on the current thread.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Values made, by a constructor or by `clone`.
    pub creates: usize,
    /// Values made by `clone`.
    pub clones: usize,
    pub drops: usize,
}

thread_local! {
    static COUNTS: Cell<Counts> = const { Cell::new(Counts { creates: 0, clones: 0, drops: 0 }) };
}

/// The counts so far on this thread.
pub fn counts() -> Counts {
    COUNTS.with(Cell::get)
}

fn update(f: impl FnOnce(&mut Counts)) {
    COUNTS.with(|c| {
        let mut counts = c.get();
        f(&mut counts);
        c.set(counts);
    });
}

fn created() {
    update(|c| c.creates += 1);
}

fn cloned() {
    update(|c| {
        c.creates += 1;
        c.clones += 1;
    });
}

fn dropped() {
    update(|c| c.drops += 1);
}

/// The counts since `start`.
pub fn since(start: Counts) -> Counts {
    let now = counts();
    Counts { creates: now.creates - start.creates, clones: now.clones - start.clones, drops: now.drops - start.drops }
}

/// A URL as a library would have it: a string on the heap, whose buffer shows whether a value
/// was moved or copied.
#[derive(Debug, PartialEq)]
pub struct Url(pub String);

impl Url {
    pub fn new(text: &str) -> Url {
        created();
        Url(text.to_owned())
    }
}

impl Clone for Url {
    fn clone(&self) -> Url {
        cloned();
        Url(self.0.clone())
    }
}

impl Drop for Url {
    fn drop(&mut self) {
        dropped();
    }
}

/// A value aligned to 16 bytes, more than the runtime's blocks are.
#[derive(Debug, PartialEq)]
pub struct Wide {
    pub n: u128,
    pub text: String,
}

impl Wide {
    pub fn new(n: u128, text: &str) -> Wide {
        created();
        Wide { n, text: text.to_owned() }
    }
}

impl Clone for Wide {
    fn clone(&self) -> Wide {
        cloned();
        Wide { n: self.n, text: self.text.clone() }
    }
}

impl Drop for Wide {
    fn drop(&mut self) {
        dropped();
    }
}

/// A zero-sized value. The private field keeps it from being made without being counted.
#[derive(Debug, PartialEq)]
pub struct Zst(());

impl Zst {
    pub fn new() -> Zst {
        created();
        Zst(())
    }
}

impl Default for Zst {
    fn default() -> Zst {
        Zst::new()
    }
}

impl Clone for Zst {
    fn clone(&self) -> Zst {
        cloned();
        Zst(())
    }
}

impl Drop for Zst {
    fn drop(&mut self) {
        dropped();
    }
}

/// What a [`SharedNode`] points to.
#[derive(Debug)]
pub struct Node {
    pub name: String,
}

/// A generic type, which `Cargo.toml` can only name through an alias.
pub type SharedNode = Rc<Node>;

/// The text on which `Fragile::clone` panics.
pub const PANIC: &str = "PANIC";

/// A value whose `clone` panics on the marker [`PANIC`]: a stand-in for a user's `Clone` that
/// fails, which must not leave Lean objects or Rust values behind.
#[derive(Debug, PartialEq)]
pub struct Fragile(pub String);

impl Fragile {
    pub fn new(text: &str) -> Fragile {
        created();
        Fragile(text.to_owned())
    }
}

impl Clone for Fragile {
    fn clone(&self) -> Fragile {
        assert_ne!(self.0, PANIC, "clone of the marker");
        cloned();
        Fragile(self.0.clone())
    }
}

impl Drop for Fragile {
    fn drop(&mut self) {
        dropped();
    }
}

/// The Rust value Lean carries for the opaque `Token`.
#[derive(Debug, PartialEq)]
pub struct Token(pub u64);

impl Token {
    pub fn new(id: u64) -> Token {
        created();
        Token(id)
    }
}

impl Clone for Token {
    fn clone(&self) -> Token {
        cloned();
        Token(self.0)
    }
}

impl Drop for Token {
    fn drop(&mut self) {
        dropped();
    }
}

/// The crate's own type for `Token` at the boundary, over the opaque [`Token`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenId(pub u64);

pub struct TokenPrimitive;

impl inlean::Primitive for TokenPrimitive {
    type Lean = Token;
    type Rust = TokenId;

    fn to_lean(value: &TokenId) -> Token {
        Token::new(value.0)
    }

    fn from_lean(token: Token) -> TokenId {
        TokenId(token.0)
    }
}

pub mod lean {
    inlean::lean_file!("lean/opaque.lean");
}
