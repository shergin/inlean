//! A primitive type of the crate over an opaque type: `Cargo.toml` names `crate::Token` as the
//! Rust value Lean carries for the opaque `Token`, and `crate::TokenPrimitive` as the type that
//! stands for it at the boundary, so that functions take and return `TokenId`.

use inlean_opaque::lean::*;
use inlean_opaque::{counts, since, Counts, TokenId};

fn balanced(what: &str, f: impl Fn()) {
    let start = counts();
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

#[test]
fn the_crate_type_crosses_through_the_opaque_value() {
    balanced("keep", || {
        let start = counts();
        let got: TokenId = token_keep(TokenId(7));
        assert_eq!(got, TokenId(7));
        // `to_lean` makes one `Token`, which Lean carries and `from_lean` takes back.
        assert_eq!(since(start), Counts { creates: 1, clones: 0, drops: 1 });
        assert_eq!(token_keep(&TokenId(8)), TokenId(8));
    });
    balanced("held twice", || {
        let start = counts();
        assert_eq!(token_twice(TokenId(3)), vec![TokenId(3), TokenId(3)]);
        assert_eq!(since(start), Counts { creates: 2, clones: 1, drops: 2 });
    });
}
