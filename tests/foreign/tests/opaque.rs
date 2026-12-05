//! Bound declarations over opaque types, which have no model: `Url` is `opaque Url : Type`,
//! and `Token` is declared with Lean's `NonemptyType` idiom, so that a Rust function can
//! return one. A lent value reaches the Rust function as a reference into the Lean object; an
//! owned one that Lean holds the only reference to is moved out of it.

use inlean::Nat;
use inlean_foreign::lean::*;
use inlean_foreign::{counts, since, Counts, Token, Url};

fn scenario(what: &str, f: impl Fn()) {
    let start = counts();
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

fn counting<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let start = counts();
    let out = f();
    (out, since(start))
}

#[test]
fn methods_on_a_plain_opaque_type() {
    scenario("url", || {
        assert_eq!(url_host(Url::new("https://example.org/a/b")), "example.org");
        assert_eq!(url_host(Url::new("no scheme")), "");
        assert_eq!(url_host_len(Url::new("https://example.org/a")), Nat::from(11u8));
        assert_eq!(url_into_text(Url::new("https://a")), "https://a");
        let urls = vec![Url::new("https://a.org/x"), Url::new("http://b.net"), Url::new("")];
        assert_eq!(url_hosts(&urls), vec!["a.org".to_owned(), "b.net".to_owned(), String::new()]);
        let (u, host) = url_keep_host(Url::new("https://c.io/"));
        assert_eq!((u, host.as_str()), (Url::new("https://c.io/"), "c.io"));
    });
}

#[test]
fn an_opaque_type_that_rust_functions_return() {
    scenario("token", || {
        assert_eq!(token_parse("  x "), Token::new("x"));
        assert_eq!(token_trimmed("\ty\n"), "y");
        assert_eq!(token_all(vec![" a".to_owned(), "b ".to_owned()]), vec![Token::new("a"), Token::new("b")]);
        assert_eq!(token_all(Vec::<String>::new()), Vec::<Token>::new());
        assert_eq!(token_append(Token::new("ab"), "cd"), Token::new("abcd"));
        assert_eq!(token_texts(vec![Token::new("p"), Token::new("q")]), vec!["p".to_owned(), "q".to_owned()]);
    });
}

/// A bound declaration with no parameters that returns an opaque type of the `NonemptyType`
/// idiom, and an export that is itself such a constant.
#[test]
fn a_constant_of_an_opaque_type() {
    assert_eq!(shared_name(0), "made in Rust");
    assert_eq!(shared_made(), inlean_foreign::Shared("made in Rust".to_owned()));
    assert_eq!(shared_made(), shared_made());
}

#[test]
fn lent_and_owned_opaque_values() {
    scenario("discipline", || {
        // Lent to `Url::host`: no clone, and Lean drops the value it was given.
        let (_, c) = counting(|| url_host(Url::new("https://a.org")));
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 1 });
        // The caller keeps it: lent to the export and from there to `Url::host`, which only
        // reads it. Nothing is cloned.
        let kept = Url::new("https://a.org");
        let (host, c) = counting(|| url_host(&kept));
        assert_eq!(host, "a.org");
        assert_eq!(c, Counts::default());
        // Lent and kept for the result: cloned once, on the way out.
        let (pair, c) = counting(|| url_keep_host(&kept));
        assert_eq!(pair, (Url::new("https://a.org"), "a.org".to_owned()));
        drop(pair);
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(kept.text, "https://a.org");
        // Given up to `Url::into_text`, which takes the text out of the moved value.
        let u = Url::new(&"long".repeat(20));
        let p = u.text.as_ptr();
        let (text, c) = counting(|| url_into_text(u));
        assert_eq!(text.as_ptr(), p, "the buffer moved through Lean into the result");
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 1 });
        // Moved into Lean, out of the object into `Token::append`, and back.
        let t = Token::new("abc");
        let (t, c) = counting(|| token_append(t, "def"));
        assert_eq!(t, Token::new("abcdef"));
        assert_eq!(c, Counts::default());
        // Lent while Lean also keeps it for the result: still no clone for the lend; the
        // value comes out moved.
        let (pair, c) = counting(|| url_keep_host(Url::new("https://k.org/")));
        assert_eq!(pair.1, "k.org");
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 0 });
    });
}

/// A lent array is copied for the call: every element of an `Array Url` is cloned, and the
/// copies are dropped after it.
#[test]
fn a_lent_array_of_held_values_is_copied() {
    scenario("lent array", || {
        let urls = vec![Url::new("https://a"), Url::new("https://b"), Url::new("https://c")];
        let (hosts, c) = counting(|| url_hosts(urls));
        assert_eq!(hosts, vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]);
        assert_eq!(c, Counts { creates: 3, clones: 3, drops: 6 });
    });
}
