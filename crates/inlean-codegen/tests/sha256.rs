use inlean_codegen::sha256::{hex_digest, hex_digest_of_parts};

#[test]
fn standard_vectors() {
    // FIPS 180-2 / NIST examples.
    assert_eq!(hex_digest(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(hex_digest(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(
        hex_digest(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        hex_digest(b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"),
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    );
    assert_eq!(
        hex_digest(b"The quick brown fox jumps over the lazy dog"),
        "d7a8fbb307d7809469ca9abcb0082e4f8d5651e46d3cdb762d02d0bf37c9e592"
    );
}

#[test]
fn one_million_a() {
    let data = vec![b'a'; 1_000_000];
    assert_eq!(hex_digest(&data), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
}

#[test]
fn padding_boundaries() {
    // Lengths around the 55/56/64-byte padding boundaries, checked against `shasum -a 256`.
    assert_eq!(hex_digest(&[b'a'; 55]), "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318");
    assert_eq!(hex_digest(&[b'a'; 56]), "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a");
    assert_eq!(hex_digest(&[b'a'; 64]), "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb");
}

#[test]
fn output_shape() {
    let digest = hex_digest(b"inlean");
    assert_eq!(digest.len(), 64);
    assert!(digest.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()));
}

#[test]
fn parts_keep_their_boundaries() {
    assert_ne!(hex_digest_of_parts(&[b"ab", b"c"]), hex_digest_of_parts(&[b"a", b"bc"]));
    assert_ne!(hex_digest_of_parts(&[b"abc"]), hex_digest_of_parts(&[b"abc", b""]));
    assert_eq!(hex_digest_of_parts(&[b"ab", b"c"]), hex_digest_of_parts(&[b"ab", b"c"]));
    assert_ne!(hex_digest_of_parts(&[b"abc"]), hex_digest(b"abc"));
    // The encoding is documented: each part is preceded by its length as a little-endian u64.
    let mut manual = Vec::new();
    manual.extend_from_slice(&2u64.to_le_bytes());
    manual.extend_from_slice(b"ab");
    manual.extend_from_slice(&1u64.to_le_bytes());
    manual.extend_from_slice(b"c");
    assert_eq!(hex_digest_of_parts(&[b"ab", b"c"]), hex_digest(&manual));
}
