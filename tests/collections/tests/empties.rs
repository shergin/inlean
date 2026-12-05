//! Empty tables that Lean takes for one value list alike after the same insertions: those of
//! two instantiations that spell one type differently, and one made by a declaration written
//! by hand. The block proves the listings equal; here they are.

use inlean_collections::empties::*;

#[test]
fn empties_of_one_type_list_alike() {
    for n in [0u64, 1, 8, 64, 1000] {
        let (a, (b, hand)) = empties_maps(n);
        assert_eq!(a.len() as u64, n);
        assert_eq!(a, b, "two spellings, {n} entries");
        assert_eq!(a, hand, "a declaration by hand, {n} entries");
        let (a, (b, hand)) = empties_sets(n);
        assert_eq!(a.len() as u64, n);
        assert_eq!(a, b, "two spellings, {n} elements");
        assert_eq!(a, hand, "a declaration by hand, {n} elements");
        assert!(empties_same(n), "what `listings_agree` says, {n}");
    }
}
