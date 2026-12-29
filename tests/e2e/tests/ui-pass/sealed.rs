//! A structure that carries a proof expands without a warning, also when nothing uses its
//! methods, next to types and imports of the same module.
#![deny(warnings)]

use std::collections::HashMap;

inlean::lean! {
    structure Unit8 where
      name : String

    structure Range where
      lo : UInt32
      hi : UInt32
      unit : Unit8
      ok : lo <= hi

    @[export point]
    def point (x : UInt32) (name : String) : Range :=
      { lo := x, hi := x, unit := { name := name }, ok := UInt32.le_refl x }

    @[export width]
    def width (r : Range) : UInt32 := r.hi - r.lo
}

mod inner {
    inlean::lean! {
        structure Never where
          n : Nat
          h : 0 < n

        @[export never]
        def never (p : Never) : Nat := p.n
    }
}

fn main() {
    let ranges = HashMap::from([(1, point(1, "m"))]);
    assert_eq!(width(&ranges[&1]), 0);
}
