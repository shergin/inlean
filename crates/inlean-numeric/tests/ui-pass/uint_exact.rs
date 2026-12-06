// The same calls compile when the width is 64 bits for each limb. Being a `pass` case, it also
// makes trybuild build the `compile_fail` cases rather than only check them, which a
// post-monomorphization error needs.
use inlean::Primitive;
use inlean_numeric::ruint_1::{ruint, Uint};

fn main() {
    let limbs = Uint::<192, 3>::to_lean(&ruint::Uint::<192, 3>::MAX);
    assert_eq!(Uint::<192, 3>::from_lean(limbs), ruint::Uint::<192, 3>::MAX);
}
