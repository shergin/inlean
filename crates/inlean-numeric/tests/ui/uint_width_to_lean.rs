use inlean::Primitive;
use inlean_numeric::ruint_1::{ruint, Uint};

fn main() {
    let _ = Uint::<160, 3>::to_lean(&ruint::Uint::<160, 3>::ZERO);
}
