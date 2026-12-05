inlean::lean! {
    @[export any_width]
    def anyWidth (w : Nat) (x : BitVec w) : Nat := x.toNat + w
}

fn main() {}
