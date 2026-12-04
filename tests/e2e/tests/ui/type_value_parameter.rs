inlean::lean! {
    structure Vec3 (n : Nat) where
      xs : Array Float

    @[export vec_len]
    def vecLen (v : Vec3 3) : Nat := v.xs.size
}

fn main() {}
