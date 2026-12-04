inlean::lean! {
    @[export nat_succ]
    def natSucc (n : Nat) : UInt32 := (n + 1).toUInt32
}

fn main() {}
