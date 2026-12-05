inlean::lean! {
    @[export seven_bits]
    def sevenBits (x : UInt8) : BitVec 7 := BitVec.ofNat 7 x.toNat
}

fn main() {}
