inlean::lean! {
    axiom everything_is_zero (x : UInt8) : x = 0

    @[export id8]
    def id8 (x : UInt8) : UInt8 := x

    theorem id8_zero (x : UInt8) : id8 x = 0 := everything_is_zero (id8 x)
}

fn main() {}
