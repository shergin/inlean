inlean::lean! {
    @[export ok_fn]
    def okFn (x : UInt8) : UInt8 := x

    def broken (x : UInt8) : UInt8 := := x
}

fn main() {}
