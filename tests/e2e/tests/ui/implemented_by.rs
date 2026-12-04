inlean::lean! {
    def fastImpl (x : UInt32) : UInt32 := x + 2

    @[implemented_by fastImpl]
    def slow (x : UInt32) : UInt32 := x + 1

    @[export call_slow]
    def callSlow (x : UInt32) : UInt32 := slow x
}

fn main() {}
