inlean::lean! {
    @[export force]
    def force (t : Thunk UInt32) : UInt32 := t.get
}

fn main() {}
