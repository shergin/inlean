inlean::lean! {
    @[export odd_width]
    def oddWidth (x : BitVec 100) : BitVec 100 := x + 1
}

fn main() {}
