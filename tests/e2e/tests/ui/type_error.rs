inlean::lean! {
    @[export mismatch]
    def mismatch (x : UInt8) : UInt16 :=
      x + true
}

fn main() {}
