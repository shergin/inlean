inlean::lean! {
    structure Digest where
      hash : UInt64
      odd : hash % 2 = 1

    @[export digest]
    def digest (d : Digest) : UInt64 := d.hash
}

fn main() {}
