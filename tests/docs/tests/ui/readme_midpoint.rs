inlean::lean! {
    @[export midpoint]
    def midpoint (lo hi : UInt32) : UInt32 := (lo + hi) / 2

    theorem midpoint_ge (lo hi : UInt32) (h : lo <= hi) : lo <= midpoint lo hi := by
      grind [midpoint]

    theorem midpoint_le (lo hi : UInt32) (h : lo <= hi) : midpoint lo hi <= hi := by
      grind [midpoint]
}

fn main() {}
