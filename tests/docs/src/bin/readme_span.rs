inlean::lean! {
    structure Span where
      start : UInt32
      stop : UInt32
      ordered : start <= stop

    @[export span]
    def span (start stop : UInt32) : Option Span :=
      if h : start <= stop then some { start, stop, ordered := h } else none

    @[export length]
    def length (s : Span) : UInt32 := s.stop - s.start

    theorem length_le (s : Span) : length s <= s.stop := by
      grind [length, s.ordered]
}

fn main() {
    let s = span(3, 10).unwrap();
    println!("{}", length(&s));         // 7
    println!("{:?}", span(10, 3));      // None
    println!("{:?}", s.into_parts());   // (3, 10)
}
