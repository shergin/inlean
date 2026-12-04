//! Generated code must not trigger warnings in the user's crate: the user cannot silence them.
#![deny(warnings)]

inlean::lean! {
    -- The second parameter is overwritten by the tail call and never read.
    @[export unread]
    partial def unread (n : UInt64) (k : UInt64) : UInt64 :=
      if n == 0 then 0 else unread (n - 1) 5

    -- Calls nothing in the runtime.
    @[export ident8]
    def ident8 (x : UInt8) : UInt8 := x

    @[export uses_all]
    def usesAll (a : UInt8) (b : Bool) (c : Char) : UInt8 :=
      if b && c == 'x' then a else 0
}

// Generated structs, enums and their conversions, used by value and nested.
inlean::lean! {
    structure Pt where
      x : UInt32
      w : Float
      tag : String

    inductive Col
      | red
      | green

    @[export pt_sum]
    def ptSum (p : Pt) (c : Col) : UInt32 := match c with
      | .red => p.x
      | .green => p.x + 1

    @[export mk_pt]
    def mkPt (x : UInt32) : Array Pt := #[{ x := x, w := 1.5, tag := "t" }]
}

fn main() {
    assert_eq!(pt_sum(&Pt { x: 3, w: 0.0, tag: String::new() }, &Col::Green), 4);
    assert_eq!(mk_pt(2)[0].x, 2);
    assert_eq!(unread(3, 1), 0);
    assert_eq!(uses_all(7, true, 'x'), 7);
    assert_eq!(ident8(9), 9);
}
