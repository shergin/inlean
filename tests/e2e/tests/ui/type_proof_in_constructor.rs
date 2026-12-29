inlean::lean! {
    inductive Shape where
      | circle (r : Nat) (h : 0 < r)
      | dot

    @[export radius]
    def radius (s : Shape) : Nat := match s with
      | .circle r _ => r
      | .dot => 0
}

fn main() {}
