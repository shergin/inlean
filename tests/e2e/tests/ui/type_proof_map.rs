inlean::lean! {
    import Std.Data.HashMap

    structure Counts where
      byName : Std.HashMap String Nat
      some : 0 < byName.size

    @[export names]
    def names (c : Counts) : Nat := c.byName.size
}

fn main() {}
