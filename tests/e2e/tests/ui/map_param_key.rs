inlean::lean! {
    import Std.Data.HashMap

    structure Index (k : Type) [BEq k] [Hashable k] where
      entries : Std.HashMap k Nat

    @[export index_size]
    def indexSize (i : Index String) : Nat := i.entries.size
}

fn main() {}
