inlean::lean! {
    import Std.Data.HashMap

    structure Registry (t : Type) where
      entries : Std.HashMap String t
      fallback : t

    @[export fallback_of]
    def fallbackOf (r : Registry String) : String := r.fallback
}

fn main() {}
