// An opaque type with no Rust type, in a field of a structure of the block.
inlean::lean! {
    opaque Url : Type

    structure Route where
      url : Url
      weight : UInt32

    @[export route_weight]
    def routeWeight (r : Route) : UInt32 := r.weight
}

fn main() {}
