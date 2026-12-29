inlean::lean! {
    @[export apply]
    def apply {a b : Type} (f : a -> b) (x : a) : b := f x
}

fn main() {}
