inlean::lean! {
    import Inlean

    @[export same]
    def same {t : Type} (v : Inlean.Vec t) : Inlean.Vec t := v
}

fn main() {}
