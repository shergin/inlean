// `Cargo.toml` of this crate names no Rust type for the opaque `Url`.
inlean::lean! {
    opaque Url : Type

    @[export url_keep]
    def urlKeep (u : Url) : Url := u
}

fn main() {}
