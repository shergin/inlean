inlean::lean! {
    import Std.Data.HashMap

    @[export single]
    def single {t : Type} (key : String) (x : t) : Std.HashMap String t := {(key, x)}
}

fn main() {}
