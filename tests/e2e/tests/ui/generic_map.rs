inlean::lean! {
    import Std.Data.HashMap

    @[export look_up]
    def lookUp {t : Type} (m : Std.HashMap String t) (key : String) : Option t := m[key]?
}

fn main() {}
