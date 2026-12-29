inlean::lean! {
    @[export column_type]
    def columnType (nullable : Bool) : Type := if nullable then Option String else String
}

fn main() {}
