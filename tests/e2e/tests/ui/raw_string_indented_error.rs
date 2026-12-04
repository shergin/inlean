mod m {
    inlean::lean!(
        r#"
        @[export twice]
        def twice (x : UInt16) : UInt16 := x + x

        theorem twice_wrong : twice 2 = 5 := by
          decide
        "#
    );
}

fn main() {}
