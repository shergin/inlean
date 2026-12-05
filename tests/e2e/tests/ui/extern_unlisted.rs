inlean::lean! {
    @[extern "shout_upper"]
    def shout (s : String) : String := s

    @[export loud]
    def loud (s : String) : String := shout s ++ "!"
}

fn main() {}
