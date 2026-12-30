inlean::lean! {
    @[export last_or]
    def lastOr {T : Type} (items : Array T) (fallback : T) : T := items.back?.getD fallback

    theorem lastOr_push {T : Type} (items : Array T) (x y : T) :
        lastOr (items.push x) y = x := by simp [lastOr]
}

fn main() {
    println!("{}", last_or(["tea", "milk"], "none"));   // milk
    println!("{}", last_or(Vec::new(), 0.5));           // 0.5
}
