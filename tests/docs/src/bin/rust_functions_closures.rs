use inlean::Nat;

/// Applies `step` to `init` and to each of `0, 1, …, n - 1` in turn.
pub fn iterate<B>(mut step: impl FnMut(B, &Nat) -> B, init: B, n: &Nat) -> B {
    let n = u64::try_from(n).expect("a count below 2^64");
    (0..n).fold(init, |acc, i| step(acc, &Nat::from(i)))
}

pub fn count_where(mut test: impl FnMut(&String) -> bool, words: &Vec<String>) -> u64 {
    words.iter().filter(|w| test(w)).count() as u64
}

inlean::lean!(r#"
def iterateSpec {β : Type} (step : β → Nat → β) (init : β) (n : Nat) : β :=
  (List.range n).foldl step init

@[extern "iterate"]
def iterate {β : Type} (step : @& (β → Nat → β)) (init : β) (n : @& Nat) : β :=
  iterateSpec step init n

@[extern "count_where"]
def countWhere (test : @& (String → Bool)) (words : @& Array String) : UInt64 :=
  (words.filter test).size.toUInt64

@[export joined]
def joined (n : Nat) (sep : String) : String := iterate (fun s i => s ++ sep ++ toString i) "" n

@[export longer_than]
def longerThan (words : Array String) (n : Nat) : UInt64 := countWhere (·.length > n) words

theorem iterate_succ {β : Type} (step : β → Nat → β) (init : β) (n : Nat) :
    iterate step init (n + 1) = step (iterate step init n) n := by
  simp [iterate, iterateSpec, List.range_succ]
"#);

fn main() {
    println!("{}", joined(3u8, ", "));                                   // , 0, 1, 2
    let words = vec!["tea".to_owned(), "milk".to_owned(), "a".to_owned()];
    println!("{}", longer_than(&words, 2u8));                            // 2
}
