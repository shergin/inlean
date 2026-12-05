/// A counter that Lean holds as this Rust value.
#[derive(Clone, Debug, PartialEq)]
pub struct Counter(u64);

impl Counter {
    pub fn zero() -> Counter {
        Counter(0)
    }
    pub fn incr(self) -> Counter {
        Counter(self.0.checked_add(1).expect("counter overflow"))
    }
    pub fn value(&self) -> inlean::Nat {
        inlean::Nat::from(self.0)
    }
}

inlean::lean!(r#"
structure Counter where
  n : Nat

@[extern "counter_zero"] def Counter.zero : Counter := ⟨0⟩
@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n
instance : Inhabited Counter := ⟨Counter.zero⟩

@[export bump]
def bump (c : Counter) (times : Nat) : Counter := times.fold (fun _ _ acc => acc.incr) c

@[export total]
def total (cs : Array Counter) : Nat := cs.foldl (fun acc c => acc + c.value) 0

theorem incr_value (c : Counter) : c.incr.value = c.value + 1 := rfl
"#);

fn main() {
    println!("{:?}", bump(Counter(40), 2u8));             // Counter(42)
    println!("{}", total(vec![Counter(1), Counter(2)])); // 3
}
