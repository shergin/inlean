inlean::lean!(r#"
/-- A list in ascending order. -/
structure Sorted where
  items : Array UInt32
  sorted : items.toList.Pairwise (· ≤ ·)

@[export sorted]
def Sorted.of? (items : Array UInt32) : Option Sorted :=
  if h : items.toList.Pairwise (· ≤ ·) then some ⟨items, h⟩ else none

@[export single]
def Sorted.single (x : UInt32) : Sorted := ⟨#[x], by simp⟩

@[export least]
def Sorted.least (s : Sorted) : Option UInt32 := s.items[0]?

theorem Sorted.least_le (s : Sorted) (m : UInt32) (h : s.least = some m) :
    ∀ x ∈ s.items, m ≤ x := by
  obtain ⟨⟨items⟩, sorted⟩ := s
  cases items with
  | nil => simp [Sorted.least] at h
  | cons a rest =>
    simp [Sorted.least] at h
    subst h
    simpa using (List.pairwise_cons.mp sorted).1
"#);

fn main() {
    let s = sorted(vec![1, 2, 3]).unwrap();   // tested at run time, by code Lean compiled
    println!("{:?}", sorted(vec![3, 1]));     // None
    println!("{:?}", single(4));              // Sorted { items: [4] }
    println!("{:?}", least(&s));              // Some(1)
    println!("{}", s.items().len());          // 3
    let items: Vec<u32> = s.into_parts();
    println!("{items:?}");                    // [1, 2, 3]
}
