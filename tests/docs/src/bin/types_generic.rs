inlean::lean!(r#"
@[export pick]
def pick {α : Type} (a b : α) (first : Bool) : α := if first then a else b

@[export heaviest]
def heaviest {α : Type} (routes : Array (α × UInt32)) : Option α :=
  (routes.foldl (fun (best : Option (α × UInt32)) r =>
    match best with
    | none => some r
    | some b => if r.2 > b.2 then some r else some b) none).map (·.1)

theorem pick_same {α : Type} (a : α) (first : Bool) : pick a a first = a := by simp [pick]
"#);

fn main() {
    let (a, b) = (String::from("a.example"), String::from("b.example"));
    println!("{}", pick(&a, &b, false)); // b.example
    println!("{}", pick(a, b, true));    // a.example
    let routes = vec![("c.example", 1), ("d.example", 9)];
    println!("{:?}", heaviest(&routes)); // Some("d.example")
}
