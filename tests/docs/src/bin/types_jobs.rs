inlean::lean!(r#"
inductive Priority where
  | low | high

/-- A job in a queue. -/
structure Job where
  title : String
  priority : Priority
  minutes : UInt32

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (value : α) (right : Tree α)

def Tree.insert (t : Tree UInt32) (x : UInt32) : Tree UInt32 :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

@[export by_minutes]
def byMinutes (js : Array Job) : Tree UInt32 :=
  js.foldl (fun t j => t.insert j.minutes) .leaf

inductive ParseError where
  | empty
  | badChar (pos : Nat) (c : Char)

@[export parse_nat]
def parseNat (s : String) : Except ParseError Nat := do
  if s.isEmpty then throw .empty
  let mut n := 0
  for c in s.toList, i in [0:s.length] do
    if !c.isDigit then throw (.badChar i c)
    n := n * 10 + (c.toNat - '0'.toNat)
  return n
"#);

fn main() {
    let job = Job { title: "backup".into(), priority: Priority::High, minutes: 90 };
    match by_minutes([job.clone(), Job { minutes: 30, ..job }]) {
        Tree::Node { left, value, .. } => println!("root {value}, left {left:?}"),
        Tree::Leaf => println!("empty"),
    }
    if let Err(ParseError::BadChar { pos, c }) = parse_nat("12x") {
        println!("{c:?} at {pos}"); // 'x' at 2
    }
}
