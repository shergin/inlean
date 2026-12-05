#[derive(Clone, Debug, PartialEq)]
pub struct Url(String);

inlean::lean!(r#"
opaque Url : Type

structure Route where
  url : Url
  weight : UInt32

@[export pick]
def pick (a b : Url) (first : Bool) : Url := if first then a else b

@[export heaviest]
def heaviest (routes : Array Route) : Option Url :=
  (routes.foldl (fun (best : Option Route) r =>
    match best with
    | none => some r
    | some b => if r.weight > b.weight then some r else some b) none).map (fun r => r.url)
"#);

fn main() {
    let a = Url("https://a.example".into());
    let a = pick(a, Url("https://b.example".into()), true); // the same value, not a clone
    let routes = vec![
        Route { url: a, weight: 1 },
        Route { url: Url("https://c.example".into()), weight: 9 },
    ];
    println!("{:?}", heaviest(&routes)); // Some(Url("https://c.example"))
}
