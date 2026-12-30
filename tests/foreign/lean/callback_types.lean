/-
Types that are in no signature but in the type of a Lean function that a trusted function takes.
Each `…_model` export runs the model with the same Lean function.
-/
import Std.Data.HashMap

structure Entry where
  key : Nat
  text : String

/-- An even number, which only Lean makes. -/
structure Even where
  n : UInt64
  even : n % 2 = 0

inductive Step where
  | stop (why : String)
  | go (next : UInt64)

structure Tick where
  u : Unit

def scoreAllSpec (f : Entry → UInt64) (n : Nat) : UInt64 :=
  (List.range n).foldl (fun sum i => sum + f ⟨i, toString i⟩) 0
@[extern "score_all"] def scoreAll (f : @& (Entry → UInt64)) (n : Nat) : UInt64 := scoreAllSpec f n
@[export score] def score (n : Nat) (k : UInt64) : UInt64 := scoreAll (fun e => e.key.toUInt64 * k + e.text.length.toUInt64) n
@[export score_model] def scoreModel (n : Nat) (k : UInt64) : UInt64 :=
  scoreAllSpec (fun e => e.key.toUInt64 * k + e.text.length.toUInt64) n

def bestOfSpec (f : Array Entry → Option Entry) (texts : Array String) : String :=
  match f (texts.map fun t => ⟨2 ^ 70 + t.length, t⟩) with
  | some e => e.text ++ toString e.key
  | none => ""
@[extern "best_of"] def bestOf (f : Array Entry → Option Entry) (texts : Array String) : String := bestOfSpec f texts
@[export best] def best (texts : Array String) (i : Nat) : String := bestOf (·[i]?) texts
@[export best_model] def bestModel (texts : Array String) (i : Nat) : String := bestOfSpec (·[i]?) texts

def tryStepSpec (f : UInt64 → Step) (x : UInt64) : String :=
  match f x with
  | .stop why => why
  | .go next => match f next with
    | .stop why => "then " ++ why
    | .go last => toString last
@[extern "try_step"] def tryStep (f : UInt64 → Step) (x : UInt64) : String := tryStepSpec f x
def stepUnder (limit x : UInt64) : Step := if x < limit then .go (x + 3) else .stop s!"at {x}"
@[export steps] def steps (x limit : UInt64) : String := tryStep (stepUnder limit) x
@[export steps_model] def stepsModel (x limit : UInt64) : String := tryStepSpec (stepUnder limit) x

def tallyOfSpec (f : String → Std.HashMap String Nat) (key : String) : Nat :=
  let m := f key
  m.size * 1000 + m.getD key 0
@[extern "tally_of"] def tallyOf (f : @& (String → Std.HashMap String Nat)) (key : String) : Nat := tallyOfSpec f key
def tallies (words : Array String) (key : String) : Std.HashMap String Nat :=
  words.foldl (fun m w => m.insert w (m.getD w 0 + 1)) ((∅ : Std.HashMap String Nat).insert key 0)
@[export tally] def tally (words : Array String) (key : String) : Nat := tallyOf (tallies words) key
@[export tally_model] def tallyModel (words : Array String) (key : String) : Nat := tallyOfSpec (tallies words) key

def evenAfterSpec (f : UInt64 → Even) (x : UInt64) : UInt64 := (f x).n / 2
@[extern "even_after"] def evenAfter (f : UInt64 → Even) (x : UInt64) : UInt64 := evenAfterSpec f x
def toEven (x : UInt64) : Even := if h : x % 2 = 0 then ⟨x, h⟩ else ⟨0, rfl⟩
@[export half] def half (x : UInt64) : UInt64 := evenAfter toEven x
@[export half_model] def halfModel (x : UInt64) : UInt64 := evenAfterSpec toEven x

def signalSpec (f : Unit → Nat) (g : Nat → Unit) (h : Tick → Tick) : Nat :=
  match g 1, h ⟨()⟩ with
  | (), ⟨()⟩ => f () + f ()
@[extern "signal"] def signal (f : Unit → Nat) (g : @& (Nat → Unit)) (h : Tick → Tick) : Nat := signalSpec f g h
@[export signalled] def signalled (n : Nat) : Nat := signal (fun _ => n) (fun _ => ()) id
@[export signalled_model] def signalledModel (n : Nat) : Nat := signalSpec (fun _ => n) (fun _ => ()) id
