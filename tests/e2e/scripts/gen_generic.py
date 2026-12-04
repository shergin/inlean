# Generates tests/e2e/lean/generic.lean and tests/e2e/tests/generic.rs. Run from the workspace root: python3 tests/e2e/scripts/gen_generic.py .
import sys
root = sys.argv[1]

class C:
    def __init__(s, key, lty, lmk, lshow, rty, rmk, rshow):
        s.key, s.lty, s.lmk, s.lshow, s.rty, s.rmk, s.rshow = key, lty, lmk, lshow, rty, rmk, rshow

def sc(key, lty, lmk, lshow, rty, rmk, rshow):
    return C(key, lty, lmk, lshow, rty, f"(|n: u64| -> {rty} {{ let w = n as u128; let _ = w; {rmk} }})", f"(|x: &{rty}| -> String {{ {rshow} }})")

U8 = sc("u8", "UInt8", "fun n => (n * 7).toUInt8", "fun x => toString x", "u8", "(w * 7) as u8", "x.to_string()")
U16 = sc("u16", "UInt16", "fun n => (n * 31).toUInt16", "fun x => toString x", "u16", "(w * 31) as u16", "x.to_string()")
U32 = sc("u32", "UInt32", "fun n => (n * 2654435761).toUInt32", "fun x => toString x", "u32", "(w * 2654435761) as u32", "x.to_string()")
U64 = sc("u64", "UInt64", "fun n => (n * 11400714819323198485).toUInt64", "fun x => toString x", "u64", "(w * 11400714819323198485) as u64", "x.to_string()")
USZ = sc("usz", "USize", "fun n => (n * 3).toUSize", "fun x => toString x", "usize", "(w * 3) as usize", "x.to_string()")
I8 = sc("i8", "Int8", "fun n => -(Int8.ofNat n)", "fun x => toString x", "i8", "(n as u8 as i8).wrapping_neg()", "x.to_string()")
I16 = sc("i16", "Int16", "fun n => -(Int16.ofNat (n * 13))", "fun x => toString x", "i16", "((w * 13) as u16 as i16).wrapping_neg()", "x.to_string()")
I32 = sc("i32", "Int32", "fun n => -(Int32.ofNat (n * 100003))", "fun x => toString x", "i32", "((w * 100003) as u32 as i32).wrapping_neg()", "x.to_string()")
I64 = sc("i64", "Int64", "fun n => -(Int64.ofNat (n * 1000003))", "fun x => toString x", "i64", "((w * 1000003) as u64 as i64).wrapping_neg()", "x.to_string()")
ISZ = sc("isz", "ISize", "fun n => -(ISize.ofNat (n * 17))", "fun x => toString x", "isize", "((w * 17) as usize as isize).wrapping_neg()", "x.to_string()")
BOOL = sc("bool", "Bool", "fun n => n % 2 == 0", "fun x => toString x", "bool", "n % 2 == 0", "x.to_string()")
CHAR = sc("char", "Char", "fun n => Char.ofNat (0x3b1 + n % 20)", "fun x => toString x.toNat", "char", "char::from_u32(0x3b1 + (n % 20) as u32).unwrap()", "(*x as u32).to_string()")
F64 = sc("f64", "Float", "fun n => Float.ofNat n / 3.0", "fun x => toString x.toBits", "f64", "n as f64 / 3.0", "x.to_bits().to_string()")
F32 = sc("f32", "Float32", "fun n => (Float.ofNat n).toFloat32 * 0.5", "fun x => toString x.toBits", "f32", "(n as f64) as f32 * 0.5", "x.to_bits().to_string()")
NAT = sc("nat", "Nat", "fun n => n * n * n * 1000000007", "fun x => toString x", "Nat", "Nat::from(w * w * w * 1000000007)", "x.to_string()")
STR = sc("str", "String", "fun n => \"é\" ++ toString n ++ \"🦀\"", "fun x => x", "String", "format!(\"é{n}🦀\")", "x.clone()")
SUIT = sc("suit", "Suit", "fun n => match n % 3 with | 0 => .hearts | 1 => .spades | _ => .clubs", "fun x => match x with | .hearts => \"Hearts\" | .spades => \"Spades\" | .clubs => \"Clubs\"", "Suit", "match n % 3 { 0 => Suit::Hearts, 1 => Suit::Spades, _ => Suit::Clubs }", "format!(\"{x:?}\")")
PT = sc("pt", "Pt", "fun n => { x := -(Int32.ofNat (n * 5)), label := \"p\" ++ toString n }", "fun p => toString p.x ++ \"@\" ++ p.label", "Pt", "Pt { x: ((n * 5) as u32 as i32).wrapping_neg(), label: format!(\"p{n}\") }", "format!(\"{}@{}\", x.x, x.label)")

def box2(a, b):
    return C(f"box2_{a.key}_{b.key}", f"Box2 ({a.lty}) ({b.lty})", f"mkBox2 ({a.lmk}) ({b.lmk})", f"Box2.digest ({a.lshow}) ({b.lshow})",
             f"Box2<{a.rty}, {b.rty}>",
             f"(|n: u64| -> Box2<{a.rty}, {b.rty}> {{ Box2 {{ first: {a.rmk}(n), second: {b.rmk}(n + 1), tag: (n * 3) as u16, ok: n % 2 == 0 }} }})",
             f"(|x: &Box2<{a.rty}, {b.rty}>| -> String {{ format!(\"<{{}}|{{}}|{{}}|{{}}>\", {a.rshow}(&x.first), {b.rshow}(&x.second), x.tag, x.ok) }})")

def wrap(a):
    return C(f"wrap_{a.key}", f"Wrapper ({a.lty})", f"fun n => Wrapper.mk (({a.lmk}) n)", f"fun w => \"W(\" ++ ({a.lshow}) w.val ++ \")\"",
             f"Wrapper<{a.rty}>", f"(|n: u64| -> Wrapper<{a.rty}> {{ Wrapper {{ val: {a.rmk}(n) }} }})",
             f"(|x: &Wrapper<{a.rty}>| -> String {{ format!(\"W({{}})\", {a.rshow}(&x.val)) }})")

def arr(a):
    return C(f"arr_{a.key}", f"Array ({a.lty})", f"fun n => (List.range (n % 4)).toArray.map (fun i => ({a.lmk}) (n + i))",
             f"fun xs => \"[\" ++ \",\".intercalate (xs.toList.map ({a.lshow})) ++ \"]\"",
             f"Vec<{a.rty}>", f"(|n: u64| -> Vec<{a.rty}> {{ (0..n % 4).map(|i| {a.rmk}(n + i)).collect() }})",
             f"(|x: &Vec<{a.rty}>| -> String {{ format!(\"[{{}}]\", x.iter().map(|e| {a.rshow}(e)).collect::<Vec<_>>().join(\",\")) }})")

def opt(a):
    return C(f"opt_{a.key}", f"Option ({a.lty})", f"fun n => if n % 2 == 0 then some (({a.lmk}) n) else none",
             f"fun o => match o with | some v => \"S(\" ++ ({a.lshow}) v ++ \")\" | none => \"N\"",
             f"Option<{a.rty}>", f"(|n: u64| -> Option<{a.rty}> {{ if n % 2 == 0 {{ Some({a.rmk}(n)) }} else {{ None }} }})",
             f"(|x: &Option<{a.rty}>| -> String {{ match x {{ Some(v) => format!(\"S({{}})\", {a.rshow}(v)), None => \"N\".to_owned() }} }})")

def glist(a):
    return C(f"glist_{a.key}", f"GList ({a.lty})", f"fun n => GList.build ({a.lmk}) (n % 5) n", f"GList.digest ({a.lshow})",
             f"GList<{a.rty}>", f"(|n: u64| -> GList<{a.rty}> {{ glist_build(&{a.rmk}, n % 5, n) }})",
             f"(|x: &GList<{a.rty}>| -> String {{ glist_digest(&{a.rshow}, x) }})")

def gtree(a):
    return C(f"gtree_{a.key}", f"GTree ({a.lty})", f"fun n => GTree.build ({a.lmk}) (n % 4) n", f"GTree.digest ({a.lshow})",
             f"GTree<{a.rty}>", f"(|n: u64| -> GTree<{a.rty}> {{ gtree_build(&{a.rmk}, n % 4, n) }})",
             f"(|x: &GTree<{a.rty}>| -> String {{ gtree_digest(&{a.rshow}, x) }})")

def either(a, b):
    return C(f"either_{a.key}_{b.key}", f"Either ({a.lty}) ({b.lty})",
             f"fun n => match n % 3 with | 0 => Either.left (({a.lmk}) n) | 1 => Either.right (({b.lmk}) n) (n * 7).toUInt32 | _ => Either.neither",
             f"fun e => match e with | .left a => \"L(\" ++ ({a.lshow}) a ++ \")\" | .right b k => \"R(\" ++ ({b.lshow}) b ++ \",\" ++ toString k ++ \")\" | .neither => \"0\"",
             f"Either<{a.rty}, {b.rty}>",
             f"(|n: u64| -> Either<{a.rty}, {b.rty}> {{ match n % 3 {{ 0 => Either::Left {{ a: {a.rmk}(n) }}, 1 => Either::Right {{ b: {b.rmk}(n), k: (n * 7) as u32 }}, _ => Either::Neither }} }})",
             f"(|x: &Either<{a.rty}, {b.rty}>| -> String {{ match x {{ Either::Left {{ a }} => format!(\"L({{}})\", {a.rshow}(a)), Either::Right {{ b, k }} => format!(\"R({{}},{{}})\", {b.rshow}(b), k), Either::Neither => \"0\".to_owned() }} }})")

insts = [
    box2(U8, I8), box2(U16, I16), box2(U32, I32), box2(U64, I64), box2(USZ, ISZ), box2(BOOL, CHAR), box2(F64, F32),
    box2(NAT, STR), box2(arr(NAT), opt(STR)), box2(SUIT, PT), box2(wrap(U64), box2(U8, STR)),
    box2(STR, NAT),  # the same generic type at another instantiation
    wrap(U64), wrap(F64), wrap(U8), wrap(F32), wrap(CHAR), wrap(NAT), wrap(STR), wrap(wrap(U64)), wrap(wrap(STR)),
    arr(wrap(F64)), arr(wrap(U64)), opt(wrap(U32)), wrap(PT), wrap(box2(U16, F64)), wrap(arr(STR)),
    glist(U32), glist(STR), glist(F64), glist(box2(U8, NAT)),
    gtree(NAT), gtree(F32), gtree(wrap(U64)),
    either(U64, STR), either(F32, PT), either(SUIT, glist(I16)),
]

lean = r'''/-
Types with type parameters crossing into Rust, checked against Lean by `tests/generic.rs`
(generated, with this file, by `scripts/gen_generic.py`). Each instantiation has an export
that builds a value (`gx_mk_...`) and one that prints every field of a value
(`gx_digest_...`).
-/

inductive Suit | hearts | spades | clubs

structure Pt where
  x : Int32
  label : String

/-- Two parameters, and fixed scalar fields next to them. -/
structure Box2 (α β : Type) where
  first : α
  tag : UInt16
  second : β
  ok : Bool

/-- A trivial generic structure: represented as its field. -/
structure Wrapper (α : Type) where
  val : α

inductive GList (α : Type)
  | nil
  | cons (h : α) (t : GList α)

inductive GTree (α : Type)
  | leaf
  | node (l : GTree α) (v : α) (r : GTree α)

inductive Either (α β : Type)
  | left (a : α)
  | right (b : β) (k : UInt32)
  | neither

def mkBox2 {α β : Type} (fa : Nat → α) (fb : Nat → β) (n : Nat) : Box2 α β :=
  { first := fa n, second := fb (n + 1), tag := (n * 3).toUInt16, ok := n % 2 == 0 }

def Box2.digest {α β : Type} (fa : α → String) (fb : β → String) (x : Box2 α β) : String :=
  "<" ++ fa x.first ++ "|" ++ fb x.second ++ "|" ++ toString x.tag ++ "|" ++ toString x.ok ++ ">"

def GList.build {α : Type} (f : Nat → α) : Nat → Nat → GList α
  | 0, _ => .nil
  | k + 1, s => .cons (f s) (GList.build f k (s + 1))

def GList.digest {α : Type} (f : α → String) : GList α → String
  | .nil => "nil"
  | .cons h t => f h ++ "::" ++ GList.digest f t

def GTree.build {α : Type} (f : Nat → α) : Nat → Nat → GTree α
  | 0, _ => .leaf
  | d + 1, s => .node (GTree.build f d (s * 2)) (f s) (GTree.build f (d / 2) (s * 2 + 1))

def GTree.digest {α : Type} (f : α → String) : GTree α → String
  | .leaf => "."
  | .node l v r => "(" ++ GTree.digest f l ++ " " ++ f v ++ " " ++ GTree.digest f r ++ ")"
'''
for c in insts:
    lean += f"\n@[export gx_mk_{c.key}] def gxMk_{c.key} (n : Nat) : {c.lty} := ({c.lmk}) n\n"
    lean += f"@[export gx_digest_{c.key}] def gxDigest_{c.key} (x : {c.lty}) : String := ({c.lshow}) x\n"
open(f"{root}/tests/e2e/lean/generic.lean", "w").write(lean)

def ref(c):
    # Arrays and generated types are taken by reference; `Option` and pairs by value.
    return "&" if c.rty.startswith(("Vec<", "Box2<", "Wrapper<", "GList<", "GTree<", "Either<", "Suit", "Pt")) else ""

cases = "\n".join(
    f"        Case {{ lean: \"gxDigest_{c.key} (gxMk_{c.key} n)\", lean_built: |n| {c.rshow}(&gx_mk_{c.key}(n)), "
    f"rust_built: |n| gx_digest_{c.key}({ref(c)}{c.rmk}(n)), equal: |n| gx_mk_{c.key}(n) == {c.rmk}(n) }},"
    for c in insts)

rust = r'''//! Types with type parameters crossing into Rust, against Lean itself. Generated together
//! with `lean/generic.lean` by `scripts/gen_generic.py`; change the script, not the output.
//!
//! As in `tests/types.rs`, for every instantiation and seed `n`: (a) the value Lean builds,
//! printed by a Rust mirror of the Lean digest, (b) the value a Rust mirror builds, printed by
//! Lean, (c) equality of the two, all against what Lean prints for the same seed; and a
//! second round of calls that must leave the number of live objects unchanged.

#![allow(clippy::redundant_closure_call)]

use inlean::Nat;
use inlean_e2e::generic::*;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

fn glist_build<T>(f: &dyn Fn(u64) -> T, k: u64, s: u64) -> GList<T> {
    if k == 0 { GList::Nil } else { GList::Cons { h: f(s), t: Box::new(glist_build(f, k - 1, s + 1)) } }
}

fn glist_digest<T>(f: &dyn Fn(&T) -> String, l: &GList<T>) -> String {
    match l {
        GList::Nil => "nil".to_owned(),
        GList::Cons { h, t } => format!("{}::{}", f(h), glist_digest(f, t)),
    }
}

fn gtree_build<T>(f: &dyn Fn(u64) -> T, d: u64, s: u64) -> GTree<T> {
    if d == 0 {
        GTree::Leaf
    } else {
        let d = d - 1;
        GTree::Node { l: Box::new(gtree_build(f, d, s * 2)), v: f(s), r: Box::new(gtree_build(f, d / 2, s * 2 + 1)) }
    }
}

fn gtree_digest<T>(f: &dyn Fn(&T) -> String, t: &GTree<T>) -> String {
    match t {
        GTree::Leaf => ".".to_owned(),
        GTree::Node { l, v, r } => format!("({} {} {})", gtree_digest(f, l), f(v), gtree_digest(f, r)),
    }
}

struct Case {
    lean: &'static str,
    lean_built: fn(u64) -> String,
    rust_built: fn(u64) -> String,
    equal: fn(u64) -> bool,
}

fn cases() -> Vec<Case> {
    vec![
CASES
    ]
}

fn seeds() -> Vec<u64> {
    let mut v: Vec<u64> = (0..24).collect();
    v.extend([255, 256, 1000, 65535, 65536]);
    v
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .expect("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set and inlean-codegen found none when it was built")
            .to_path_buf(),
    };
    toolchain.join("bin").join("lean")
}

#[test]
fn generic_types_agree_with_lean_in_both_directions_without_leaks() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/generic.lean");
    let mut source = std::fs::read_to_string(&fixture).unwrap();
    source.push_str("\n\n-- Generated by tests/generic.rs\n");
    let seeds = seeds();
    let list: Vec<String> = seeds.iter().map(u64::to_string).collect();
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval show IO Unit from do");
        let _ = writeln!(source, "  IO.println \"@@\"");
        let _ = writeln!(source, "  for n in [{}] do", list.join(", "));
        let _ = writeln!(source, "    IO.println ({})", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("generic-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    let sections: Vec<Vec<&str>> = stdout.split("@@\n").skip(1).map(|s| s.lines().collect()).collect();
    assert_eq!(sections.len(), cases.len());

    let mut failures = Vec::new();
    let mut checked = 0;
    for (case, lean) in cases.iter().zip(&sections) {
        assert_eq!(lean.len(), seeds.len(), "{}", case.lean);
        for (&n, lean) in seeds.iter().zip(lean) {
            checked += 1;
            let a = (case.lean_built)(n);
            if a != *lean {
                failures.push(format!("(a) {} n={n}:\n    Rust {a}\n    Lean {lean}", case.lean));
            }
            let b = (case.rust_built)(n);
            if b != *lean {
                failures.push(format!("(b) {} n={n}:\n    Rust {b}\n    Lean {lean}", case.lean));
            }
            if !(case.equal)(n) {
                failures.push(format!("(c) {} n={n}: the Lean-built value differs from the Rust-built one", case.lean));
            }
        }
        let start = inlean::__rt::live_objects();
        for &n in &seeds {
            let _ = (case.lean_built)(n);
            let _ = (case.rust_built)(n);
            let _ = (case.equal)(n);
        }
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("{}: {leaked} objects leaked over {} seeds", case.lean, seeds.len()));
        }
    }
    eprintln!("checked {checked} seeds of {} instantiations in both directions", cases.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.iter().take(30).cloned().collect::<Vec<_>>().join("\n"));
}

/// The generic definitions take any argument types.
#[test]
fn generic_definitions() {
    // Conversions are in hidden codec types chosen by the Lean type, not trait impls on these.
    fn assert_traits<T: Clone + std::fmt::Debug + PartialEq>() {}
    assert_traits::<Box2<u8, String>>();
    assert_traits::<Wrapper<Wrapper<u64>>>();
    assert_traits::<GList<Nat>>();
    assert_traits::<GTree<f32>>();
    assert_traits::<Either<Suit, Pt>>();
    let w = Wrapper { val: 5u64 };
    assert_eq!(format!("{w:?}"), "Wrapper { val: 5 }");
}
'''.replace("CASES", cases)
open(f"{root}/tests/e2e/tests/generic.rs", "w").write(rust)
print(len(insts), "instantiations")
