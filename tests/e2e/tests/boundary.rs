//! `List`, `ByteArray`, `FloatArray`, `Std.HashMap` and `Std.HashSet` at the boundary, and the
//! move semantics of strings and byte arrays, against Lean, with a leak check per case.

use inlean::{Int, Nat};
use inlean_e2e::boundary::*;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

/// SplitMix64, fixed seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn word(&mut self) -> String {
        let k = self.next() % 5000;
        match k % 4 {
            0 => format!("w{k}"),
            1 => format!("é{k}🦀"),
            2 => format!("日{k}"),
            _ => if k % 8 == 3 { String::new() } else { format!("{k}z") },
        }
    }

    fn nat(&mut self) -> String {
        match self.next() % 3 {
            0 => (self.next() % 100).to_string(),
            1 => self.next().to_string(),
            _ => format!("{}{}", self.next(), self.next()),
        }
    }

    fn int(&mut self) -> String {
        let n = self.nat();
        if self.next() % 2 == 0 && n != "0" { format!("-{n}") } else { n }
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

// ---------------------------------------------------------------------------------------
// Encodings read by the Lean prelude
// ---------------------------------------------------------------------------------------

fn enc_list<T>(xs: &[T], f: impl Fn(&T) -> String, sep: &str) -> String {
    format!("{}#{}", xs.len(), xs.iter().map(f).collect::<Vec<_>>().join(sep))
}

fn q(s: String) -> String {
    format!("\"{s}\"")
}

const PRELUDE: &str = r##"
def decList {α : Type} (sep : String) (f : String → α) (t : String) : List α :=
  match t.splitOn "#" with
  | n :: rest => if n.toNat! == 0 then [] else (("#".intercalate rest).splitOn sep).map f
  | [] => []
def decNs (t : String) : List Nat := decList "," String.toNat! t
def decIs (t : String) : List Int := decList "," String.toInt! t
def decSs (t : String) : List String := decList "|" id t
def decBytes (t : String) : ByteArray := ⟨(decList "," (fun s => s.toNat!.toUInt8) t).toArray⟩
def decFloats (t : String) : FloatArray := ⟨(decList "," (fun s => Float.ofBits s.toNat!.toUInt64) t).toArray⟩
def showL {α : Type} (f : α → String) (xs : List α) : String := "[" ++ ",".intercalate (xs.map f) ++ "]"
def showA {α : Type} (f : α → String) (xs : Array α) : String := showL f xs.toList
def showB (b : ByteArray) : String := showL toString b.toList
def showF (f : FloatArray) : String := showL (fun x => toString x.toBits) f.toList
def showO {α : Type} (f : α → String) : Option α → String | some x => "S" ++ f x | none => "N"
def sorted (xs : List String) : String := "{" ++ ",".intercalate (xs.mergeSort (· ≤ ·)) ++ "}"
def showMap {κ α : Type} [BEq κ] [Hashable κ] (fk : κ → String) (fv : α → String) (m : Std.HashMap κ α) : String :=
  sorted (m.toList.map (fun p => fk p.1 ++ "=" ++ fv p.2))
def showSet {κ : Type} [BEq κ] [Hashable κ] (fk : κ → String) (s : Std.HashSet κ) : String := sorted (s.toList.map fk)
def showPolyline (p : Polyline) : String :=
  p.name ++ ";" ++ showL (fun q => toString q.1 ++ ":" ++ toString q.2) p.points ++ ";" ++ showA (showL id) p.tags
partial def showChain : Chain Nat → String
  | .link items next => "<" ++ showL toString items ++ showO showChain next ++ ">"
def showTwice (t : Twice) : String := showB t.first ++ ";" ++ showB t.second ++ ";" ++ t.text ++ ";" ++ t.again
def showRegistry (r : Registry) : String := r.owner ++ ";" ++ showMap id toString r.scores ++ ";" ++ showSet toString r.seen
"##;

// ---------------------------------------------------------------------------------------
// Rust printers matching the prelude's
// ---------------------------------------------------------------------------------------

fn show_l<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(","))
}

fn show_o<T>(o: &Option<T>, f: impl Fn(&T) -> String) -> String {
    o.as_ref().map_or("N".to_owned(), |x| format!("S{}", f(x)))
}

fn show_f(xs: &[f64]) -> String {
    show_l(xs, |x| x.to_bits().to_string())
}

fn sorted(mut xs: Vec<String>) -> String {
    xs.sort();
    format!("{{{}}}", xs.join(","))
}

fn show_map<K, V>(m: &HashMap<K, V>, fk: impl Fn(&K) -> String, fv: impl Fn(&V) -> String) -> String {
    sorted(m.iter().map(|(k, v)| format!("{}={}", fk(k), fv(v))).collect())
}

fn show_set<K>(s: &HashSet<K>, fk: impl Fn(&K) -> String) -> String {
    sorted(s.iter().map(fk).collect())
}

fn show_polyline(p: &Polyline) -> String {
    format!("{};{};{}", p.name, show_l(&p.points, |(a, b)| format!("{a}:{b}")), show_l(&p.tags, |t| show_l(t, |s| s.clone())))
}

fn show_chain(c: &Chain<Nat>) -> String {
    match c {
        Chain::Link { items, next } => format!("<{}{}>", show_l(items, |n| n.to_string()), show_o(next, |b| show_chain(b))),
    }
}

fn show_twice(t: &Twice) -> String {
    format!("{};{};{};{}", show_l(&t.first, |b| b.to_string()), show_l(&t.second, |b| b.to_string()), t.text, t.again)
}

fn show_registry(r: &Registry) -> String {
    format!("{};{};{}", r.owner, show_map(&r.scores, |k| k.clone(), |v| v.to_string()), show_set(&r.seen, |k| k.to_string()))
}

fn nats(xs: &[String]) -> Vec<Nat> {
    xs.iter().map(|x| x.parse().unwrap()).collect()
}

fn ints(xs: &[String]) -> Vec<Int> {
    xs.iter().map(|x| x.parse().unwrap()).collect()
}

// ---------------------------------------------------------------------------------------
// The cases
// ---------------------------------------------------------------------------------------

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn case(lean: String, rust: impl Fn() -> String + 'static) -> Case {
    Case { lean, rust: Box::new(rust) }
}

fn list_cases(rng: &mut Rng, out: &mut Vec<Case>) {
    for len in [0usize, 1, 7, 300] {
        let xs: Vec<String> = (0..len).map(|_| rng.nat()).collect();
        let words: Vec<String> = (0..len).map(|_| rng.word()).collect();
        let (n2, w2) = (xs.clone(), words.clone());
        out.push(case(
            format!("toString (listSum (decNs {})) ++ \";\" ++ showL id (listMap (decSs {}))", q(enc_list(&xs, |s| s.clone(), ",")), q(enc_list(&words, |s| s.clone(), "|"))),
            move || format!("{};{}", bd_list_sum(&nats(&n2)), show_l(&bd_list_map(&w2), |s| s.clone())),
        ));
    }
    // Array (List Nat) and List (Array UInt8), with empty inner sequences.
    for outer in [0usize, 1, 5, 40] {
        let xss: Vec<Vec<String>> = (0..outer).map(|i| (0..(i % 5)).map(|_| rng.nat()).collect()).collect();
        let bss: Vec<Vec<u8>> = (0..outer).map(|i| rng.bytes(i % 4)).collect();
        let enc_x = xss.iter().map(|xs| enc_list(xs, |s| s.clone(), ",")).collect::<Vec<_>>();
        let enc_b = bss.iter().map(|bs| enc_list(bs, |b| b.to_string(), ",")).collect::<Vec<_>>();
        let (x2, b2) = (xss.clone(), bss.clone());
        out.push(case(
            format!(
                "showA (showL toString) (arrayOfLists ((decList \"/\" decNs {}).toArray)) ++ \";\" ++ showL (showA toString) (listOfArrays ((decList \"/\" (fun t => (decBytes t).data) {})))",
                q(enc_list(&enc_x, |s| s.clone(), "/")),
                q(enc_list(&enc_b, |s| s.clone(), "/"))
            ),
            move || {
                let xss: Vec<Vec<Nat>> = x2.iter().map(|xs| nats(xs)).collect();
                format!(
                    "{};{}",
                    show_l(&bd_array_of_lists(&xss), |xs| show_l(xs, |n| n.to_string())),
                    show_l(&bd_list_of_arrays(&b2), |bs| show_l(bs, |b| b.to_string()))
                )
            },
        ));
    }
    // List (Option Int) and List (String × UInt64).
    for len in [0usize, 3, 50] {
        let os: Vec<Option<String>> = (0..len).map(|i| if i % 9 == 8 && len < 10 { None } else { Some(rng.int()) }).collect();
        let ps: Vec<(String, u64)> = (0..len).map(|_| (rng.word(), rng.next())).collect();
        let (o2, p2) = (os.clone(), ps.clone());
        out.push(case(
            format!(
                "showO (showL toString) (listOpt ((decList \",\" (fun s => if s == \"none\" then none else some s.toInt!) {}))) ++ \";\" ++ showL (fun p => toString p.1 ++ \":\" ++ p.2) (listPairs ((decSs {}).map (fun s => match s.splitOn \"=\" with | [a, b] => (a, b.toNat!.toUInt64) | _ => (\"\", 0))))",
                q(enc_list(&os, |o| o.clone().unwrap_or_else(|| "none".into()), ",")),
                q(enc_list(&ps, |(s, n)| format!("{s}={n}"), "|"))
            ),
            move || {
                let os: Vec<Option<Int>> = o2.iter().map(|o| o.as_ref().map(|s| s.parse().unwrap())).collect();
                format!(
                    "{};{}",
                    show_o(&bd_list_opt(&os), |xs| show_l(xs, |x| x.to_string())),
                    show_l(&bd_list_pairs(&p2), |(n, s)| format!("{n}:{s}"))
                )
            },
        ));
    }
    // A generated struct and a generic recursive enum with lists inside.
    for n in [0usize, 1, 6] {
        let points: Vec<(String, String)> = (0..n).map(|_| (rng.int(), rng.int())).collect();
        let tags: Vec<Vec<String>> = (0..n).map(|i| (0..i % 3).map(|_| rng.word()).collect()).collect();
        let dx = rng.int();
        let name = rng.word();
        let lean_points = format!("[{}]", points.iter().map(|(a, b)| format!("(({a} : Int), ({b} : Int))")).collect::<Vec<_>>().join(", "));
        let lean_tags = format!(
            "#[{}]",
            tags.iter().map(|t| format!("[{}]", t.iter().map(|s| format!("{s:?}")).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(", ")
        );
        let (p2, t2, dx2, name2) = (points.clone(), tags.clone(), dx.clone(), name.clone());
        out.push(case(
            format!("showPolyline (polyline {{ name := {name:?}, points := {lean_points}, tags := {lean_tags} }} ({dx} : Int))"),
            move || {
                let p = Polyline {
                    name: name2.clone(),
                    points: p2.iter().map(|(a, b)| (a.parse().unwrap(), b.parse().unwrap())).collect(),
                    tags: t2.clone(),
                };
                show_polyline(&bd_polyline(&p, dx2.parse::<Int>().unwrap()))
            },
        ));
        let links: Vec<Vec<String>> = (0..n + 1).map(|i| (0..i % 3).map(|_| rng.nat()).collect()).collect();
        let extra: Vec<String> = (0..n).map(|_| rng.nat()).collect();
        let lean_chain = links.iter().rev().fold(String::new(), |acc, items| {
            let next = if acc.is_empty() { "none".to_owned() } else { format!("(some {acc})") };
            format!("(Chain.link [{}] {next})", items.join(", "))
        });
        let (l2, e2) = (links.clone(), extra.clone());
        out.push(case(
            format!(
                "let c : Chain Nat := {lean_chain}; let r := chain c [{}]; showChain r.1 ++ \";\" ++ showL toString r.2",
                extra.join(", ")
            ),
            move || {
                let c = l2.iter().rev().fold(None, |acc: Option<Box<Chain<Nat>>>, items| Some(Box::new(Chain::Link { items: nats(items), next: acc }))).unwrap();
                let (c2, flat) = bd_chain(&c, &nats(&e2));
                format!("{};{}", show_chain(&c2), show_l(&flat, |n| n.to_string()))
            },
        ));
    }
}

fn byte_cases(rng: &mut Rng, out: &mut Vec<Case>) {
    for size in [0usize, 1, 5, 4096] {
        let b = rng.bytes(size);
        let enc = q(enc_list(&b, |x| x.to_string(), ","));
        for i in [0, size.saturating_sub(1), size, size + 5] {
            let v = rng.next() as u8;
            let b2 = b.clone();
            out.push(case(
                format!("let r := bytesOps (decBytes {enc}) {i} {v}; showB r.1 ++ \";\" ++ toString r.2.1 ++ \";\" ++ toString r.2.2"),
                move || {
                    let (bytes, (sum, h)) = bd_bytes_ops(b2.clone(), i, v);
                    format!("{};{sum};{h}", show_l(&bytes, |x| x.to_string()))
                },
            ));
        }
        for i in [0, size / 2, size.saturating_sub(1)] {
            if size == 0 {
                continue;
            }
            let b2 = b.clone();
            out.push(case(format!("toString (bytesGet (decBytes {enc}) {i})"), move || bd_bytes_get(b2.as_slice(), i).to_string()));
        }
        for (s, e) in [(0, 0), (0, size), (1, 3), (size / 2, size), (size, size + 3), (3, 1), (size + 2, size + 9)] {
            let b2 = b.clone();
            out.push(case(format!("showB (bytesExtract (decBytes {enc}) {s} {e})"), move || {
                show_l(&bd_bytes_extract(b2.clone(), s, e), |x| x.to_string())
            }));
        }
        // copySlice with offsets at and beyond both ends.
        let dest = rng.bytes(size.min(9));
        let enc_dest = q(enc_list(&dest, |x| x.to_string(), ","));
        for src_off in [0, 1, size, size + 3] {
            for dest_off in [0, 2, dest.len(), dest.len() + 4] {
                for len in [0usize, 1, 3, 100000] {
                    let (b2, d2) = (b.clone(), dest.clone());
                    out.push(case(
                        format!("showB (bytesCopy (decBytes {enc}) {src_off} (decBytes {enc_dest}) {dest_off} {len})"),
                        move || show_l(&bd_bytes_copy(&b2[..], src_off, d2.clone(), dest_off, len), |x| x.to_string()),
                    ));
                }
            }
        }
    }
    // Comparison and conversion.
    let samples: Vec<Vec<u8>> = vec![vec![], vec![0], vec![1], vec![0, 0], vec![1, 2, 3], vec![1, 2, 4], vec![255; 3]];
    for a in &samples {
        for b in &samples {
            let (a2, b2) = (a.clone(), b.clone());
            out.push(case(
                format!(
                    "let r := bytesCmp (decBytes {}) (decBytes {}); toString r.1 ++ \";\" ++ toString r.2",
                    q(enc_list(a, |x| x.to_string(), ",")),
                    q(enc_list(b, |x| x.to_string(), ","))
                ),
                move || {
                    let (eq, lt) = bd_bytes_cmp(a2.clone(), b2.clone());
                    format!("{eq};{lt}")
                },
            ));
        }
        let a2 = a.clone();
        out.push(case(
            format!("let r := bytesOfArray (decBytes {}).data; showB r.1 ++ \";\" ++ showA toString r.2", q(enc_list(a, |x| x.to_string(), ","))),
            move || {
                let (b, rev) = bd_bytes_of_array(&a2);
                format!("{};{}", show_l(&b, |x| x.to_string()), show_l(&rev, |x| x.to_string()))
            },
        ));
    }
    // Equality of float arrays and of byte arrays.
    let float_samples: Vec<Vec<f64>> = vec![vec![], vec![1.0], vec![1.0, 2.0], vec![1.0, 3.0], vec![2.0, 2.0], vec![-0.0], vec![0.0], vec![f64::NAN]];
    for a in &float_samples {
        for b in &float_samples {
            let (a2, b2) = (a.clone(), b.clone());
            out.push(case(
                format!(
                    "toString (floatsEq (decFloats {}) (decFloats {}))",
                    q(enc_list(a, |x| x.to_bits().to_string(), ",")),
                    q(enc_list(b, |x| x.to_bits().to_string(), ","))
                ),
                move || bd_floats_eq(a2.clone(), b2.clone()).to_string(),
            ));
        }
    }
    for a in &samples {
        for b in &samples {
            let (a2, b2) = (a.clone(), b.clone());
            out.push(case(
                format!("toString (bytesEq (decBytes {}) (decBytes {}))", q(enc_list(a, |x| x.to_string(), ",")), q(enc_list(b, |x| x.to_string(), ","))),
                move || bd_bytes_eq(a2.clone(), b2.clone()).to_string(),
            ));
        }
    }
    // FloatArray.
    for size in [0usize, 1, 6, 1000] {
        let f: Vec<f64> = (0..size).map(|_| if rng.next() % 5 == 0 { f64::from_bits(rng.next()) } else { (rng.next() % 10000) as f64 / 7.0 }).collect();
        let enc = q(enc_list(&f, |x| x.to_bits().to_string(), ","));
        for i in [0, size.saturating_sub(1), size, size + 2] {
            let f2 = f.clone();
            out.push(case(
                format!("let r := floatsOps (decFloats {enc}) {i} (-2.5); showF r.1 ++ \";\" ++ (if r.2.isNaN then \"nan\" else toString r.2.toBits)"),
                move || {
                    let (values, sum) = bd_floats_ops(&f2[..], i, -2.5);
                    format!("{};{}", show_f(&values), if sum.is_nan() { "nan".to_owned() } else { sum.to_bits().to_string() })
                },
            ));
            if i < size {
                let f2 = f.clone();
                out.push(case(format!("toString (floatsGet (decFloats {enc}) {i}).toBits"), move || bd_floats_get(f2.clone(), i).to_bits().to_string()));
            }
        }
    }
}

fn move_cases(rng: &mut Rng, out: &mut Vec<Case>) {
    for size in [0usize, 3, 2048] {
        let b = rng.bytes(size);
        let s: String = (0..size / 8).map(|_| rng.word()).collect();
        let enc_b = q(enc_list(&b, |x| x.to_string(), ","));
        let enc_s = q(enc_list(&[s.clone()], |x| x.clone(), "|"));
        let (b2, s2) = (b.clone(), s.clone());
        // By value (moved in) and by reference (copied in) give the same results.
        out.push(case(format!("showB (sameBytes (decBytes {enc_b})) ++ \";\" ++ sameString (decSs {enc_s}).head!"), move || {
            let by_value = bd_same_bytes(b2.clone());
            let by_ref = bd_same_bytes(b2.as_slice());
            let string_by_value = bd_same_string(s2.clone());
            let string_by_ref = bd_same_string(s2.as_str());
            assert_eq!(by_value, by_ref);
            assert_eq!(string_by_value, string_by_ref);
            format!("{};{string_by_value}", show_l(&by_value, |x| x.to_string()))
        }));
        // The same array held twice by the result: each field must be the whole array, whether
        // or not it was moved out.
        for changed in [false, true] {
            let (b2, s2) = (b.clone(), s.clone());
            let f = if changed { "twiceChanged" } else { "twice" };
            out.push(case(format!("showTwice ({f} (decBytes {enc_b}) (decSs {enc_s}).head!)"), move || {
                let t = if changed { bd_twice_changed(b2.clone(), s2.clone()) } else { bd_twice(b2.as_slice(), s2.as_str()) };
                show_twice(&t)
            }));
        }
    }
}

fn map_cases(rng: &mut Rng, out: &mut Vec<Case>) {
    for size in [0usize, 1, 50, 3000] {
        // HashMap String Nat, built in Rust, read entry by entry in Lean.
        let m: HashMap<String, Nat> = (0..size).map(|_| (rng.word(), rng.nat().parse().unwrap())).collect();
        let entries: Vec<(String, String)> = m.iter().map(|(k, v)| (k.clone(), v.to_string())).collect();
        let lean_map = format!(
            "(Std.HashMap.ofList ((decSs {}).map (fun s => match s.splitOn \"=\" with | [a, b] => (a, b.toNat!) | _ => (\"\", 0))))",
            q(enc_list(&entries, |(k, v)| format!("{k}={v}"), "|"))
        );
        let key = if size > 0 && rng.next() % 2 == 0 { m.keys().next().unwrap().clone() } else { "absent".to_owned() };
        let (m2, k2) = (m.clone(), key.clone());
        out.push(case(
            format!("let r := mapString {lean_map} {key:?}; showMap id toString r.1 ++ \";\" ++ toString r.2.1 ++ \";\" ++ showO toString r.2.2 ++ \";\" ++ mapDigest {lean_map}"),
            move || {
                let (m3, (size, found)) = bd_map_string(&m2, k2.as_str());
                format!(
                    "{};{size};{};{}",
                    show_map(&m3, |k| k.clone(), |v| v.to_string()),
                    show_o(&found, |v| v.to_string()),
                    bd_map_digest(&m2)
                )
            },
        ));
        // HashMap Nat (Array Int).
        let mn: Vec<(String, Vec<String>)> = {
            let mut seen = HashSet::new();
            (0..size).map(|_| (rng.nat(), (0..rng.next() % 4).map(|_| rng.int()).collect())).filter(|(k, _): &(String, Vec<String>)| seen.insert(k.clone())).collect()
        };
        let lean_mn = format!(
            "(Std.HashMap.ofList ((decSs {}).map (fun s => match s.splitOn \"=\" with | [a, b] => (a.toNat!, (decIs b).toArray) | _ => (0, #[]))))",
            q(enc_list(&mn, |(k, v)| format!("{k}={}", enc_list(v, |s| s.clone(), ",")), "|"))
        );
        let mn2 = mn.clone();
        out.push(case(
            format!("let r := mapNat {lean_mn}; toString r.1 ++ \";\" ++ showMap toString (showA toString) r.2"),
            move || {
                let m: HashMap<Nat, Vec<Int>> = mn2.iter().map(|(k, v)| (k.parse().unwrap(), ints(v))).collect();
                let (sum, even) = bd_map_nat(&m);
                format!("{sum};{}", show_map(&even, |k| k.to_string(), |v| show_l(v, |x| x.to_string())))
            },
        ));
        // HashMap Int (Option String).
        let mi: Vec<(String, Option<String>)> = {
            let mut seen = HashSet::new();
            (0..size).map(|_| (rng.int(), if rng.next() % 3 == 0 { None } else { Some(rng.word()) })).filter(|(k, _): &(String, Option<String>)| seen.insert(k.clone())).collect()
        };
        let lean_mi = format!(
            "(Std.HashMap.ofList ((decSs {}).map (fun s => match s.splitOn \"=\" with | [a, \"none\"] => (a.toInt!, none) | [a, b] => (a.toInt!, some (b.drop 1).toString) | _ => (0, none))))",
            q(enc_list(&mi, |(k, v)| format!("{k}={}", v.as_ref().map_or("none".to_owned(), |s| format!("s{s}"))), "|"))
        );
        let mi2 = mi.clone();
        out.push(case(format!("showMap toString (showO id) (mapInt {lean_mi})"), move || {
            let m: HashMap<Int, Option<String>> = mi2.iter().map(|(k, v)| (k.parse().unwrap(), v.clone())).collect();
            show_map(&bd_map_int(&m), |k| k.to_string(), |v| show_o(v, |s| s.clone()))
        }));
        // HashMap UInt64 Polyline, built in Lean, read in Rust.
        let keys: Vec<u64> = (0..size).map(|_| if rng.next() % 3 == 0 { rng.next() % 50 } else { rng.next() }).collect();
        let k2 = keys.clone();
        out.push(case(
            format!("showMap toString showPolyline (mapU64 ((decNs {}).toArray.map Nat.toUInt64))", q(enc_list(&keys, |k| k.to_string(), ","))),
            move || show_map(&bd_map_u64(&k2), |k| k.to_string(), show_polyline),
        ));
        // Sets.
        let s: HashSet<String> = (0..size).map(|_| rng.word()).collect();
        let t: HashSet<Nat> = (0..size).map(|_| rng.nat().parse().unwrap()).collect();
        let s_list: Vec<String> = s.iter().cloned().collect();
        let t_list: Vec<String> = t.iter().map(|n| n.to_string()).collect();
        let (s2, t2) = (s.clone(), t.clone());
        out.push(case(
            format!(
                "let r := setOps (Std.HashSet.ofList (decSs {})) (Std.HashSet.ofList (decNs {})); showSet id r.1 ++ \";\" ++ toString r.2.1 ++ \";\" ++ toString r.2.2",
                q(enc_list(&s_list, |x| x.clone(), "|")),
                q(enc_list(&t_list, |x| x.clone(), ","))
            ),
            move || {
                let (s3, (sum, has_empty)) = bd_set(&s2, &t2);
                format!("{};{sum};{has_empty}", show_set(&s3, |x| x.clone()))
            },
        ));
        // A generated struct holding a map and a set, and maps inside Array and Option.
        let scores: HashMap<String, Int> = (0..size.min(200)).map(|_| (rng.word(), rng.int().parse().unwrap())).collect();
        let seen: HashSet<u64> = (0..size.min(100)).map(|_| rng.next() % 1000).collect();
        let who = rng.word();
        let score = rng.int();
        let lean_reg = format!(
            "{{ owner := \"o\", scores := Std.HashMap.ofList ((decSs {}).map (fun s => match s.splitOn \"=\" with | [a, b] => (a, b.toInt!) | _ => (\"\", 0))), seen := Std.HashSet.ofList ((decNs {}).map Nat.toUInt64) }}",
            q(enc_list(&scores.iter().collect::<Vec<_>>(), |(k, v)| format!("{k}={v}"), "|")),
            q(enc_list(&seen.iter().collect::<Vec<_>>(), |k| k.to_string(), ","))
        );
        let (sc2, se2, who2, score2) = (scores.clone(), seen.clone(), who.clone(), score.clone());
        out.push(case(format!("showRegistry (registry {lean_reg} {who:?} ({score} : Int))"), move || {
            let r = Registry { owner: "o".into(), scores: sc2.clone(), seen: se2.clone() };
            show_registry(&bd_registry(&r, who2.as_str(), score2.parse::<Int>().unwrap()))
        }));
        let ms: Vec<HashMap<Nat, String>> = (0..3).map(|i| (0..(size / (i + 1)).min(500)).map(|_| (rng.nat().parse().unwrap(), rng.word())).collect()).collect();
        let lean_ms = format!(
            "#[{}]",
            ms.iter()
                .map(|m| format!(
                    "Std.HashMap.ofList ((decSs {}).map (fun s => match s.splitOn \"=\" with | [a, b] => (a.toNat!, b) | _ => (0, \"\")))",
                    q(enc_list(&m.iter().collect::<Vec<_>>(), |(k, v)| format!("{k}={v}"), "|"))
                ))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let (ms2, s3) = (ms.clone(), s.clone());
        out.push(case(
            format!("let r := mapsNested {lean_ms} (some (Std.HashSet.ofList (decSs {}))); showA toString r.1 ++ \";\" ++ toString r.2", q(enc_list(&s_list, |x| x.clone(), "|"))),
            move || {
                let (sizes, n) = bd_maps_nested(&ms2, Some(s3.clone()));
                format!("{};{n}", show_l(&sizes, |x| x.to_string()))
            },
        ));
    }
    for n in [0u8, 5] {
        out.push(case(format!("let r := mapEmpty {n}; showMap id toString r.1 ++ \";\" ++ showSet toString r.2"), move || {
            let (m, s) = bd_map_empty(n);
            format!("{};{}", show_map(&m, |k| k.clone(), |v| v.to_string()), show_set(&s, |k| k.to_string()))
        }));
    }
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
    };
    toolchain.join("bin").join("lean")
}

#[test]
fn boundary_agrees_with_lean_without_leaks() {
    let mut rng = Rng(77);
    let mut cases = Vec::new();
    list_cases(&mut rng, &mut cases);
    byte_cases(&mut rng, &mut cases);
    move_cases(&mut rng, &mut cases);
    map_cases(&mut rng, &mut cases);
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/boundary.lean")).unwrap();
    source.push_str(PRELUDE);
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("boundary-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        output.status.success(),
        "lean failed on {}:\n{}",
        file.display(),
        stdout.lines().filter(|l| l.contains("error")).take(5).collect::<Vec<_>>().join("\n")
    );
    let _ = std::fs::remove_dir_all(&dir);
    let lean: Vec<&str> = stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n')).collect();
    assert_eq!(lean.len(), cases.len());
    let mut failures = Vec::new();
    for (i, (case, lean)) in cases.iter().zip(&lean).enumerate() {
        let rust = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| (case.rust)())) {
            Ok(r) => r,
            Err(_) => "PANIC".to_owned(),
        };
        if rust != *lean {
            let short = |s: &str| if s.len() > 300 { format!("{}...", &s[..s.char_indices().nth(300).map_or(s.len(), |(i, _)| i)]) } else { s.to_owned() };
            failures.push(format!("case {i}: {}\n    Rust {}\n    Lean {}", short(&case.lean), short(&rust), short(lean)));
            continue;
        }
        let start = inlean::__rt::live_objects();
        let _ = (case.rust)();
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("case {i}: {leaked} objects leaked: {}", &case.lean[..case.lean.len().min(200)]));
        }
    }
    eprintln!("checked {} cases against Lean", cases.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
}

/// Out-of-range `get!` and `set!` on byte and float arrays panic in Rust.
#[test]
fn byte_and_float_array_bounds_panic() {
    assert!(std::panic::catch_unwind(|| bd_bytes_get(vec![1u8, 2], 2u8)).is_err());
    assert!(std::panic::catch_unwind(|| bd_bytes_get(Vec::<u8>::new(), 0u8)).is_err());
    assert!(std::panic::catch_unwind(|| bd_floats_get(vec![1.0], 1u8)).is_err());
}

/// A `Vec<u8>` or `String` given by value travels through Lean and back without a copy when
/// Lean returns it unchanged and keeps no other reference: the buffer is the same.
#[test]
fn moved_buffers_come_back_without_a_copy() {
    let bytes = vec![7u8; 4096];
    let address = bytes.as_ptr();
    let back = bd_same_bytes(bytes);
    assert_eq!(back.as_ptr(), address, "the byte buffer was copied");
    let text = "x".repeat(4096);
    let address = text.as_ptr();
    let back = bd_same_string(text);
    assert_eq!(back.as_ptr(), address, "the string buffer was copied");
    // Given by reference, the input is copied, and the caller keeps its own.
    let mine = vec![1u8, 2, 3];
    let back = bd_same_bytes(mine.as_slice());
    assert_ne!(back.as_ptr(), mine.as_ptr());
    // Held twice by the result: both fields are complete, and they are separate buffers.
    let (bytes, text) = (vec![9u8; 100], "s".repeat(50));
    let (bytes_at, text_at) = (bytes.as_ptr(), text.as_ptr());
    let t = bd_twice(bytes, text);
    assert_eq!(t.first, vec![9u8; 100]);
    assert_eq!(t.second, vec![9u8; 100]);
    assert_ne!(t.first.as_ptr(), t.second.as_ptr());
    assert_eq!(t.text, "s".repeat(50));
    assert_eq!(t.again, "s".repeat(50));
    assert_ne!(t.text.as_ptr(), t.again.as_ptr());
    // The first field read is copied while the second still refers to the buffer, and the
    // second then takes the buffer itself: one of the two is the caller's.
    assert!([t.first.as_ptr(), t.second.as_ptr()].contains(&bytes_at), "neither byte array is the moved buffer");
    assert!([t.text.as_ptr(), t.again.as_ptr()].contains(&text_at), "neither string is the moved buffer");
    // Passed by reference, both are copies, and the caller's value is intact.
    let (bytes, text) = (vec![1u8, 2, 3], "kept".to_owned());
    let t = bd_twice(&bytes, &text);
    assert_eq!((&t.first, &t.second, &t.text, &t.again), (&bytes, &bytes, &text, &text));
    for at in [t.first.as_ptr(), t.second.as_ptr()] {
        assert_ne!(at, bytes.as_ptr());
    }
    for at in [t.text.as_ptr(), t.again.as_ptr()] {
        assert_ne!(at, text.as_ptr());
    }
    assert_ne!(t.text.as_ptr(), t.again.as_ptr());
    let start = inlean::__rt::live_objects();
    drop((bd_twice(vec![1u8; 10], "x".repeat(10)), bd_twice(&bytes, &text)));
    assert_eq!(inlean::__rt::live_objects(), start);
}
