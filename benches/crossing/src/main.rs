//! What it costs a value to cross the Rust/Lean boundary: each case calls a Lean function that
//! returns its argument unchanged, so a call is one crossing in and one crossing out.
//!
//! Run with `cargo run --release -p inlean-bench`. Prints the median and the minimum time per
//! call, in nanoseconds, over a number of batches of a few milliseconds each.

use std::collections::HashMap;
use std::hint::black_box;
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};

use inlean::Nat;

mod lean {
    inlean::lean_file!("lean/crossing.lean");
}

/// A user id of the crate's own, in place of the generated `UserId`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct UserId(u64);

struct UserIdPrimitive;

impl inlean::Primitive for UserIdPrimitive {
    type Lean = lean::UserId;
    type Rust = UserId;

    fn to_lean(value: &UserId) -> lean::UserId {
        lean::UserId { raw: value.0 }
    }

    fn from_lean(value: lean::UserId) -> UserId {
        UserId(value.raw)
    }
}

/// A 256-bit integer of the crate's own, in place of the generated `Amount`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct U256([u64; 4]);

struct U256Primitive;

impl inlean::Primitive for U256Primitive {
    type Lean = lean::Amount;
    type Rust = U256;

    fn to_lean(value: &U256) -> lean::Amount {
        lean::Amount { bits: value.0 }
    }

    fn from_lean(value: lean::Amount) -> U256 {
        U256(value.bits)
    }
}

/// A shared string in place of the generated `Name`.
struct NamePrimitive;

impl inlean::Primitive for NamePrimitive {
    type Lean = lean::Name;
    type Rust = Arc<str>;

    fn to_lean(value: &Arc<str>) -> lean::Name {
        lean::Name { text: value.to_string() }
    }

    fn from_lean(value: lean::Name) -> Arc<str> {
        Arc::from(value.text)
    }
}

/// A string that Lean only carries, as the opaque `Label`.
#[derive(Clone, Debug, PartialEq)]
struct Label(String);

/// A shared value that Lean only carries, as the opaque `Node`.
type Node = Rc<String>;

/// A large value that Lean only carries, as the opaque `Blob`.
#[derive(Clone, Debug, PartialEq)]
struct Blob([u8; 1024]);

const BATCHES: usize = 21;
const BATCH_TIME: Duration = Duration::from_millis(5);

struct Row {
    name: String,
    median: f64,
    min: f64,
}

/// Times `call` on inputs made by `setup`. All the inputs of a batch are made before its clock
/// starts, so a call that consumes its input is timed without the cost of making it. Each
/// result goes through `black_box` and is dropped inside the timed loop: freeing what came out
/// is part of the crossing.
fn bench<I, O>(rows: &mut Vec<Row>, name: &str, mut setup: impl FnMut() -> I, mut call: impl FnMut(I) -> O) {
    let mut batch = |iterations: usize| -> f64 {
        let inputs: Vec<I> = (0..iterations).map(|_| setup()).collect();
        let start = Instant::now();
        for input in inputs {
            black_box(call(black_box(input)));
        }
        start.elapsed().as_nanos() as f64 / iterations as f64
    };
    // Doubling the batch until it takes long enough also warms up.
    let mut iterations = 1;
    while batch(iterations) * (iterations as f64) < BATCH_TIME.as_nanos() as f64 {
        iterations *= 2;
    }
    batch(iterations);
    let mut times: Vec<f64> = (0..BATCHES).map(|_| batch(iterations)).collect();
    times.sort_by(f64::total_cmp);
    rows.push(Row { name: name.to_string(), median: times[BATCHES / 2], min: times[0] });
}

/// `len` ASCII letters, different for each `seed`.
fn text(len: usize, seed: usize) -> String {
    (0..len).map(|i| (b'a' + ((i + seed) % 26) as u8) as char).collect()
}

fn main() {
    let text64 = text(64, 0);
    let strings: Vec<String> = (0..16).map(|i| text(32, i)).collect();
    let record = lean::Record { first: text(32, 1), second: text(32, 2), count: 7 };
    let bytes: Vec<u8> = (0..1024).map(|i| i as u8).collect();
    // Above 2^200: the top limb holds bits 192 to 255.
    let limbs = [0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 3, 1 << 60];
    let name: Arc<str> = Arc::from(text64.as_str());
    let small = Nat::from(42u64);
    let large = Nat::from_limbs(&[0, 1 << 36]);
    let nats: Vec<Nat> = (0..64u64).map(Nat::from).collect();
    let map: HashMap<String, Nat> = (0..16u64).map(|i| (text(16, i as usize), Nat::from(i))).collect();
    let label = Label(text64.clone());
    let node: Node = Rc::new(text64.clone());
    let blob = Blob([7; 1024]);

    // Each function does return its argument, so the times below are of real round trips.
    assert_eq!(lean::same_u64(7), 7);
    assert_eq!(lean::same_user_id(UserId(7)), UserId(7));
    assert_eq!(lean::same_string(text64.as_str()), text64);
    assert_eq!(lean::same_strings(&strings), strings);
    assert_eq!(lean::same_strings(strings.clone()), strings);
    assert_eq!(lean::same_record(&record), record);
    assert_eq!(lean::same_record(record.clone()), record);
    assert_eq!(lean::same_option(Some(text64.clone())), Some(text64.clone()));
    assert_eq!(lean::same_bytes(bytes.as_slice()), bytes);
    assert_eq!(lean::same_bitvec(limbs), limbs);
    assert_eq!(lean::same_amount(U256(limbs)), U256(limbs));
    assert_eq!(lean::same_name(&name), name);
    assert_eq!(lean::same_nat(&small), small);
    assert_eq!(lean::same_nat(&large), large);
    assert_eq!(lean::same_list(&nats), nats);
    assert_eq!(lean::same_list(nats.clone()), nats);
    assert_eq!(lean::same_map(&map), map);
    assert_eq!(lean::same_map(map.clone()), map);
    assert_eq!(lean::same_label(&label), label);
    assert_eq!(lean::same_label(label.clone()), label);
    assert!(Rc::ptr_eq(&lean::same_node(node.clone()), &node));
    assert_eq!(lean::same_blob(blob.clone()), blob);

    let mut rows = Vec::new();
    let r = &mut rows;
    bench(r, "UInt64", || 7u64, lean::same_u64);
    bench(r, "UserId (UInt64 structure, primitive)", || UserId(7), lean::same_user_id);
    bench(r, "String 64 B, by value", || text64.clone(), lean::same_string);
    bench(r, "String 64 B, as &str", || (), |()| lean::same_string(text64.as_str()));
    bench(r, "Array String 16 x 32 B, as &[String]", || (), |()| lean::same_strings(&strings));
    bench(r, "Array String 16 x 32 B, by value (Vec<String>)", || strings.clone(), lean::same_strings);
    bench(r, "Record (2 x String 32 B, UInt32), by ref", || (), |()| lean::same_record(&record));
    bench(r, "Record (2 x String 32 B, UInt32), by value", || record.clone(), lean::same_record);
    bench(r, "Option String 64 B, some", || Some(text64.clone()), lean::same_option);
    bench(r, "ByteArray 1024 B, by value (Vec<u8>)", || bytes.clone(), lean::same_bytes);
    bench(r, "ByteArray 1024 B, as &[u8]", || (), |()| lean::same_bytes(bytes.as_slice()));
    bench(r, "BitVec 256 as [u64; 4], > 2^200", || limbs, lean::same_bitvec);
    bench(r, "Amount (BitVec 256 structure) as U256", || U256(limbs), lean::same_amount);
    bench(r, "Name (String structure) as Arc<str> 64 B", || (), |()| lean::same_name(&name));
    bench(r, "Nat 42, by ref", || (), |()| lean::same_nat(&small));
    bench(r, "Nat 2^100, by ref", || (), |()| lean::same_nat(&large));
    bench(r, "List Nat 64 small, as &[Nat]", || (), |()| lean::same_list(&nats));
    bench(r, "List Nat 64 small, by value (Vec<Nat>)", || nats.clone(), lean::same_list);
    bench(r, "Std.HashMap String Nat 16 entries, by ref", || (), |()| lean::same_map(&map));
    bench(r, "Std.HashMap String Nat 16 entries, by value", || map.clone(), lean::same_map);
    bench(r, "opaque String 64 B, by value", || label.clone(), lean::same_label);
    bench(r, "opaque String 64 B, by ref", || (), |()| lean::same_label(&label));
    bench(r, "opaque Rc<String>, by value", || node.clone(), lean::same_node);
    bench(r, "opaque [u8; 1024], by value", || blob.clone(), lean::same_blob);

    let width = rows.iter().map(|row| row.name.len()).max().unwrap_or(0);
    println!("{:<width$}  {:>10}  {:>10}", "case", "median ns", "min ns");
    for row in &rows {
        println!("{:<width$}  {:>10.1}  {:>10.1}", row.name, row.median, row.min);
    }
}
