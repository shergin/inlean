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

/// One step of a 64-bit mixer, trusted for `mix`.
fn mix(x: u64) -> u64 {
    (x ^ (x >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9)
}

/// `a * b / c` in 128 bits, trusted for `mulDiv`.
fn mul_div(a: u64, b: u64, c: u64) -> Option<u64> {
    if c == 0 {
        return None;
    }
    u64::try_from(a as u128 * b as u128 / c as u128).ok()
}

// `black_box` keeps the compiler from computing these once for the whole loop: their argument
// does not change from one iteration to the next.

/// The length of a lent string in bytes, trusted for `strSizeLent`.
fn str_size_lent(s: &str) -> u64 {
    black_box(s).len() as u64
}

/// The length of a string given up, trusted for `strSizeOwned`.
fn str_size_owned(s: String) -> u64 {
    black_box(s).len() as u64
}

/// The low 64 bits of a lent `Nat`, trusted for `natLowLent`.
fn nat_low_lent(k: &Nat) -> u64 {
    let k = black_box(k);
    match u128::try_from(k) {
        Ok(value) => value as u64,
        Err(_) => k.to_limbs()[0],
    }
}

/// The low 64 bits of a `Nat` given up, trusted for `natLowOwned`.
fn nat_low_owned(k: Nat) -> u64 {
    nat_low_lent(&k)
}

/// A counter that Lean holds as this Rust value, for the structure `Counter`.
#[derive(Clone, Debug, PartialEq)]
struct Counter(u64);

impl Counter {
    fn incr(self) -> Counter {
        // The model counts in `Nat`: past `u64::MAX` there is no right answer to return.
        Counter(self.0.checked_add(1).expect("counter overflow"))
    }

    fn value(&self) -> Nat {
        Nat::from(self.0)
    }
}

/// Numbers that Lean holds as this Rust value, for the structure `Bag`.
#[derive(Clone, Debug, PartialEq)]
struct Bag(Vec<u64>);

impl Bag {
    /// Adds one to the number at `i` modulo the length, in place.
    fn bump(mut self, i: u64) -> Bag {
        let len = self.0.len() as u64;
        if len > 0 {
            let slot = &mut self.0[(i % len) as usize];
            *slot = slot.wrapping_add(1);
        }
        self
    }
}

/// Iterations of the loop inside each call of a `loop_*` export.
const LOOP: usize = 10_000;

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

/// As `bench`, for a call that runs a loop of `per_call` iterations: the time is per iteration.
fn bench_loop<I, O>(
    rows: &mut Vec<Row>,
    name: &str,
    per_call: usize,
    setup: impl FnMut() -> I,
    call: impl FnMut(I) -> O,
) {
    bench(rows, name, setup, call);
    let row = rows.last_mut().expect("bench adds a row");
    row.median /= per_call as f64;
    row.min /= per_call as f64;
}

fn print_rows(title: &str, rows: &[Row]) {
    let width = rows.iter().map(|row| row.name.len()).max().unwrap_or(0).max(title.len());
    println!("{:<width$}  {:>10}  {:>10}", title, "median ns", "min ns");
    for row in rows {
        println!("{:<width$}  {:>10.1}  {:>10.1}", row.name, row.median, row.min);
    }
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
    let counter = Counter(42);
    assert_eq!(lean::same_counter(counter.clone()), counter);
    assert_eq!(lean::same_counter(&counter), counter);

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

    bench(r, "foreign Counter (u64), by value", || counter.clone(), lean::same_counter);
    bench(r, "foreign Counter (u64), by ref", || (), |()| lean::same_counter(&counter));

    // The foreign level: a loop inside one call, timed per iteration.
    let n = LOOP as u64;
    let text4k = text(4096, 0);
    let big = Nat::from((1u128 << 100) + 12345);
    let bag16 = Bag((0..16).collect());
    let bag64k = Bag((0..65536).collect());
    let mut expected_mix = 7u64;
    let mut expected_mul_div = 7u64;
    for _ in 0..LOOP {
        expected_mix = mix(expected_mix);
        let quotient = mul_div(expected_mul_div, 0xf000_0000_0000_0000, 0xffff_ffff_ffff_ffc5);
        expected_mul_div = quotient.unwrap_or(0).wrapping_add(0x9e37_79b9_7f4a_7c15);
    }
    let bumped = |bag: &Bag| (0..n).fold(bag.clone(), Bag::bump);

    assert_eq!(lean::loop_alone(n, 7), 7 + n);
    assert_eq!(lean::loop_mix_rust(n, 7), expected_mix);
    assert_eq!(lean::loop_mix_lean(n, 7), expected_mix);
    assert_eq!(lean::loop_bitvec_alone(n, 7), 7u64.wrapping_add(n.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
    assert_eq!(lean::loop_mul_div_rust(n, 7), expected_mul_div);
    assert_eq!(lean::loop_mul_div_lean(n, 7), expected_mul_div);
    for s in [&text64, &text4k] {
        let total = s.len() as u64 * n;
        assert_eq!(lean::loop_str_lent(n, s.as_str()), total);
        assert_eq!(lean::loop_str_owned(n, s.as_str()), total);
        assert_eq!(lean::loop_str_lean(n, s.as_str()), total);
    }
    assert_eq!(lean::loop_nat_lent(n, &big), 12345 * n);
    assert_eq!(lean::loop_nat_owned(n, &big), 12345 * n);
    assert_eq!(lean::loop_nat_lean(n, &big), 12345 * n);
    assert_eq!(lean::loop_counter_foreign(n, Counter(5)), Nat::from(5 + n));
    assert_eq!(lean::loop_counter_lean(n, 5u64), Nat::from(5 + n));
    for bag in [&bag16, &bag64k] {
        assert_eq!(lean::loop_bag(n, bag.clone()), bumped(bag));
        assert_eq!(lean::loop_array(n, bag.0.clone()), bumped(bag).0);
    }

    let mut loops = Vec::new();
    let l = &mut loops;
    bench_loop(l, "loop alone (UInt64 + 1), Lean", LOOP, || (), |()| lean::loop_alone(n, 7));
    bench_loop(l, "UInt64 mixer, trusted Rust",LOOP, || (), |()| lean::loop_mix_rust(n, 7));
    bench_loop(l, "UInt64 mixer, Lean", LOOP, || (), |()| lean::loop_mix_lean(n, 7));
    bench_loop(l, "BitVec 64 + constant alone, Lean", LOOP, || (), |()| lean::loop_bitvec_alone(n, 7));
    bench_loop(l, "mulDiv BitVec 64, trusted Rust (u128)", LOOP, || (), |()| lean::loop_mul_div_rust(n, 7));
    bench_loop(l, "mulDiv BitVec 64, Lean model (Nat)", LOOP, || (), |()| lean::loop_mul_div_lean(n, 7));
    bench_loop(l, "String 64 B size, lent (@&), trusted Rust", LOOP, || (), |()| lean::loop_str_lent(n, text64.as_str()));
    bench_loop(l, "String 64 B size, owned, trusted Rust", LOOP, || (), |()| lean::loop_str_owned(n, text64.as_str()));
    bench_loop(l, "String 64 B size, Lean", LOOP, || (), |()| lean::loop_str_lean(n, text64.as_str()));
    bench_loop(l, "String 4 KiB size, lent (@&), trusted Rust", LOOP, || (), |()| lean::loop_str_lent(n, text4k.as_str()));
    bench_loop(l, "String 4 KiB size, owned, trusted Rust", LOOP, || (), |()| lean::loop_str_owned(n, text4k.as_str()));
    bench_loop(l, "String 4 KiB size, Lean", LOOP, || (), |()| lean::loop_str_lean(n, text4k.as_str()));
    bench_loop(l, "Nat 2^100 low bits, lent (@&), trusted Rust", LOOP, || (), |()| lean::loop_nat_lent(n, &big));
    bench_loop(l, "Nat 2^100 low bits, owned, trusted Rust", LOOP, || (), |()| lean::loop_nat_owned(n, &big));
    bench_loop(l, "Nat 2^100 low bits, Lean", LOOP, || (), |()| lean::loop_nat_lean(n, &big));
    bench_loop(l, "Counter incr, foreign (Rust u64)", LOOP, || Counter(5), |c| lean::loop_counter_foreign(n, c));
    bench_loop(l, "Counter incr, Lean structure (Nat)", LOOP, || (), |()| lean::loop_counter_lean(n, 5u64));
    bench_loop(l, "Bag update, foreign Vec<u64> 16", LOOP, || bag16.clone(), |b| lean::loop_bag(n, b));
    bench_loop(l, "Bag update, foreign Vec<u64> 65536", LOOP, || bag64k.clone(), |b| lean::loop_bag(n, b));
    bench_loop(l, "Array UInt64 16 update, Lean", LOOP, || bag16.0.clone(), |xs| lean::loop_array(n, xs));
    bench_loop(l, "Array UInt64 65536 update, Lean", LOOP, || bag64k.0.clone(), |xs| lean::loop_array(n, xs));

    print_rows("case", &rows);
    println!();
    print_rows(&format!("foreign level, per iteration of a {LOOP}-step loop in Lean"), &loops);
}
