//! What it costs a value to cross the Rust/Lean boundary: each case calls a Lean function that
//! returns its argument unchanged, so a call is one crossing in and one crossing out.
//!
//! Run with `cargo run --release -p inlean-bench`. Prints the median and the minimum time per
//! call, in nanoseconds, over a number of batches of a few milliseconds each.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hint::black_box;
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};

use inlean::Nat;

mod lean {
    inlean::lean_file!("lean/crossing.lean");
}

/// The same functions with the collections held in an `Arc`, a choice made per block.
mod arc {
    inlean::lean_file!("lean/arc.lean");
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

/// The length of a lent `Label` in bytes, trusted for `Label.size`.
fn label_size(label: &Label) -> u64 {
    black_box(label).0.len() as u64
}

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

/// Lookups inside each call that looks up keys in a map it builds of `KEYS` entries: enough
/// that building the map is about one per cent of the call.
const LOOKUPS: usize = 102_400;

/// Entries of the maps that lookups, counts and listings use.
const KEYS: usize = 1024;

/// Listings of a map of `KEYS` entries inside each call that lists one.
const LISTINGS: usize = 100;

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

/// As `bench`, for a call whose result is its next argument: each call takes what the one before
/// returned, so nothing is made or freed between calls and the time is that of the crossing.
fn bench_passed_back<T>(rows: &mut Vec<Row>, name: &str, first: T, mut call: impl FnMut(T) -> T) {
    let mut state = Some(first);
    bench(rows, name, || (), |()| {
        let value = state.take().expect("each call puts the value back");
        state = Some(call(value));
    });
}

fn print_rows(title: &str, rows: &[Row]) {
    let width = rows.iter().map(|row| row.name.len()).max().unwrap_or(0).max(title.len());
    println!("{:<width$}  {:>10}  {:>10}", title, "median ns", "min ns");
    for row in rows {
        println!("{:<width$}  {:>10.1}  {:>10.1}", row.name, row.median, row.min);
    }
}

/// A key of 16 bytes, different for each `i`.
fn key(i: usize) -> String {
    format!("key-{i:012}")
}

/// A map from `key(i)` to `i` for each `i` below `len`.
fn key_map(len: usize) -> HashMap<String, u64> {
    (0..len).map(|i| (key(i), i as u64)).collect()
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

    // Collections: Rust's own, held by Lean as they are, against Lean's own.
    let map16 = key_map(16);
    let map4k = key_map(4096);
    let strings4k: Vec<String> = (0..4096).map(|i| text(32, i)).collect();
    let numbers4k: Vec<u64> = (0..4096).collect();

    assert_eq!(lean::same_hash_map(map16.clone()), map16);
    assert_eq!(lean::same_hash_map(&map4k), map4k);
    assert_eq!(lean::same_std_map_u64(&map4k), map4k);
    assert_eq!(lean::same_vec_strings(strings.clone()), strings);
    assert_eq!(lean::same_vec_strings(&strings4k), strings4k);
    assert_eq!(lean::same_vec_u64(&numbers4k), numbers4k);
    assert_eq!(lean::same_array_u64(&numbers4k), numbers4k);

    let mut crossings = Vec::new();
    let c = &mut crossings;
    for (len, map) in [(16, &map16), (4096, &map4k)] {
        let name = format!("HashMap String UInt64 {len}");
        bench(c, &format!("{name}, by value"), || map.clone(), lean::same_hash_map);
        bench_passed_back(c, &format!("{name}, by value, passed back"), map.clone(), lean::same_hash_map);
        bench(c, &format!("{name}, by ref"), || (), |()| lean::same_hash_map(map));
        let name = format!("Std.HashMap String UInt64 {len}");
        bench(c, &format!("{name}, by value"), || map.clone(), lean::same_std_map_u64);
        bench_passed_back(c, &format!("{name}, by value, passed back"), map.clone(), lean::same_std_map_u64);
    }
    for (len, v) in [(16, &strings), (4096, &strings4k)] {
        let name = format!("Vec String {len} x 32 B");
        bench(c, &format!("{name}, by value"), || v.clone(), lean::same_vec_strings);
        bench_passed_back(c, &format!("{name}, by value, passed back"), v.clone(), lean::same_vec_strings);
        bench(c, &format!("{name}, by ref"), || (), |()| lean::same_vec_strings(v));
        let name = format!("Array String {len} x 32 B");
        bench(c, &format!("{name}, by value"), || v.clone(), lean::same_strings);
        bench_passed_back(c, &format!("{name}, by value, passed back"), v.clone(), lean::same_strings);
    }
    bench(c, "Vec UInt64 4096, by value", || numbers4k.clone(), lean::same_vec_u64);
    bench_passed_back(c, "Vec UInt64 4096, by value, passed back", numbers4k.clone(), lean::same_vec_u64);
    bench(c, "Vec UInt64 4096, by ref", || (), |()| lean::same_vec_u64(&numbers4k));
    bench(c, "Array UInt64 4096, by value", || numbers4k.clone(), lean::same_array_u64);
    bench_passed_back(c, "Array UInt64 4096, by value, passed back", numbers4k.clone(), lean::same_array_u64);

    // Work inside Lean. Every input is an argument, made before the clock starts and converted
    // the same way for both sides, or is made inside the call by both sides alike.
    let strings64: Vec<String> = (0..64).map(|i| text(32, i)).collect();
    let keys1k: Vec<String> = (0..KEYS).map(key).collect();
    let keys10k: Vec<String> = (0..LOOP).map(key).collect();
    let ukeys1k: Vec<u64> = (0..KEYS as u64).map(|i| mix(i + 1)).collect();
    let ukeys2k: Vec<u64> = (0..2 * KEYS as u64).map(|i| mix(i + 1)).collect();
    let ukeys10k: Vec<u64> = (0..LOOP as u64).map(|i| mix(i + 1)).collect();
    let lookups = LOOKUPS as u64;
    let listings = LISTINGS as u64;

    let expected_push_sum = (0..n).map(|i| 7 + i).sum::<u64>();
    let expected_lookups = (0..lookups).map(|i| i % KEYS as u64).sum::<u64>();
    let counted = |n: u64| {
        let mut counts: HashMap<&String, u64> = HashMap::new();
        for i in 0..n as usize {
            *counts.entry(&keys1k[i % KEYS]).or_default() += 1;
        }
        counts.len() as u64 * 1_000_000 + counts[&keys1k[0]]
    };
    let queued = |n: u64, seed: u64| {
        let mut queue: VecDeque<u64> = (0..64).map(|i| seed + i).collect();
        let mut sum = 0u64;
        for i in 0..n {
            let x = queue.pop_front().unwrap_or(0);
            queue.push_back(x.wrapping_add(i));
            sum = sum.wrapping_add(x);
        }
        sum
    };
    let listed = |rounds: u64| {
        let mut map = key_map(KEYS);
        let mut sum = 0u64;
        for r in 0..rounds {
            map.insert(key(r as usize % KEYS), r);
            sum = map.values().fold(sum, |sum, v| sum.wrapping_add(*v));
        }
        sum
    };
    let hits = (0..lookups).filter(|i| i % (2 * KEYS as u64) < KEYS as u64).count() as u64;

    assert_eq!(lean::vec_push_sum(n, 7), expected_push_sum);
    assert_eq!(lean::array_push_sum(n, 7), expected_push_sum);
    assert_eq!(lean::vec_strings_get_d(n, strings64.clone()), 32 * n);
    assert_eq!(lean::array_strings_get_d(n, &strings64), 32 * n);
    assert_eq!(lean::keys_alone(lookups, &keys1k), 16 * lookups);
    assert_eq!(lean::map_strings_get(lookups, &keys1k), expected_lookups);
    assert_eq!(lean::std_strings_get(lookups, &keys1k), expected_lookups);
    assert_eq!(lean::map_u64_get(lookups, &ukeys1k), expected_lookups);
    assert_eq!(lean::std_u64_get(lookups, &ukeys1k), expected_lookups);
    assert_eq!(lean::map_strings_insert(&keys10k), n);
    assert_eq!(lean::std_strings_insert(&keys10k), n);
    assert_eq!(lean::map_u64_insert(&ukeys10k), n);
    assert_eq!(lean::std_u64_insert(&ukeys10k), n);
    assert_eq!(lean::map_strings_count(n, &keys1k), counted(n));
    assert_eq!(lean::std_strings_count(n, &keys1k), counted(n));
    assert_eq!(lean::set_insert(&ukeys10k), n);
    assert_eq!(lean::std_set_insert(&ukeys10k), n);
    assert_eq!(lean::set_contains(lookups, &ukeys2k), hits);
    assert_eq!(lean::std_set_contains(lookups, &ukeys2k), hits);
    assert_eq!(lean::deque_queue(n, 7), queued(n, 7));
    assert_eq!(lean::array_queue(n, 7), queued(n, 7));
    assert_eq!(lean::map_strings_list(listings, &keys1k), listed(listings));
    assert_eq!(lean::map_strings_values(listings, &keys1k), listed(listings));
    assert_eq!(lean::std_strings_list(listings, &keys1k), listed(listings));
    assert_eq!(lean::map_strings_list_once(key_map(KEYS)), (0..KEYS as u64).sum::<u64>());

    let mut work = Vec::new();
    let w = &mut work;
    bench_loop(w, "Vec UInt64 push, then v[i] sum", LOOP, || (), |()| lean::vec_push_sum(n, 7));
    bench_loop(w, "Array UInt64 push, then xs[i] sum", LOOP, || (), |()| lean::array_push_sum(n, 7));
    bench_loop(w, "Vec String 64 x 32 B getD, size", LOOP, || strings64.clone(), |v| lean::vec_strings_get_d(n, v));
    bench_loop(w, "Array String 64 x 32 B getD, size", LOOP, || (), |()| lean::array_strings_get_d(n, &strings64));
    bench_loop(w, "String keys 1024 alone (loop, key size)", LOOKUPS, || (), |()| lean::keys_alone(lookups, &keys1k));
    bench_loop(w, "HashMap String UInt64 1024 getD", LOOKUPS, || (), |()| lean::map_strings_get(lookups, &keys1k));
    bench_loop(w, "Std.HashMap String UInt64 1024 getD", LOOKUPS, || (), |()| lean::std_strings_get(lookups, &keys1k));
    bench_loop(w, "HashMap String UInt64 insert from empty", LOOP, || (), |()| lean::map_strings_insert(&keys10k));
    bench_loop(w, "Std.HashMap String UInt64 insert from empty", LOOP, || (), |()| lean::std_strings_insert(&keys10k));
    bench_loop(w, "HashMap String UInt64 count (getD, insert)", LOOP, || (), |()| lean::map_strings_count(n, &keys1k));
    bench_loop(w, "Std.HashMap String UInt64 count (getD, insert)", LOOP, || (), |()| lean::std_strings_count(n, &keys1k));
    bench_loop(w, "HashMap UInt64 UInt64 1024 getD", LOOKUPS, || (), |()| lean::map_u64_get(lookups, &ukeys1k));
    bench_loop(w, "Std.HashMap UInt64 UInt64 1024 getD", LOOKUPS, || (), |()| lean::std_u64_get(lookups, &ukeys1k));
    bench_loop(w, "HashMap UInt64 UInt64 insert from empty", LOOP, || (), |()| lean::map_u64_insert(&ukeys10k));
    bench_loop(w, "Std.HashMap UInt64 UInt64 insert from empty", LOOP, || (), |()| lean::std_u64_insert(&ukeys10k));
    bench_loop(w, "HashSet UInt64 insert from empty", LOOP, || (), |()| lean::set_insert(&ukeys10k));
    bench_loop(w, "Std.HashSet UInt64 insert from empty", LOOP, || (), |()| lean::std_set_insert(&ukeys10k));
    bench_loop(w, "HashSet UInt64 1024 contains, half hit", LOOKUPS, || (), |()| lean::set_contains(lookups, &ukeys2k));
    bench_loop(w, "Std.HashSet UInt64 1024 contains, half hit", LOOKUPS, || (), |()| lean::std_set_contains(lookups, &ukeys2k));
    bench_loop(w, "VecDeque UInt64 64 getD 0, popFront, pushBack", LOOP, || (), |()| lean::deque_queue(n, 7));
    bench_loop(w, "Array UInt64 64 queue (front index)", LOOP, || (), |()| lean::array_queue(n, 7));
    let listed_entries = LISTINGS * KEYS;
    bench_loop(w, "HashMap String UInt64 1024 toArray, sum", listed_entries, || (), |()| lean::map_strings_list(listings, &keys1k));
    bench_loop(w, "HashMap String UInt64 1024 values, sum", listed_entries, || (), |()| lean::map_strings_values(listings, &keys1k));
    bench_loop(w, "Std.HashMap String UInt64 1024 fold, sum", listed_entries, || (), |()| lean::std_strings_list(listings, &keys1k));
    let map1k = key_map(KEYS);
    bench_loop(w, "HashMap String UInt64 1024 toArray, last use", KEYS, || map1k.clone(), lean::map_strings_list_once);

    // In place or not. The maps that come out are kept until the next batch is made, so that
    // freeing 65536 strings is not part of the time.
    let map64k = key_map(65536);
    let keys16: Vec<String> = (0..16).map(key).collect();
    let bumped = |map: &HashMap<String, u64>, steps: u64| {
        let mut map = map.clone();
        for i in 0..steps as usize {
            *map.get_mut(&keys16[i % 16]).expect("present") += 1;
        }
        map
    };
    let bumped_shared = |map: &HashMap<String, u64>, steps: u64| {
        let sum = (0..steps as usize).fold(0u64, |acc, i| acc.wrapping_add(map[&keys16[i % 16]].wrapping_add(acc)));
        let mut map = map.clone();
        map.insert("sum".to_owned(), sum);
        map
    };
    const SHARED_LARGE: usize = 16;
    let shared_large = SHARED_LARGE as u64;
    for map in [&map16, &map64k] {
        assert_eq!(lean::map_bump(n, &keys16, map.clone()), bumped(map, n));
    }
    assert_eq!(lean::std_bump(n, &keys16, &map16), bumped(&map16, n));
    assert_eq!(lean::map_bump_shared(n, &keys16, &map16), bumped_shared(&map16, n));
    assert_eq!(lean::map_bump_shared(shared_large, &keys16, &map64k), bumped_shared(&map64k, shared_large));
    assert_eq!(lean::std_bump_shared(n, &keys16, &map16), bumped_shared(&map16, n));

    let mut places = Vec::new();
    let p = &mut places;
    let sink = RefCell::new(Vec::new());
    let keep = |map| sink.borrow_mut().push(map);
    let made = |map: &HashMap<String, u64>| {
        sink.borrow_mut().clear();
        map.clone()
    };
    bench_loop(p, "HashMap String UInt64 16, count in place", LOOP, || made(&map16), |m| keep(lean::map_bump(n, &keys16, m)));
    bench_loop(p, "HashMap String UInt64 65536, count in place", LOOP, || made(&map64k), |m| keep(lean::map_bump(n, &keys16, m)));
    bench_loop(p, "Std.HashMap String UInt64 16, count in place", LOOP, || made(&map16), |m| keep(lean::std_bump(n, &keys16, m)));
    bench_loop(p, "HashMap String UInt64 16, old map kept", LOOP, || made(&map16), |m| keep(lean::map_bump_shared(n, &keys16, m)));
    bench_loop(
        p,
        &format!("HashMap String UInt64 65536, old map kept ({SHARED_LARGE} steps)"),
        SHARED_LARGE,
        || made(&map64k),
        |m| keep(lean::map_bump_shared(shared_large, &keys16, m)),
    );
    bench_loop(p, "Std.HashMap String UInt64 16, old map kept", LOOP, || made(&map16), |m| keep(lean::std_bump_shared(n, &keys16, m)));
    drop(sink);

    // Lending: a held value passed by reference is read where it is, and cloned only where
    // Lean needs one of its own. Each read-only call by reference is set against the same call
    // by value, which moves the value in and frees it in Lean, and against Lean's own type.
    let numbers16: Vec<u64> = (0..16).collect();
    let present = key(5);
    let added = key(1 << 20);
    for (len, map) in [(16usize, &map16), (4096, &map4k)] {
        let with_added = |map: &HashMap<String, u64>| {
            let mut map = map.clone();
            map.insert(added.clone(), 9);
            map
        };
        assert_eq!(lean::map_get_d(map, present.as_str()), 5);
        assert_eq!(lean::map_get_d(map.clone(), present.as_str()), 5);
        assert_eq!(lean::std_get_d(map, present.as_str()), 5);
        assert_eq!(lean::map_insert(map, added.as_str(), 9), with_added(map));
        assert_eq!(lean::map_insert(map.clone(), added.as_str(), 9), with_added(map));
        assert_eq!(map.len(), len);
    }
    for v in [&strings, &strings4k] {
        let len = v.len() as u64;
        assert_eq!(lean::vec_strings_size(v), len);
        assert_eq!(lean::vec_strings_size(v.clone()), len);
        assert_eq!(lean::array_strings_size(v), len);
        assert_eq!(lean::vec_string_at(v, 3), v[3]);
        assert_eq!(lean::vec_string_at(v.clone(), 3), v[3]);
        assert_eq!(lean::array_string_at(v, 3), v[3]);
    }
    for v in [&numbers16, &numbers4k] {
        let sum = v.iter().sum::<u64>();
        assert_eq!(lean::vec_sum(v), sum);
        assert_eq!(lean::vec_sum(v.clone()), sum);
        assert_eq!(lean::array_sum(v), sum);
    }
    assert_eq!(lean::label_size(&label), 64);
    assert_eq!(lean::label_size(label.clone()), 64);
    assert_eq!(lean::counter_value(&counter), Nat::from(42u64));
    assert_eq!(lean::counter_value(counter.clone()), Nat::from(42u64));

    let mut lends = Vec::new();
    let d = &mut lends;
    for (len, map) in [(16, &map16), (4096, &map4k)] {
        let name = format!("HashMap String UInt64 {len}");
        bench(d, &format!("{name} getD, by ref"), || (), |()| lean::map_get_d(map, present.as_str()));
        bench(d, &format!("{name} getD, by value"), || map.clone(), |m| lean::map_get_d(m, present.as_str()));
        bench(d, &format!("Std.{name} getD, by ref"), || (), |()| lean::std_get_d(map, present.as_str()));
    }
    for v in [&strings, &strings4k] {
        let name = format!("Vec String {} x 32 B", v.len());
        let array = format!("Array String {} x 32 B", v.len());
        bench(d, &format!("{name} size, by ref"), || (), |()| lean::vec_strings_size(v));
        bench(d, &format!("{name} size, by value"), || v.clone(), lean::vec_strings_size);
        bench(d, &format!("{array} size, by ref"), || (), |()| lean::array_strings_size(v));
        bench(d, &format!("{name} getD 3, by ref"), || (), |()| lean::vec_string_at(v, 3));
        bench(d, &format!("{name} getD 3, by value"), || v.clone(), |v| lean::vec_string_at(v, 3));
        bench(d, &format!("{array} getD 3, by ref"), || (), |()| lean::array_string_at(v, 3));
    }
    for v in [&numbers16, &numbers4k] {
        let len = v.len();
        bench_loop(d, &format!("Vec UInt64 {len} sum by index, by ref, per element"), len, || (), |()| lean::vec_sum(v));
        bench_loop(d, &format!("Vec UInt64 {len} sum by index, by value, per element"), len, || v.clone(), lean::vec_sum);
        bench_loop(d, &format!("Array UInt64 {len} sum by index, by ref, per element"), len, || (), |()| lean::array_sum(v));
    }
    bench(d, "opaque String 64 B, trusted size (@&), by ref", || (), |()| lean::label_size(&label));
    bench(d, "opaque String 64 B, trusted size (@&), by value", || label.clone(), lean::label_size);
    bench(d, "foreign Counter, trusted value (@&), by ref", || (), |()| lean::counter_value(&counter));
    bench(d, "foreign Counter, trusted value (@&), by value", || counter.clone(), lean::counter_value);
    for (len, map) in [(16, &map16), (4096, &map4k)] {
        let name = format!("HashMap String UInt64 {len} insert");
        bench(d, &format!("{name}, by ref"), || (), |()| lean::map_insert(map, added.as_str(), 9));
        bench(d, &format!("{name}, by value"), || map.clone(), |m| lean::map_insert(m, added.as_str(), 9));
        bench_passed_back(d, &format!("{name}, by value, passed back"), map.clone(), |m| {
            lean::map_insert(m, added.as_str(), 9)
        });
    }

    // Collections held in an `Arc`, each next to the same function on the collection held as
    // itself, timed again here so that the pair comes from the same moment.
    let fresh = |map: &HashMap<String, u64>| Arc::new(map.clone());
    let table: Vec<Vec<u64>> = (0..64u64).map(|r| (0..1024).map(|i| r * 1024 + i).collect()).collect();
    let arc_rows: Vec<Arc<Vec<u64>>> = table.iter().cloned().map(Arc::new).collect();
    let rows_expected = (0..n).fold(0u64, |acc, i| acc.wrapping_add((i % 64) * 1024 + i % 1024));
    let arc4k = fresh(&map4k);
    let paired = |map: &HashMap<String, u64>| {
        let mut changed = map.clone();
        changed.insert(added.clone(), 9);
        (map.clone(), changed)
    };

    assert_eq!(arc::arc_map_strings_get(lookups, &keys1k), expected_lookups);
    assert_eq!(arc::arc_map_strings_insert(&keys10k), n);
    assert_eq!(arc::arc_map_strings_count(n, &keys1k), counted(n));
    assert_eq!(arc::arc_vec_push_sum(n, 7), expected_push_sum);
    for map in [&map16, &map64k] {
        let unique = fresh(map);
        let before = Arc::as_ptr(&unique);
        let out = arc::arc_map_bump(n, &keys16, unique);
        assert_eq!(Arc::as_ptr(&out), before, "a unique map is changed in place");
        assert_eq!(*out, bumped(map, n));
    }
    assert_eq!(*arc::arc_map_bump_shared(n, &keys16, fresh(&map16)), bumped_shared(&map16, n));
    assert_eq!(*arc::arc_map_bump_shared(shared_large, &keys16, fresh(&map64k)), bumped_shared(&map64k, shared_large));
    assert!(Arc::ptr_eq(&arc::arc_same_hash_map(&arc4k), &arc4k));
    assert!(Arc::ptr_eq(&arc::arc_same_hash_map(arc4k.clone()), &arc4k));
    assert_eq!(lean::rows_read(n, &table), rows_expected);
    assert_eq!(arc::arc_rows_read(n, &arc_rows), rows_expected);
    for map in [&map16, &map4k] {
        let shared = fresh(map);
        assert_eq!(lean::map_and_changed(map, added.as_str(), 9), paired(map));
        assert_eq!(lean::map_and_changed(map.clone(), added.as_str(), 9), paired(map));
        let (same, changed) = arc::arc_map_and_changed(&shared, added.as_str(), 9);
        assert!(Arc::ptr_eq(&same, &shared));
        assert_eq!((*same).clone(), paired(map).0);
        assert_eq!((*changed).clone(), paired(map).1);
        let (same, changed) = arc::arc_map_and_changed(fresh(map), added.as_str(), 9);
        assert_eq!(((*same).clone(), (*changed).clone()), paired(map));
    }

    let mut arcs = Vec::new();
    let a = &mut arcs;
    let lean_sink = RefCell::new(Vec::new());
    let arc_sink = RefCell::new(Vec::new());
    let made_lean = |map: &HashMap<String, u64>| {
        lean_sink.borrow_mut().clear();
        map.clone()
    };
    let made_arc = |map: &HashMap<String, u64>| {
        arc_sink.borrow_mut().clear();
        fresh(map)
    };
    let keep_lean = |map| lean_sink.borrow_mut().push(map);
    let keep_arc = |map| arc_sink.borrow_mut().push(map);
    // Per step, nothing shared.
    bench_loop(a, "HashMap String UInt64 1024 getD", LOOKUPS, || (), |()| lean::map_strings_get(lookups, &keys1k));
    bench_loop(a, "  as Arc", LOOKUPS, || (), |()| arc::arc_map_strings_get(lookups, &keys1k));
    bench_loop(a, "HashMap String UInt64 insert from empty", LOOP, || (), |()| lean::map_strings_insert(&keys10k));
    bench_loop(a, "  as Arc", LOOP, || (), |()| arc::arc_map_strings_insert(&keys10k));
    bench_loop(a, "HashMap String UInt64 count (getD, insert)", LOOP, || (), |()| lean::map_strings_count(n, &keys1k));
    bench_loop(a, "  as Arc", LOOP, || (), |()| arc::arc_map_strings_count(n, &keys1k));
    for map in [&map16, &map64k] {
        let name = format!("HashMap String UInt64 {}, count in place", map.len());
        bench_loop(a, &name, LOOP, || made_lean(map), |m| keep_lean(lean::map_bump(n, &keys16, m)));
        bench_loop(a, "  as Arc", LOOP, || made_arc(map), |m| keep_arc(arc::arc_map_bump(n, &keys16, m)));
    }
    bench_loop(a, "Vec UInt64 push, then v[i] sum", LOOP, || (), |()| lean::vec_push_sum(n, 7));
    bench_loop(a, "  as Arc", LOOP, || (), |()| arc::arc_vec_push_sum(n, 7));
    // Where something is shared.
    for map in [&map16, &map4k] {
        let name = format!("HashMap String UInt64 {}, same", map.len());
        let shared = fresh(map);
        bench(a, &format!("{name}, by ref"), || (), |()| lean::same_hash_map(map));
        bench(a, "  as Arc", || (), |()| arc::arc_same_hash_map(&shared));
        bench_passed_back(a, &format!("{name}, by value, passed back"), map.clone(), lean::same_hash_map);
        bench_passed_back(a, "  as Arc", fresh(map), arc::arc_same_hash_map);
    }
    bench_loop(a, "Vec (Vec UInt64) 64 x 1024, getD row, getD, by ref", LOOP, || (), |()| lean::rows_read(n, &table));
    bench_loop(a, "  inner Vec UInt64 as Arc", LOOP, || (), |()| arc::arc_rows_read(n, &arc_rows));
    for map in [&map16, &map4k] {
        let name = format!("HashMap String UInt64 {}, (m, m.insert k v)", map.len());
        let shared = fresh(map);
        bench(a, &format!("{name}, by ref"), || (), |()| lean::map_and_changed(map, added.as_str(), 9));
        bench(a, "  as Arc", || (), |()| arc::arc_map_and_changed(&shared, added.as_str(), 9));
        bench(a, &format!("{name}, by value"), || map.clone(), |m| lean::map_and_changed(m, added.as_str(), 9));
        bench(a, "  as Arc", || fresh(map), |m| arc::arc_map_and_changed(m, added.as_str(), 9));
    }
    bench_loop(a, "HashMap String UInt64 16, old map kept", LOOP, || made_lean(&map16), |m| {
        keep_lean(lean::map_bump_shared(n, &keys16, m))
    });
    bench_loop(a, "  as Arc", LOOP, || made_arc(&map16), |m| keep_arc(arc::arc_map_bump_shared(n, &keys16, m)));
    bench_loop(
        a,
        &format!("HashMap String UInt64 65536, old map kept ({SHARED_LARGE} steps)"),
        SHARED_LARGE,
        || made_lean(&map64k),
        |m| keep_lean(lean::map_bump_shared(shared_large, &keys16, m)),
    );
    bench_loop(a, "  as Arc", SHARED_LARGE, || made_arc(&map64k), |m| {
        keep_arc(arc::arc_map_bump_shared(shared_large, &keys16, m))
    });
    // Crossing of the `Arc` itself.
    bench(a, "Arc<HashMap<String, u64>> 4096, same, by value", || arc4k.clone(), arc::arc_same_hash_map);
    bench_passed_back(a, "Arc<HashMap<String, u64>> 4096, same, by value, passed back", arc4k.clone(), arc::arc_same_hash_map);
    bench(a, "Arc<HashMap<String, u64>> 4096, same, by ref", || (), |()| arc::arc_same_hash_map(&arc4k));
    drop((lean_sink, arc_sink));

    // Numbers. A `Nat` beyond the pointer bits is copied where it used to be shared: on a
    // reference, on `clone`, and on the way out of Lean while Lean still holds it.
    let mut huge_limbs = [0u64; 63];
    huge_limbs[62] = 1 << 32;
    let huge = Nat::from_limbs(&huge_limbs);
    let numbers = [("42", &small), ("2^100", &large), ("2^4000", &huge)];
    let small_keys: Vec<Nat> = (0..LOOP as u64).map(|i| Nat::from(mix(i + 1) >> 2)).collect();
    let wide_keys: Vec<Nat> = (0..LOOP as u128).map(|i| Nat::from((1u128 << 64) + mix(i as u64 + 1) as u128)).collect();
    let small_set: HashSet<Nat> = small_keys[..KEYS].iter().cloned().collect();
    let wide_set: HashSet<Nat> = wide_keys[..KEYS].iter().cloned().collect();
    let u64_set: HashSet<u64> = ukeys1k.iter().copied().collect();
    let push_sum = |seed: u128| Nat::from((0..n as u128).map(|i| seed + i).sum::<u128>());

    for (_, x) in numbers {
        assert_eq!(lean::same_nat(x), *x);
        assert_eq!(lean::same_nat(x.clone()), *x);
        assert_eq!(lean::nat_pair(x), ((*x).clone(), (*x).clone()));
    }
    assert!(small_set.contains(&small_keys[7]) && wide_set.contains(&wide_keys[7]) && u64_set.contains(&ukeys1k[7]));
    assert_eq!(lean::vec_nat_push_sum(n, 7u64), push_sum(7));
    assert_eq!(lean::vec_nat_push_sum(n, 1u128 << 100), push_sum(1 << 100));
    for keys in [&small_keys, &wide_keys] {
        assert_eq!(lean::map_nat_get(lookups, &keys[..KEYS]), expected_lookups);
        assert_eq!(lean::map_nat_insert(keys), n);
    }

    let mut nums = Vec::new();
    let m = &mut nums;
    for (name, x) in numbers {
        bench(m, &format!("Nat {name}, by value"), || x.clone(), lean::same_nat);
        bench(m, &format!("Nat {name}, by ref"), || (), |()| lean::same_nat(x));
        bench(m, &format!("Nat {name}, clone and drop in Rust"), || (), |()| x.clone());
        bench(m, &format!("Nat {name}, (n, n) by value"), || x.clone(), lean::nat_pair);
    }
    bench(m, "HashSet<u64> 1024 contains", || (), |()| u64_set.contains(black_box(&ukeys1k[7])));
    bench(m, "HashSet<Nat> 1024 small contains", || (), |()| small_set.contains(black_box(&small_keys[7])));
    bench(m, "HashSet<Nat> 1024 2 limbs contains", || (), |()| wide_set.contains(black_box(&wide_keys[7])));
    bench_loop(m, "Vec UInt64 push, then v[i] sum", LOOP, || (), |()| lean::vec_push_sum(n, 7));
    bench_loop(m, "Vec Nat small push, then v[i] sum", LOOP, || (), |()| lean::vec_nat_push_sum(n, 7u64));
    bench_loop(m, "Vec Nat 2 limbs push, then v[i] sum", LOOP, || (), |()| lean::vec_nat_push_sum(n, 1u128 << 100));
    bench_loop(m, "HashMap UInt64 UInt64 1024 getD", LOOKUPS, || (), |()| lean::map_u64_get(lookups, &ukeys1k));
    bench_loop(m, "HashMap Nat UInt64 1024 small getD", LOOKUPS, || (), |()| lean::map_nat_get(lookups, &small_keys[..KEYS]));
    bench_loop(m, "HashMap Nat UInt64 1024 2 limbs getD", LOOKUPS, || (), |()| lean::map_nat_get(lookups, &wide_keys[..KEYS]));
    bench_loop(m, "HashMap UInt64 UInt64 insert from empty", LOOP, || (), |()| lean::map_u64_insert(&ukeys10k));
    bench_loop(m, "HashMap Nat UInt64 small insert from empty", LOOP, || (), |()| lean::map_nat_insert(&small_keys));
    bench_loop(m, "HashMap Nat UInt64 2 limbs insert from empty", LOOP, || (), |()| lean::map_nat_insert(&wide_keys));

    // Operations that take a function, per element, each next to what a block did without
    // them. The collections are lent, except to `filter`, which takes its own.
    let evens = |v: &[u64]| v.iter().copied().filter(|x| x % 2 == 0).collect::<Vec<_>>();
    let even_map = |m: &HashMap<String, u64>| m.iter().filter(|(_, v)| *v % 2 == 0).map(|(k, v)| (k.clone(), *v)).collect::<HashMap<_, _>>();
    for v in [&numbers16, &numbers4k] {
        let sum = v.iter().sum::<u64>();
        assert_eq!(lean::vec_fold_sum(v), sum);
        assert_eq!(lean::array_fold_sum(v), sum);
        assert_eq!(lean::vec_filter_even(v.clone()), evens(v));
        assert_eq!(lean::vec_filter_even_rebuilt(v.clone()), evens(v));
        assert_eq!(lean::array_filter_even(v.clone()), evens(v));
    }
    for v in [&strings, &strings4k] {
        let length = Nat::from(v.iter().map(|s| s.chars().count() as u64).sum::<u64>());
        assert_eq!(lean::vec_strings_fold_length(v), length);
        assert_eq!(lean::vec_strings_length_by_index(v), length);
    }
    for map in [&map16, &map4k] {
        let sum = map.values().sum::<u64>();
        assert_eq!(lean::map_fold_sum(map), sum);
        assert_eq!(lean::map_strings_list_once(map), sum);
        assert_eq!(lean::std_fold_sum(map), sum);
        assert_eq!(lean::map_filter_even(map.clone()), even_map(map));
        assert_eq!(lean::map_filter_even_rebuilt(map.clone()), even_map(map));
        assert_eq!(lean::std_filter_even(map.clone()), even_map(map));
    }
    let mut functions = Vec::new();
    let f = &mut functions;
    for v in [&numbers16, &numbers4k] {
        let len = v.len();
        bench_loop(f, &format!("Vec UInt64 {len} foldl (+), by ref"), len, || (), |()| lean::vec_fold_sum(v));
        bench_loop(f, &format!("Vec UInt64 {len} sum by v[i], by ref"), len, || (), |()| lean::vec_sum(v));
        bench_loop(f, &format!("Array UInt64 {len} foldl (+), by ref"), len, || (), |()| lean::array_fold_sum(v));
    }
    for v in [&strings, &strings4k] {
        let len = v.len();
        bench_loop(f, &format!("Vec String {len} x 32 B foldl length, by ref"), len, || (), |()| lean::vec_strings_fold_length(v));
        bench_loop(f, &format!("Vec String {len} x 32 B length by v[i], by ref"), len, || (), |()| lean::vec_strings_length_by_index(v));
    }
    for map in [&map16, &map4k] {
        let len = map.len();
        bench_loop(f, &format!("HashMap String UInt64 {len} fold, sum, by ref"), len, || (), |()| lean::map_fold_sum(map));
        bench_loop(f, &format!("HashMap String UInt64 {len} toArray, foldl, by ref"), len, || (), |()| lean::map_strings_list_once(map));
        bench_loop(f, &format!("Std.HashMap String UInt64 {len} fold, sum, by ref"), len, || (), |()| lean::std_fold_sum(map));
    }
    for v in [&numbers16, &numbers4k] {
        let len = v.len();
        bench_loop(f, &format!("Vec UInt64 {len} filter, by value"), len, || v.clone(), lean::vec_filter_even);
        bench_loop(f, &format!("Vec UInt64 {len} toArray, filter, ofArray, by value"), len, || v.clone(), lean::vec_filter_even_rebuilt);
        bench_loop(f, &format!("Array UInt64 {len} filter, by value"), len, || v.clone(), lean::array_filter_even);
    }
    for map in [&map16, &map4k] {
        let len = map.len();
        bench_loop(f, &format!("HashMap String UInt64 {len} filter, by value"), len, || map.clone(), lean::map_filter_even);
        bench_loop(f, &format!("HashMap String UInt64 {len} toArray, filter, ofArray, by value"), len, || map.clone(), lean::map_filter_even_rebuilt);
        bench_loop(f, &format!("Std.HashMap String UInt64 {len} filter, by value"), len, || map.clone(), lean::std_filter_even);
    }

    print_rows("case", &rows);
    println!();
    print_rows(&format!("foreign level, per iteration of a {LOOP}-step loop in Lean"), &loops);
    println!();
    print_rows("collections, crossing", &crossings);
    println!();
    print_rows(
        &format!("collections, per step in Lean ({LOOP} a call; {LOOKUPS} for 1024; per entry for listings)"),
        &work,
    );
    println!();
    print_rows(&format!("collections, a count in a map taken and returned, per step of {LOOP}"), &places);
    println!();
    print_rows("lending, a call with a held value by reference against by value", &lends);
    println!();
    print_rows("collections held as Arc (indented) against held as themselves", &arcs);
    println!();
    print_rows("numbers: Nat beside UInt64", &nums);
    println!();
    print_rows("functions as arguments, per element", &functions);
}
