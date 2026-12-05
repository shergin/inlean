//! Many threads build tables and read them at once. Every table born in Lean is a clone of the
//! one empty table Lean keeps for every thread, so all of them list alike, on every thread.

use inlean_collections::threads::*;
use std::collections::{HashMap, HashSet};
use std::sync::Barrier;

#[test]
fn threads_build_and_read_at_once() {
    const THREADS: usize = 8;
    let order = threads_keys(100);
    let barrier = Barrier::new(THREADS);
    std::thread::scope(|scope| {
        for t in 0..THREADS {
            let (barrier, order) = (&barrier, &order);
            scope.spawn(move || {
                barrier.wait();
                for k in 0..200u64 {
                    match (t as u64 + k) % 4 {
                        0 => assert_eq!(&threads_keys(100), order),
                        1 => {
                            let m = threads_build(k % 50);
                            let expected: HashMap<u64, String> = (0..k % 50).map(|i| (i, i.to_string())).collect();
                            assert_eq!(m, expected);
                            assert_eq!(threads_lookup(&m, k % 7), expected.get(&(k % 7)).cloned().unwrap_or("-".to_owned()));
                        }
                        2 => {
                            let ws: Vec<String> = (0..k % 30).map(|i| format!("w{}", i % 10)).collect();
                            assert_eq!(threads_words(&ws), ws.iter().cloned().collect::<HashSet<_>>());
                        }
                        _ => assert_eq!(threads_squares(k % 20), (0..k % 20).map(|i| i * i).collect::<Vec<_>>()),
                    }
                }
            });
        }
    });
}

/// Each thread's tables list alike, and no thread leaves a Lean object behind after its first
/// calls.
#[test]
fn every_thread_sees_one_order_and_leaves_nothing() {
    let order = threads_keys(64);
    let words: Vec<String> = (0..40).map(|i| format!("w{i}")).collect();
    let set_order: Vec<String> = threads_words(&words).into_iter().collect();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                threads_build(3);
                threads_words(&words);
                threads_squares(3);
                let live = inlean::__rt::live_objects();
                for _ in 0..10 {
                    assert_eq!(threads_keys(64), order);
                    assert_eq!(threads_build(64).into_keys().collect::<Vec<_>>(), order);
                    assert_eq!(threads_words(&words).into_iter().collect::<Vec<_>>(), set_order);
                    threads_squares(10);
                }
                assert_eq!(inlean::__rt::live_objects(), live);
            });
        }
    });
}
