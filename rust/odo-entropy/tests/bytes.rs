// SPDX-License-Identifier: MIT
//! Random bytes for a guest that is honest and for one that is greedy.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use odo_buffers::{Memory, Served, Supply};
use odo_core_allowance::{Allowance, Rate};
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::{Refusal, Rings};
use odo_entropy::Entropy;
use odo_types::{Ipa, Untrusted};

const POOL: u64 = 0x4080_0000;
const SIZE: usize = 0x4000;
const FEATURES: u64 = 1 << 29;

/// The memory that the guest shares with the device, and how often each byte of it was read.
struct Guest {
    pool: Vec<u8>,
    reads: Vec<u8>,
}

impl Memory for Guest {
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]) {
        assert!(at + into.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        into.copy_from_slice(&self.pool[at..at + into.len()]);
        self.reads[at..at + into.len()]
            .iter_mut()
            .for_each(|n| *n += 1);
    }
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        assert!(at + from.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        self.pool[at..at + from.len()].copy_from_slice(from);
    }
}

/// One of the guest's queues.  Its rings are not in the pool.
#[derive(Default)]
struct Queue {
    descriptors: Vec<[u64; 2]>,
    heads: Vec<u16>,
    used: Vec<u64>,
}

impl Queue {
    /// Adds a chain of these buffers: where in the pool, how long, and whether the device writes.
    fn add(&mut self, buffers: &[(u64, u64, bool)]) {
        let first = self.descriptors.len();
        self.heads.push(first as u16);
        for (n, (at, length, writable)) in (1..).zip(buffers) {
            let more = n < buffers.len();
            let flags = u64::from(more) | u64::from(*writable) << 1;
            let next = if more { (first + n) as u64 } else { 0 };
            self.descriptors
                .push([POOL + at, length | flags << 32 | next << 48]);
        }
    }
}

impl Rings for Queue {
    fn published(&mut self) -> Untrusted<u16> {
        Untrusted::new(self.heads.len() as u16)
    }
    fn head(&mut self, place: usize) -> Untrusted<u16> {
        Untrusted::new(self.heads[place])
    }
    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        self.descriptors[entry].map(Untrusted::new)
    }
    fn put(&mut self, place: usize, element: u64) {
        assert_eq!(place, self.used.len());
        self.used.push(element);
    }
    fn publish(&mut self, index: u16) {
        assert_eq!(usize::from(index), self.used.len());
    }
    fn wish(&mut self, _: bool) -> Untrusted<u16> {
        Untrusted::new(0)
    }
    fn listen(&mut self, _: u16) {}
}

/// Bytes that wait, of which at most `step` show at once.
struct Waiting {
    bytes: Vec<u8>,
    step: usize,
}

impl Supply for Waiting {
    fn waiting(&self) -> &[u8] {
        &self.bytes[..self.step.min(self.bytes.len())]
    }
    fn pass(&mut self, count: usize) {
        self.bytes.drain(..count);
    }
}

struct Bench {
    guest: Guest,
    map: MemoryMap<1>,
    entropy: Entropy<64, 1>,
    /// 100 bytes at once, and then one every 10 ticks.
    allowance: Allowance,
    queue: Queue,
    supply: Waiting,
}

impl Bench {
    fn new() -> Self {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(POOL), SIZE as u64).unwrap();
        Self {
            guest: Guest {
                pool: vec![0; SIZE],
                reads: vec![0; SIZE],
            },
            map,
            entropy: Entropy::start(64, FEATURES).unwrap(),
            allowance: Allowance::new(Rate::new(10, 1000).unwrap()),
            queue: Queue::default(),
            supply: Waiting {
                bytes: (0..1000_u32).map(|n| (n % 255 + 1) as u8).collect(),
                step: 1000,
            },
        }
    }

    fn fill(&mut self, now: u64, most: usize) -> Result<(Served, Option<u64>), Option<Refusal>> {
        self.entropy.fill(
            &self.map,
            &mut self.queue,
            &mut self.guest,
            &mut self.supply,
            (&mut self.allowance, now),
            most,
        )
    }
}

/// A served queue, by whether the driver is interrupted and whether there may be more.
const fn served(signal: bool, more: bool) -> Served {
    Served { signal, more }
}

#[test]
fn each_byte_is_given_once() {
    let mut bench = Bench::new();
    let all = bench.supply.bytes.clone();
    bench.queue.add(&[(0, 16, true), (100, 16, true)]);
    bench.queue.add(&[(200, 20, true)]);
    assert_eq!(bench.fill(5000, 1), Ok((served(true, true), None)));
    assert_eq!(bench.fill(5000, 8), Ok((served(false, false), None)));
    assert_eq!(bench.queue.used, [32 << 32, 20 << 32 | 2]);
    let pool = &bench.guest.pool;
    let given = [&pool[..16], &pool[100..116], &pool[200..220]].concat();
    assert_eq!(given, all[..52]);
    assert_eq!(bench.supply.bytes, all[52..]);
    // Nothing was written beside the buffers, and nothing read.
    assert_eq!(pool.iter().filter(|byte| **byte != 0).count(), 52);
    assert!(bench.guest.reads.iter().all(|reads| *reads == 0));
}

#[test]
fn a_greedy_guest_gets_its_allowance_and_waits() {
    let mut bench = Bench::new();
    for _ in 0..10 {
        bench.queue.add(&[(0, 64, true)]);
    }
    assert_eq!(bench.fill(5000, 32), Ok((served(true, false), Some(10))));
    // The second buffer has 36 bytes, and the driver does not get it before it has all.
    assert_eq!(bench.queue.used, [64 << 32]);
    assert_eq!(bench.supply.bytes.len(), 900);
    assert_eq!(bench.fill(5009, 32), Ok((served(false, false), Some(1))));
    assert_eq!(bench.fill(5050, 32), Ok((served(false, false), Some(10))));
    assert_eq!(bench.supply.bytes.len(), 895);
    assert_eq!(bench.fill(5279, 32), Ok((served(false, false), Some(1))));
    assert_eq!(bench.queue.used.len(), 1);
    assert_eq!(bench.fill(5280, 32), Ok((served(false, false), Some(10))));
    assert_eq!(bench.queue.used, [64 << 32, 64 << 32 | 1]);
    assert_eq!(bench.supply.bytes.len(), 872);
}

#[test]
fn a_buffer_that_is_filled_in_pieces_is_whole() {
    let mut bench = Bench::new();
    let all = bench.supply.bytes.clone();
    bench.supply.step = 7;
    bench.queue.add(&[(0, 10, true), (100, 20, true)]);
    assert_eq!(bench.fill(5000, 3), Ok((served(false, true), None)));
    assert!(bench.queue.used.is_empty());
    assert_eq!(bench.fill(5000, 3), Ok((served(true, false), None)));
    assert_eq!(bench.queue.used, [30 << 32]);
    let given = [&bench.guest.pool[..10], &bench.guest.pool[100..120]].concat();
    assert_eq!(given, all[..30]);
}

#[test]
fn an_empty_supply_gives_nothing_and_costs_nothing() {
    let mut bench = Bench::new();
    bench.queue.add(&[(0, 64, true)]);
    bench.supply.step = 0;
    assert_eq!(bench.fill(5000, 8), Ok((served(false, false), None)));
    assert!(bench.queue.used.is_empty());
    // It gives what there is.
    bench.supply.step = 7;
    assert_eq!(bench.fill(5000, 1), Ok((served(false, true), None)));
    assert!(bench.queue.used.is_empty());
    assert_eq!(bench.allowance.take(5000, 1000), 93);
}

#[test]
fn a_chain_of_the_wrong_kind_breaks_the_device() {
    for buffers in [&[(0, 8, false)][..], &[(0, 8, false), (100, 8, true)]] {
        let mut bench = Bench::new();
        bench.queue.add(buffers);
        assert_eq!(bench.fill(5000, 8), Err(None));
        assert_eq!(bench.supply.bytes.len(), 1000);
    }
    let mut bench = Bench::new();
    bench.queue.add(&[(SIZE as u64 - 8, 9, true)]);
    assert!(matches!(bench.fill(5000, 8), Err(Some(_))));
    assert!(Entropy::<64, 1>::start(128, FEATURES).is_none());
}
