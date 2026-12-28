// SPDX-License-Identifier: MIT
//! Text both ways, with a driver that is honest and one that is not.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use odo_buffers::{Memory, Served, Supply};
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::{Refusal, Rings};
use odo_terminal::{Terminal, LONGEST_TEXT};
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
    terminal: Terminal<64, 1>,
    receive: Queue,
    send: Queue,
    out: Vec<u8>,
}

impl Bench {
    fn new() -> Self {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(POOL), SIZE as u64).unwrap();
        Self {
            guest: Guest {
                pool: (0..SIZE).map(|n| (n % 251) as u8).collect(),
                reads: vec![0; SIZE],
            },
            map,
            terminal: Terminal::start([Some(64); 2], FEATURES).unwrap(),
            receive: Queue::default(),
            send: Queue::default(),
            out: Vec::new(),
        }
    }

    fn send(&mut self, most: usize) -> Result<Served, Option<Refusal>> {
        let out = |text: &[u8]| self.out.extend(text);
        self.terminal
            .send(&self.map, &mut self.send, &mut self.guest, out, most)
    }

    fn receive(&mut self, typed: &mut Waiting, most: usize) -> Result<Served, Option<Refusal>> {
        let (rings, memory) = (&mut self.receive, &mut self.guest);
        self.terminal.receive(&self.map, rings, memory, typed, most)
    }
}

/// A served queue, by whether the driver is interrupted and whether there may be more.
const fn served(signal: bool, more: bool) -> Served {
    Served { signal, more }
}

#[test]
fn what_a_guest_writes_comes_out_whole_and_in_order() {
    let mut bench = Bench::new();
    bench.send.add(&[(0, 1, false)]);
    bench.send.add(&[(100, 256, false)]);
    bench.send.add(&[(1000, 300, false), (2000, 700, false)]);
    let pool = bench.guest.pool.clone();
    assert_eq!(bench.send(2), Ok(served(true, true)));
    // The driver asked to hear of the first alone.
    assert_eq!(bench.send(2), Ok(served(false, false)));
    let expected = [
        &pool[..1],
        &pool[100..356],
        &pool[1000..1300],
        &pool[2000..2700],
    ]
    .concat();
    assert_eq!(bench.out, expected);
    // The device wrote nothing, and read each byte once at most.
    assert_eq!(bench.send.used, [0, 1, 2]);
    assert_eq!(bench.guest.pool, pool);
    assert!(bench.guest.reads.iter().all(|reads| *reads <= 1));
}

#[test]
fn a_chain_without_end_gives_no_more_than_the_longest_text() {
    let mut bench = Bench::new();
    bench.send.add(&[(0, 4000, false), (4000, 4000, false)]);
    bench.send.add(&[(9000, 3, false)]);
    assert_eq!(bench.send(8), Ok(served(true, false)));
    let pool = &bench.guest.pool;
    assert_eq!(
        bench.out,
        [&pool[..LONGEST_TEXT], &pool[9000..9003]].concat()
    );
}

#[test]
fn what_is_typed_fills_the_buffers_and_the_rest_waits() {
    let mut bench = Bench::new();
    let before = bench.guest.pool.clone();
    bench.receive.add(&[(0, 4, true), (100, 4, true)]);
    bench.receive.add(&[(200, 64, true)]);
    let mut typed = Waiting {
        bytes: b"root\nsecret\nls\n".to_vec(),
        step: 100,
    };
    assert_eq!(bench.receive(&mut typed, 1), Ok(served(true, true)));
    assert_eq!(typed.bytes, b"ret\nls\n");
    typed.step = 4;
    assert_eq!(bench.receive(&mut typed, 8), Ok(served(false, false)));
    // Two chains are all there were, so the rest goes on waiting.
    assert_eq!(typed.bytes, b"ls\n");
    assert_eq!(bench.receive.used, [8 << 32, 4 << 32 | 2]);
    let pool = &bench.guest.pool;
    assert_eq!(
        [&pool[..4], &pool[100..104], &pool[200..204]].concat(),
        b"root\nsecret\n"
    );
    assert_eq!(pool[204..], before[204..]);
    bench.receive.add(&[(300, 64, true)]);
    assert_eq!(bench.receive(&mut typed, 8), Ok(served(false, false)));
    assert_eq!(bench.guest.pool[300..303], *b"ls\n");
    assert!(typed.bytes.is_empty());
}

#[test]
fn a_chain_of_the_wrong_kind_breaks_the_device() {
    for buffers in [&[(0, 8, true)][..], &[(0, 8, false), (100, 1, true)]] {
        let mut bench = Bench::new();
        bench.send.add(buffers);
        assert_eq!(bench.send(8), Err(None));
        assert!(bench.out.is_empty());
    }
    for buffers in [&[(0, 8, false)][..], &[(0, 8, false), (100, 1, true)]] {
        let mut bench = Bench::new();
        bench.receive.add(buffers);
        let mut typed = Waiting {
            bytes: b"x".to_vec(),
            step: 1,
        };
        assert_eq!(bench.receive(&mut typed, 8), Err(None));
        assert_eq!(typed.bytes, b"x");
    }
    let mut bench = Bench::new();
    bench.send.add(&[(SIZE as u64 - 8, 9, false)]);
    assert!(matches!(bench.send(8), Err(Some(_))));
}

#[test]
fn a_queue_that_is_not_enabled_moves_nothing() {
    let mut bench = Bench::new();
    bench.terminal = Terminal::start([None; 2], FEATURES).unwrap();
    bench.send.add(&[(0, 8, false)]);
    bench.receive.add(&[(0, 8, true)]);
    let mut typed = Waiting {
        bytes: b"x".to_vec(),
        step: 1,
    };
    assert_eq!(bench.send(8), Ok(served(false, false)));
    assert_eq!(bench.receive(&mut typed, 8), Ok(served(false, false)));
    assert_eq!(typed.bytes, b"x");
    assert!(Terminal::<64, 1>::start([Some(64), Some(128)], FEATURES).is_none());
}
