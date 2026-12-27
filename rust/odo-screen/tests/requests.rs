// SPDX-License-Identifier: MIT
//! Requests from a driver that is honest and one that is not.  What each does to the display is
//! the core's, whose vectors `odo-core-image` replays; these say that a request gets there
//! whole and that its answer gets back.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use std::collections::HashSet;

use odo_buffers::{Memory, Served};
use odo_core_display::{Display, Queue};
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::{Refusal, Rings};
use odo_screen::{Pictures, Run, Screen};
use odo_types::{Ipa, Untrusted};

const POOL: u64 = 0x4080_0000;
const SIZE: usize = 0x8000;
/// Where requests are in the pool, and where answers go.
const ASKED: usize = 0x100;
const ANSWERED: usize = 0x2000;
const SLOT: usize = 0x400;

struct Pool {
    bytes: Vec<u8>,
    /// Every byte that was read.
    read: HashSet<usize>,
}

impl Memory for Pool {
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]) {
        assert!(at + into.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        for (place, into) in (at..).zip(into) {
            assert!(self.read.insert(place), "{place:#x} is read twice");
            *into = self.bytes[place];
        }
    }
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        assert!(at + from.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        self.bytes[at..at + from.len()].copy_from_slice(from);
    }
}

#[derive(Default)]
struct Shared {
    descriptors: Vec<[u64; 2]>,
    heads: Vec<u16>,
    used: Vec<u64>,
}

impl Rings for Shared {
    fn published(&mut self) -> Untrusted<u16> {
        Untrusted::new(self.heads.len() as u16)
    }
    fn head(&mut self, place: usize) -> Untrusted<u16> {
        Untrusted::new(self.heads[place])
    }
    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        self.descriptors[entry].map(Untrusted::new)
    }
    fn put(&mut self, _: usize, element: u64) {
        self.used.push(element);
    }
    fn publish(&mut self, _: u16) {}
    fn wish(&mut self, _: bool) -> Untrusted<u16> {
        Untrusted::new(0)
    }
    fn listen(&mut self, _: u16) {}
}

/// The slots, and the memory that a copy comes from.
struct Slots {
    from: Vec<u8>,
    slots: [[u8; SLOT]; 2],
}

impl Pictures for Slots {
    fn copy(&mut self, run: Run<'_>) {
        assert!(run.from + run.length <= run.piece.length());
        let from = (run.piece.offset() + run.from) as usize;
        let (to, length) = (run.to as usize, run.length as usize);
        self.slots[run.slot][to..to + length].copy_from_slice(&self.from[from..from + length]);
    }
}

struct Bench {
    screen: Screen<2, 3, 16, 1>,
    pool: Pool,
    queue: Shared,
    slots: Slots,
}

impl Bench {
    fn new() -> Self {
        let display = Display::new(SLOT as u64, 640, 480);
        Self {
            screen: Screen::start(display, [Some(16), Some(8)], 1 << 29).unwrap(),
            pool: Pool {
                bytes: vec![0; SIZE],
                read: HashSet::new(),
            },
            queue: Shared::default(),
            slots: Slots {
                from: (0..SIZE).map(|n| (n * 7 % 251) as u8).collect(),
                slots: [[0; SLOT]; 2],
            },
        }
    }

    /// Puts a request of these words in the queue, cut into buffers of these lengths, with room
    /// for so long an answer.
    fn ask(&mut self, words: &[u32], cuts: &[usize], room: usize) {
        self.pool.read.clear();
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let asked = ASKED + 0x100 * self.queue.heads.len();
        self.pool.bytes[asked..asked + bytes.len()].copy_from_slice(&bytes);
        self.pool.bytes[ANSWERED..ANSWERED + 0x1000].fill(0xee);
        let first = self.queue.descriptors.len();
        self.queue.heads.push(first as u16);
        let mut at = asked;
        let mut buffers = Vec::new();
        for length in cuts
            .iter()
            .copied()
            .chain([bytes.len() - cuts.iter().sum::<usize>()])
        {
            buffers.push((at, length, 0));
            at += length;
        }
        if room > 0 {
            buffers.push((ANSWERED, room, 2));
        }
        let last = buffers.len() - 1;
        for (n, (at, length, flags)) in buffers.into_iter().enumerate() {
            let next = if n == last {
                0
            } else {
                1 | (first + n + 1) << 16
            };
            let rest = length as u64 | flags << 32 | (next as u64) << 32;
            self.queue.descriptors.push([POOL + at as u64, rest]);
        }
    }

    fn serve(&mut self, queue: Queue, most: usize) -> Result<Served, Refusal> {
        let mut map = MemoryMap::<1>::new();
        map.add(Use::Ram, Ipa::new(POOL), SIZE as u64).unwrap();
        let (pool, slots) = (&mut self.pool, &mut self.slots);
        self.screen
            .serve(queue, &map, &mut self.queue, pool, slots, most)
    }

    /// Has a request done, and gives the answer's words, as many as were written.
    fn answer(&mut self, words: &[u32], cuts: &[usize]) -> Vec<u32> {
        self.ask(words, cuts, 408);
        let _ = self.serve(Queue::Control, 1).unwrap();
        let written = (self.queue.used.last().unwrap() >> 32) as usize;
        let answer = &self.pool.bytes[ANSWERED..ANSWERED + written];
        assert_eq!(self.pool.bytes[ANSWERED + written], 0xee);
        let words = answer.as_chunks::<4>().0.iter();
        words.map(|word| u32::from_le_bytes(*word)).collect()
    }
}

const fn low(address: u64) -> u32 {
    (address & 0xffff_ffff) as u32
}

const DONE: u32 = 0x1100;

/// A picture of 4 by 3 pixels, number 5, made and attached to these pieces.
fn with_picture(bench: &mut Bench, pieces: &[(u64, u32)], cuts: &[usize]) -> u32 {
    let made = bench.answer(&[0x101, 0, 0, 0, 0, 0, 5, 1, 4, 3], &[]);
    assert_eq!(made[0], DONE);
    let mut words = vec![0x106, 0, 0, 0, 0, 0, 5, pieces.len() as u32];
    for (address, length) in pieces {
        // The last word means nothing.
        words.extend([low(*address), 0, *length, 0xffff_ffff]);
    }
    let answer = bench.answer(&words, cuts);
    assert_eq!(answer.len(), 6);
    answer[0]
}

#[test]
fn the_driver_learns_the_screens_size() {
    let mut bench = Bench::new();
    // With a number that it waits to see again.
    let answer = bench.answer(&[0x100, 1, 77, 88, 0, 0], &[3]);
    assert_eq!(answer.len(), 102);
    assert_eq!(answer[..6], [0x1101, 1, 77, 88, 0, 0]);
    assert_eq!(answer[6..12], [0, 0, 640, 480, 1, 0]);
}

#[test]
fn a_picture_is_copied_from_its_pieces() {
    let pieces = [(POOL + 0x4000, 20), (POOL + 0x3000, 8), (POOL + 0x5000, 40)];
    // The list comes whole, or cut anywhere.
    for cuts in [&[][..], &[32], &[40, 1], &[56], &[24, 8, 16, 16], &[60]] {
        let mut bench = Bench::new();
        assert_eq!(with_picture(&mut bench, &pieces, cuts), DONE);
        let copy = [0x105, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 5, 0];
        assert_eq!(bench.answer(&copy, &[])[0], DONE);
        let from = |at: usize, length| bench.slots.from[at..at + length].to_vec();
        let whole = [from(0x4000, 20), from(0x3000, 8), from(0x5000, 20)].concat();
        assert_eq!(bench.slots.slots[0][..48], whole);
        assert_eq!(bench.slots.slots[0][48..], [0; SLOT - 48]);
        assert_eq!(bench.slots.slots[1], [0; SLOT]);
        // It is on the screen when the driver says so.
        assert_eq!(bench.screen.display().shown(), None);
        let show = [0x103, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 5];
        assert_eq!(bench.answer(&show, &[])[0], DONE);
        assert_eq!(bench.screen.display().shown().unwrap().slot, 0);
    }
}

#[test]
fn memory_outside_the_pool_or_missing_is_not_attached() {
    let refused = 0x1205;
    let good = (POOL + 0x4000, 16);
    for bad in [
        (POOL - 0x1000, 16),
        (POOL + SIZE as u64 - 8, 16),
        (0x1_0000_0000 + POOL, 16),
    ] {
        let mut bench = Bench::new();
        let mut words = vec![0x106, 0, 0, 0, 0, 0, 5, 2];
        for (address, length) in [good, bad] {
            words.extend([low(address), (address >> 32) as u32, length, 0]);
        }
        bench.answer(&[0x101, 0, 0, 0, 0, 0, 5, 1, 4, 3], &[]);
        assert_eq!(bench.answer(&words, &[])[0], refused, "{bad:?}");
    }
    // A list that is shorter than it says, by a piece or by a byte.
    let mut bench = Bench::new();
    bench.answer(&[0x101, 0, 0, 0, 0, 0, 5, 1, 4, 3], &[]);
    let words = [0x106, 0, 0, 0, 0, 0, 5, 2, low(good.0), 0, 16, 0];
    assert_eq!(bench.answer(&words, &[])[0], refused);
    let words = [&words[..], &[low(good.0), 0, 16]].concat();
    assert_eq!(bench.answer(&words, &[])[0], refused);
    // More pieces than a picture may have.
    let mut bench = Bench::new();
    assert_eq!(with_picture(&mut bench, &[good; 4], &[]), 0x1201);
}

#[test]
fn an_answer_is_no_longer_than_its_room() {
    let mut bench = Bench::new();
    for (room, written) in [(1000, 408), (30, 30), (7, 7), (0, 0)] {
        bench.ask(&[0x100, 0, 0, 0, 0, 0], &[], room);
        let _ = bench.serve(Queue::Control, 1).unwrap();
        assert_eq!(bench.queue.used.last().unwrap() >> 32, written);
        let after = &bench.pool.bytes[ANSWERED + written as usize..][..0x100];
        assert_eq!(after, [0xee; 0x100]);
    }
}

#[test]
fn each_queue_has_its_own_requests() {
    let mut bench = Bench::new();
    // Moving the pointer is no request of the control queue.
    let point = [0x301, 0, 0, 0, 0, 0, 0, 30, 40, 0, 0, 0, 0, 0];
    assert_eq!(bench.answer(&point, &[])[0], 0x1200);
    bench.queue = Shared::default();
    bench.ask(&point, &[], 0);
    let served = bench.serve(Queue::Cursor, 8).unwrap();
    assert!(served.signal && !served.more);
    let pointer = bench.screen.display().pointer();
    assert_eq!([pointer.x, pointer.y], [30, 40]);
}

#[test]
fn one_call_does_no_more_than_it_was_asked_to() {
    let mut bench = Bench::new();
    for _ in 0..3 {
        bench.ask(&[0x100, 0, 0, 0, 0, 0], &[], 408);
    }
    assert!(bench.serve(Queue::Control, 2).unwrap().more);
    assert_eq!(bench.queue.used.len(), 2);
    bench.pool.read.clear();
    assert!(!bench.serve(Queue::Control, 2).unwrap().more);
    assert_eq!(bench.queue.used.len(), 3);
}

#[test]
fn a_queue_that_is_not_there_does_nothing_and_one_too_long_is_refused() {
    let display = || Display::<2, 3>::new(SLOT as u64, 640, 480);
    assert!(Screen::<2, 3, 16, 1>::start(display(), [Some(16), Some(32)], 0).is_none());
    let mut bench = Bench::new();
    bench.screen = Screen::start(display(), [Some(16), None], 0).unwrap();
    bench.ask(&[0x300; 14], &[], 0);
    let served = bench.serve(Queue::Cursor, 8).unwrap();
    assert!(!served.signal && !served.more);
    assert_eq!(bench.queue.used, []);
    // A buffer outside the pool breaks the driver.
    bench.queue.descriptors[0][0] = POOL - 0x1000;
    assert!(bench.serve(Queue::Control, 8).is_err());
}
