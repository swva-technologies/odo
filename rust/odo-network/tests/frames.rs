// SPDX-License-Identifier: MIT
//! Frames both ways, with a driver that is honest and one that is not.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use std::collections::VecDeque;

use odo_buffers::{Memory, Served};
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::{Refusal, Rings};
use odo_network::{Frames, Network};
use odo_types::{Ipa, Untrusted};

const POOL: u64 = 0x4080_0000;
const SIZE: usize = 0x4000;
const FEATURES: u64 = 1 << 29;
/// The header that a driver sends if nothing is left to do for the packet.
const PLAIN: [u8; 12] = [0; 12];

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

/// Frames that wait.
struct Waiting(VecDeque<Vec<u8>>);

impl Frames for Waiting {
    fn first(&self) -> Option<&[u8]> {
        self.0.front().map(Vec::as_slice)
    }
    fn pass(&mut self) {
        self.0.pop_front();
    }
}

struct Bench {
    guest: Guest,
    map: MemoryMap<1>,
    network: Network<64, 1>,
    receive: Queue,
    send: Queue,
    out: Vec<Vec<u8>>,
}

impl Bench {
    fn new() -> Self {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(POOL), SIZE as u64).unwrap();
        Self {
            guest: Guest {
                pool: vec![0xee; SIZE],
                reads: vec![0; SIZE],
            },
            map,
            network: Network::start([Some(64); 2], FEATURES).unwrap(),
            receive: Queue::default(),
            send: Queue::default(),
            out: Vec::new(),
        }
    }

    /// Puts a header and a frame of `length` bytes at a place in the pool.
    fn place(&mut self, at: usize, header: [u8; 12], length: usize) -> Vec<u8> {
        let frame: Vec<u8> = (0..length).map(|n| (n * 7 + length) as u8).collect();
        self.guest.pool[at..at + 12].copy_from_slice(&header);
        self.guest.pool[at + 12..at + 12 + length].copy_from_slice(&frame);
        frame
    }

    fn send(&mut self, most: usize) -> Result<Served, Option<Refusal>> {
        let out = |frame: &[u8]| self.out.push(frame.to_vec());
        self.network
            .send(&self.map, &mut self.send, &mut self.guest, out, most)
    }

    fn receive(&mut self, frames: &mut Waiting, most: usize) -> Result<Served, Option<Refusal>> {
        let (rings, memory) = (&mut self.receive, &mut self.guest);
        self.network.receive(&self.map, rings, memory, frames, most)
    }
}

/// A served queue, by whether the driver is interrupted and whether there may be more.
const fn served(signal: bool, more: bool) -> Served {
    Served { signal, more }
}

#[test]
fn a_frame_leaves_as_the_guest_wrote_it_however_it_is_split() {
    let mut bench = Bench::new();
    let mut sent = Vec::new();
    // In one buffer, with the header in one of its own, and with the header itself split.
    for (at, length, cuts) in [
        (0, 60, &[72][..]),
        (0x1000, 1514, &[12, 1514]),
        (0x2000, 1518, &[5, 4, 3, 700, 818]),
        (0x3000, 14, &[13, 13]),
    ] {
        sent.push(bench.place(at, PLAIN, length));
        let mut from = at as u64;
        let mut buffers = Vec::new();
        for cut in cuts {
            buffers.push((from, *cut, false));
            from += cut;
        }
        bench.send.add(&buffers);
    }
    assert_eq!(bench.send(3), Ok(served(true, true)));
    // The driver asked to hear of the first frame alone.
    assert_eq!(bench.send(3), Ok(served(false, false)));
    assert_eq!(bench.out, sent);
    // The device wrote nothing, and read each byte once at most.
    assert_eq!(bench.send.used, [0, 1, 3, 8]);
    assert!(bench.guest.reads.iter().all(|reads| *reads <= 1));
}

#[test]
fn what_is_no_frame_or_asks_for_work_does_not_leave() {
    // Too short, too long, a sum to finish, a packet to cut up.  The device goes on after what it
    // can forget, and stops at what no driver sends that agreed to what the device offers.
    let [mut sum, mut cut] = [PLAIN; 2];
    sum[0] = 1;
    cut[1] = 1;
    for (header, length, goes_on) in [
        (PLAIN, 13, true),
        (PLAIN, 1519, true),
        (sum, 60, false),
        (cut, 60, false),
    ] {
        let mut bench = Bench::new();
        bench.place(0, header, length);
        bench.send.add(&[(0, 12 + length as u64, false)]);
        let good = bench.place(0x1000, PLAIN, 60);
        bench.send.add(&[(0x1000, 72, false)]);
        let answer = bench.send(8);
        if goes_on {
            assert_eq!(answer, Ok(served(true, false)));
            assert_eq!(bench.out, [good]);
            assert_eq!(bench.send.used, [0, 1]);
        } else {
            assert_eq!(answer, Err(None));
            assert_eq!(bench.out, [[0; 0]; 0]);
        }
    }
}

#[test]
fn a_packet_without_a_header_or_with_room_to_write_breaks_the_device() {
    for buffers in [&[(0, 11, false)][..], &[(0, 72, false), (0x100, 1, true)]] {
        let mut bench = Bench::new();
        bench.place(0, PLAIN, 60);
        bench.send.add(buffers);
        assert_eq!(bench.send(8), Err(None));
        assert!(bench.out.is_empty());
    }
}

#[test]
fn frames_come_in_order_behind_a_header() {
    let mut bench = Bench::new();
    bench.receive.add(&[(0, 1530, true)]);
    bench.receive.add(&[(0x1000, 7, true), (0x1100, 65, true)]);
    let frames = [vec![3; 1518], (0..60).collect(), vec![9; 100]];
    let mut waiting = Waiting(frames.clone().into());
    assert_eq!(bench.receive(&mut waiting, 1), Ok(served(true, true)));
    // The driver gave two chains, so the third frame goes on waiting.
    assert_eq!(bench.receive(&mut waiting, 8), Ok(served(false, false)));
    assert_eq!(waiting.0, [frames[2].clone()]);
    assert_eq!(bench.receive.used, [1530 << 32, 72 << 32 | 1]);
    let header = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0];
    let pool = &bench.guest.pool;
    assert_eq!(pool[..12], header);
    assert_eq!(pool[12..1530], frames[0]);
    assert_eq!(pool[1530], 0xee);
    assert_eq!(
        [&pool[0x1000..0x1007], &pool[0x1100..0x1105]].concat(),
        header
    );
    assert_eq!(pool[0x1105..0x1141], frames[1]);
    assert_eq!(pool[0x1141], 0xee);
    // It comes once there is a chain for it, and with none left there is nothing to do.
    bench.receive.add(&[(0x2000, 1530, true)]);
    assert_eq!(bench.receive(&mut waiting, 8), Ok(served(false, false)));
    assert_eq!(bench.guest.pool[0x200c..0x2070], frames[2]);
    assert_eq!(bench.receive(&mut waiting, 8), Ok(served(false, false)));
}

#[test]
fn a_frame_that_does_not_fit_is_lost_and_the_next_is_not() {
    let mut bench = Bench::new();
    bench.receive.add(&[(0, 71, true)]);
    bench.receive.add(&[(0x1000, 72, true)]);
    let mut waiting = Waiting([vec![1; 60], vec![2; 60]].into());
    assert_eq!(bench.receive(&mut waiting, 8), Ok(served(true, false)));
    assert_eq!(bench.receive.used, [0, 72 << 32 | 1]);
    assert!(bench.guest.pool[..0x1000].iter().all(|byte| *byte == 0xee));
    assert_eq!(bench.guest.pool[0x100c..0x1048], [2; 60]);
}

#[test]
fn a_buffer_outside_the_pool_breaks_the_device() {
    let mut bench = Bench::new();
    bench.send.add(&[(SIZE as u64 - 8, 72, false)]);
    bench.receive.add(&[(SIZE as u64 - 8, 72, true)]);
    assert!(matches!(bench.send(8), Err(Some(_))));
    let mut waiting = Waiting([vec![1; 60]].into());
    assert!(matches!(bench.receive(&mut waiting, 8), Err(Some(_))));
}

#[test]
fn a_queue_that_is_not_enabled_moves_nothing() {
    let mut bench = Bench::new();
    bench.network = Network::start([None; 2], FEATURES).unwrap();
    bench.send.add(&[(0, 72, false)]);
    bench.receive.add(&[(0, 72, true)]);
    let mut waiting = Waiting([vec![1; 60]].into());
    assert_eq!(bench.send(8), Ok(served(false, false)));
    assert_eq!(bench.receive(&mut waiting, 8), Ok(served(false, false)));
    assert_eq!(waiting.0.len(), 1);
    assert!(Network::<64, 1>::start([Some(64), Some(128)], FEATURES).is_none());
}
