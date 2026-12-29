// SPDX-License-Identifier: MIT
//! Packets between guests, with drivers that are honest and some that are not.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use core::cell::RefCell;
use std::rc::Rc;

use odo_buffers::Memory;
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::Rings;
use odo_socket::{address, Driver, Relay, Served, Told};
use odo_types::{Ipa, Untrusted};

const POOL: u64 = 0x40e0_0000;
const SIZE: usize = 0x4_0000;
const FEATURES: u64 = 1 << 29;

/// For how long a packet waits.
const PATIENCE: u64 = 100;

/// Operations.
const REQUEST: u16 = 1;
const RESPONSE: u16 = 2;
const RESET: u16 = 3;
const DATA: u16 = 5;

/// The memory that a guest shares, and how often each byte of it was read.
struct Pool {
    bytes: Vec<u8>,
    reads: Vec<u8>,
}

#[derive(Clone)]
struct Shared(Rc<RefCell<Pool>>);

impl Memory for Shared {
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]) {
        assert!(at + into.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        let pool = &mut *self.0.borrow_mut();
        into.copy_from_slice(&pool.bytes[at..at + into.len()]);
        pool.reads[at..at + into.len()]
            .iter_mut()
            .for_each(|n| *n += 1);
    }
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        assert!(at + from.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        self.0.borrow_mut().bytes[at..at + from.len()].copy_from_slice(from);
    }
}

/// One of a guest's queues.  Its rings are not in the pool.
#[derive(Default)]
struct Queue {
    descriptors: Vec<[u64; 2]>,
    heads: Vec<u16>,
    used: Vec<u64>,
}

#[derive(Clone, Default)]
struct Ring(Rc<RefCell<Queue>>);

impl Ring {
    /// Adds a chain of these buffers: where in the pool, how long, and whether the device writes.
    fn add(&self, buffers: &[(usize, usize, bool)]) {
        let mut queue = self.0.borrow_mut();
        let first = queue.descriptors.len();
        queue.heads.push(first as u16);
        for (n, (at, length, writable)) in (1..).zip(buffers) {
            let more = n < buffers.len();
            let flags = u64::from(more) | u64::from(*writable) << 1;
            let next = if more { (first + n) as u64 } else { 0 };
            queue
                .descriptors
                .push([POOL + *at as u64, *length as u64 | flags << 32 | next << 48]);
        }
    }

    fn used(&self) -> Vec<u64> {
        self.0.borrow().used.clone()
    }
}

impl Rings for Ring {
    fn published(&mut self) -> Untrusted<u16> {
        Untrusted::new(self.0.borrow().heads.len() as u16)
    }
    fn head(&mut self, place: usize) -> Untrusted<u16> {
        Untrusted::new(self.0.borrow().heads[place])
    }
    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        self.0.borrow().descriptors[entry].map(Untrusted::new)
    }
    fn put(&mut self, place: usize, element: u64) {
        let mut queue = self.0.borrow_mut();
        assert_eq!(place, queue.used.len());
        queue.used.push(element);
    }
    fn publish(&mut self, index: u16) {
        assert_eq!(usize::from(index), self.0.borrow().used.len());
    }
    fn wish(&mut self, _: bool) -> Untrusted<u16> {
        Untrusted::new(0)
    }
    fn listen(&mut self, _: u16) {}
}

/// A packet as its header says it, but for the counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Packet {
    from: u64,
    to: u64,
    ports: [u32; 2],
    length: usize,
    operation: u16,
}

impl Packet {
    fn new(from: u32, to: u32, operation: u16, length: usize) -> Self {
        Self {
            from: address(from),
            to: address(to),
            ports: [1025, 80],
            length,
            operation,
        }
    }

    /// The reset that answers it.
    fn refused(self) -> Self {
        Self {
            from: self.to,
            to: self.from,
            ports: [self.ports[1], self.ports[0]],
            length: 0,
            operation: RESET,
        }
    }

    fn bytes(self) -> Vec<u8> {
        let mut bytes = [self.from.to_le_bytes(), self.to.to_le_bytes()].concat();
        for word in [self.ports[0], self.ports[1], self.length as u32] {
            bytes.extend(word.to_le_bytes());
        }
        bytes.extend([1_u16, self.operation].map(u16::to_le_bytes).concat());
        bytes.extend([0, 0x4_0000, 77].map(u32::to_le_bytes).concat());
        bytes
    }

    fn read(bytes: &[u8]) -> Self {
        let number = |at: usize, count: usize| {
            let part = bytes[at..at + count].iter().rev();
            part.fold(0_u64, |sum, byte| sum << 8 | u64::from(*byte))
        };
        assert_eq!(number(28, 2), 1);
        Self {
            from: number(0, 8),
            to: number(8, 8),
            ports: [number(16, 4) as u32, number(20, 4) as u32],
            length: number(24, 4) as usize,
            operation: number(30, 2) as u16,
        }
    }
}

/// A guest's driver.
struct Guest {
    pool: Shared,
    incoming: Ring,
    outgoing: Ring,
    /// Where in the pool the next buffer goes, and where those to receive packets are.
    next: usize,
    rooms: Vec<usize>,
}

impl Guest {
    fn new() -> Self {
        let pool = Pool {
            bytes: vec![0xee; SIZE],
            reads: vec![0; SIZE],
        };
        Self {
            pool: Shared(Rc::new(RefCell::new(pool))),
            incoming: Ring::default(),
            outgoing: Ring::default(),
            next: 0,
            rooms: Vec::new(),
        }
    }

    fn driver(&self) -> Driver<Ring, Shared> {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(POOL), SIZE as u64).unwrap();
        Driver {
            map,
            memory: self.pool.clone(),
            queues: [&self.incoming, &self.outgoing].map(|ring| Some((64, ring.clone()))),
            features: FEATURES,
        }
    }

    /// Gives a buffer of this length for a packet.
    fn room(&mut self, length: usize) {
        self.incoming.add(&[(self.next, length, true)]);
        self.rooms.push(self.next);
        self.next += length;
    }

    /// Sends a packet with data, in buffers that are cut after so many bytes.
    fn send(&mut self, packet: Packet, cuts: &[usize]) -> Vec<u8> {
        let data: Vec<u8> = (0..packet.length)
            .map(|n| (n * 7 + self.next) as u8)
            .collect();
        let bytes = [packet.bytes(), data.clone()].concat();
        self.pool.0.borrow_mut().bytes[self.next..self.next + bytes.len()].copy_from_slice(&bytes);
        let mut buffers = Vec::new();
        let mut at = 0;
        for cut in cuts.iter().copied().chain([bytes.len()]) {
            buffers.push((self.next + at, cut - at, false));
            at = cut;
        }
        self.outgoing.add(&buffers);
        self.next += bytes.len();
        data
    }

    /// What the driver got: each packet with its data.
    fn got(&self) -> Vec<(Packet, Vec<u8>)> {
        let pool = self.pool.0.borrow();
        let used = self.incoming.used();
        let got = used.iter().zip(&self.rooms).map(|(element, room)| {
            let written = (element >> 32) as usize;
            let bytes = &pool.bytes[*room..*room + written];
            let packet = Packet::read(bytes);
            assert_eq!(packet.length, written - 44);
            (packet, bytes[44..].to_vec())
        });
        got.collect()
    }
}

/// Three guests: the first and the second reach each other, and the third reaches nobody.
fn started() -> (Relay<3, 64, 1, Ring, Shared>, [Guest; 3]) {
    let guests = [Guest::new(), Guest::new(), Guest::new()];
    let mut relay = Relay::new([2, 1, 0], PATIENCE);
    for (n, guest) in guests.iter().enumerate() {
        assert!(relay.start(n, guest.driver()));
    }
    (relay, guests)
}

const SIGNAL: Told = Told {
    signal: true,
    broken: false,
};
const BROKEN: Told = Told {
    signal: false,
    broken: true,
};
const NOTHING: Told = Told {
    signal: false,
    broken: false,
};

/// Nothing is left to do.
const fn all_told(told: [Told; 3]) -> Served<3> {
    Served {
        told,
        more: false,
        until: None,
    }
}

#[test]
fn a_stream_goes_both_ways_whole_and_in_order() {
    let (mut relay, [mut a, mut b, _]) = started();
    (0..8).for_each(|_| a.room(4096));
    // The data has to be split over these.
    (0..4).for_each(|_| b.room(1000));
    b.room(4096);
    a.send(Packet::new(0, 1, REQUEST, 0), &[]);
    let first = a.send(Packet::new(0, 1, DATA, 2500), &[44]);
    let second = a.send(Packet::new(0, 1, DATA, 10), &[7, 44, 45]);
    b.send(Packet::new(1, 0, RESPONSE, 0), &[]);
    assert_eq!(relay.serve(16, 0), all_told([SIGNAL, SIGNAL, NOTHING]));
    let got = b.got();
    let lengths: Vec<_> = got.iter().map(|(packet, _)| packet.length).collect();
    assert_eq!(lengths, [0, 956, 956, 588, 10]);
    assert_eq!(got[0].0, Packet::new(0, 1, REQUEST, 0));
    let data: Vec<u8> = got.iter().flat_map(|(_, data)| data.clone()).collect();
    assert_eq!(data, [first, second].concat());
    assert_eq!(a.got(), [(Packet::new(1, 0, RESPONSE, 0), vec![])]);
    // Each buffer came back once, and each byte was read once.
    assert_eq!(a.outgoing.used().len(), 3);
    assert!(a.pool.0.borrow().reads.iter().all(|reads| *reads <= 1));
    assert!(b.pool.0.borrow().reads.iter().all(|reads| *reads <= 1));
}

#[test]
fn a_connection_that_may_not_be_is_refused_and_nobody_else_hears_of_it() {
    let (mut relay, mut guests) = started();
    for guest in &mut guests {
        for _ in 0..8 {
            guest.room(4096);
        }
    }
    // To a guest that it does not reach, to itself, to what stands for the host, and to nobody.
    let [_, _, third] = &mut guests;
    let mut expected = Vec::new();
    for to in [0, 1, 2, 9] {
        let packet = Packet::new(2, to, REQUEST, 0);
        third.send(packet, &[]);
        expected.push((packet.refused(), vec![]));
    }
    let host = Packet {
        to: 2,
        ..Packet::new(2, 0, REQUEST, 0)
    };
    third.send(host, &[]);
    expected.push((host.refused(), vec![]));
    // No reset is answered.
    third.send(Packet::new(2, 0, RESET, 0), &[]);
    assert_eq!(relay.serve(16, 0), all_told([NOTHING, NOTHING, SIGNAL]));
    assert_eq!(guests[2].got(), expected);
    assert_eq!(guests[2].outgoing.used().len(), 6);
    assert!(guests[0].got().is_empty() && guests[1].got().is_empty());
}

#[test]
fn nobody_speaks_as_another() {
    let (mut relay, [mut a, mut b, mut c]) = started();
    for guest in [&mut a, &mut b, &mut c] {
        guest.room(4096);
    }
    c.send(Packet::new(0, 1, REQUEST, 0), &[]);
    a.send(Packet::new(1, 1, REQUEST, 0), &[]);
    assert_eq!(relay.serve(16, 0), all_told([SIGNAL, NOTHING, SIGNAL]));
    assert!([a, b, c].iter().all(|guest| guest.got().is_empty()));
}

#[test]
fn a_packet_waits_for_room_and_holds_up_only_its_sender() {
    let (mut relay, [mut a, mut b, _]) = started();
    a.room(4096);
    b.room(144);
    let data = a.send(Packet::new(0, 1, DATA, 150), &[]);
    b.send(Packet::new(1, 0, DATA, 5), &[]);
    let Served { more, .. } = relay.serve(16, 0);
    assert!(!more);
    // Half of it is there, and the sender's buffers are not back.
    assert_eq!(b.got().len(), 1);
    assert_eq!(a.got().len(), 1);
    assert!(a.outgoing.used().is_empty());
    b.room(144);
    assert_eq!(relay.serve(16, 0).told[0], SIGNAL);
    let got: Vec<u8> = b.got().into_iter().flat_map(|(_, data)| data).collect();
    assert_eq!(got, data);
}

#[test]
fn a_guest_that_takes_nothing_is_waited_for_once() {
    // The first reaches both others, and each of them the first.
    let guests = [Guest::new(), Guest::new(), Guest::new()];
    let mut relay = Relay::<3, 64, 1, Ring, Shared>::new([6, 1, 1], PATIENCE);
    for (n, guest) in guests.iter().enumerate() {
        assert!(relay.start(n, guest.driver()));
    }
    let [mut a, mut b, mut c] = guests;
    (0..8).for_each(|_| a.room(4096));
    c.room(4096);
    b.room(144);
    let [long, short] = [150, 5].map(|length| Packet::new(0, 1, DATA, length));
    a.send(long, &[]);
    a.send(Packet::new(0, 2, REQUEST, 0), &[]);
    // It waits, though time has passed before, and what is for another waits behind it.
    let waits = Served {
        until: Some(1000 + PATIENCE),
        ..all_told([NOTHING; 3])
    };
    let first = relay.serve(16, 1000);
    assert_eq!((first.more, first.until), (waits.more, waits.until));
    assert_eq!(relay.serve(16, 1000 + PATIENCE - 1), waits);
    assert!(a.got().is_empty() && c.got().is_empty());
    // Then its connection is gone, and the other gets what is for it.
    let served = relay.serve(16, 1000 + PATIENCE);
    assert_eq!(served, all_told([SIGNAL, NOTHING, SIGNAL]));
    assert_eq!(a.got(), [(long.refused(), vec![])]);
    assert_eq!(c.got().len(), 1);
    // The next does not wait, and no reset is answered.
    a.send(short, &[]);
    a.send(Packet::new(0, 1, RESET, 0), &[]);
    let served = relay.serve(16, 1001 + PATIENCE);
    assert_eq!((served.more, served.until), (false, None));
    assert_eq!((a.got().len(), a.outgoing.used().len()), (2, 4));
    // Once it takes one it is there again, and is waited for as at first.
    b.room(144);
    a.send(short, &[]);
    a.send(short, &[]);
    let served = relay.serve(16, 5000);
    assert_eq!(served.until, Some(5000 + PATIENCE));
    assert_eq!((a.got().len(), b.got().len()), (2, 2));
}

#[test]
fn a_guest_that_goes_away_resets_what_was_for_it() {
    let (mut relay, [mut a, mut b, _]) = started();
    a.room(4096);
    a.room(4096);
    b.room(144);
    let packet = Packet::new(0, 1, DATA, 150);
    a.send(packet, &[]);
    let _ = relay.serve(16, 0);
    relay.release(1);
    let _ = relay.serve(16, 0);
    assert_eq!(a.got(), [(packet.refused(), vec![])]);
    // One that has not started yet is not there either.
    a.send(Packet::new(0, 1, REQUEST, 0), &[]);
    let _ = relay.serve(16, 0);
    assert_eq!(a.got().len(), 2);
}

#[test]
fn whoever_breaks_a_rule_is_let_go_alone() {
    // A packet that says it has more data than there is.
    let (mut relay, [mut a, mut b, _]) = started();
    b.room(4096);
    let mut packet = Packet::new(0, 1, DATA, 10);
    a.send(packet, &[]);
    packet.length = 11;
    a.pool.0.borrow_mut().bytes[..44].copy_from_slice(&packet.bytes());
    assert_eq!(relay.serve(16, 0).told, [BROKEN, NOTHING, NOTHING]);
    assert!(b.got().is_empty());

    // A header that is too short, and buffers to write in a packet that is sent.
    for buffers in [&[(0, 43, false)][..], &[(0, 44, false), (44, 1, true)]] {
        let (mut relay, [mut a, ..]) = started();
        a.send(Packet::new(0, 1, REQUEST, 0), &[]);
        a.outgoing = Ring::default();
        a.outgoing.add(buffers);
        assert!(relay.start(0, a.driver()));
        assert_eq!(relay.serve(16, 0).told, [BROKEN, NOTHING, NOTHING]);
    }

    // A receiver that gives no room for a header, or for any data.  Its sender is told that the
    // connection is gone.
    for room in [43, 44] {
        let (mut relay, [mut a, mut b, _]) = started();
        a.room(4096);
        b.room(room);
        let packet = Packet::new(0, 1, DATA, 10);
        a.send(packet, &[]);
        assert_eq!(relay.serve(16, 0).told, [SIGNAL, BROKEN, NOTHING]);
        assert_eq!(a.got(), [(packet.refused(), vec![])]);
    }
}

#[test]
fn one_that_sends_without_end_leaves_the_others_their_turn() {
    let (mut relay, [mut a, mut b, _]) = started();
    (0..16).for_each(|_| b.room(100));
    (0..16).for_each(|_| a.room(100));
    (0..16).for_each(|_| {
        a.send(Packet::new(0, 1, DATA, 1), &[]);
    });
    b.send(Packet::new(1, 0, DATA, 1), &[]);
    let Served { more, .. } = relay.serve(2, 0);
    assert!(more);
    assert_eq!((a.got().len(), b.got().len()), (1, 2));
}
