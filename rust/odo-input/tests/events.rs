// SPDX-License-Identifier: MIT
//! What a guest hears, whether its driver keeps up or not.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use odo_buffers::{Memory, Served};
use odo_core_focus::Keys;
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtio_input::{Event, Kind};
use odo_core_virtqueue::Rings;
use odo_input::{Input, Queues};
use odo_types::{Ipa, Untrusted};

const POOL: u64 = 0x4080_0000;
/// The device's room, and the entries of its driver's queue.
const ROOM: usize = 8;
const ENTRIES: usize = 8;

/// The guest: its memory, and a queue with one buffer in each entry.
struct Guest {
    pool: Vec<u8>,
    /// The bytes of each buffer.
    length: u64,
    given: u16,
    heard: Vec<[u8; 8]>,
    published: usize,
}

struct Pool<'a>(&'a mut Vec<u8>);

impl Memory for Pool<'_> {
    fn read(&mut self, _: &Buffer, _: u64, _: &mut [u8]) {
        unreachable!("the device reads nothing");
    }
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        assert!(at + from.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        self.0[at..at + from.len()].copy_from_slice(from);
    }
}

/// The rings, which are not in the pool.
struct Shared<'a> {
    given: u16,
    length: u64,
    writable: bool,
    /// How many buffers were given back before: the driver waits for the next.
    before: u16,
    used: &'a mut Vec<u64>,
}

impl Rings for Shared<'_> {
    fn published(&mut self) -> Untrusted<u16> {
        Untrusted::new(self.given)
    }
    fn head(&mut self, place: usize) -> Untrusted<u16> {
        Untrusted::new(place as u16)
    }
    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        let flags = if self.writable { 2 << 32 } else { 0 };
        [POOL + 16 * entry as u64, self.length | flags].map(Untrusted::new)
    }
    fn put(&mut self, _: usize, element: u64) {
        self.used.push(element);
    }
    fn publish(&mut self, _: u16) {}
    fn wish(&mut self, _: bool) -> Untrusted<u16> {
        Untrusted::new(self.before)
    }
    fn listen(&mut self, _: u16) {}
}

fn map() -> MemoryMap<1> {
    let mut map = MemoryMap::new();
    map.add(Use::Ram, Ipa::new(POOL), 0x1000).unwrap();
    map
}

impl Guest {
    fn new() -> Self {
        Self {
            pool: vec![0xee; 0x1000],
            length: 8,
            given: 0,
            heard: Vec::new(),
            published: 0,
        }
    }

    /// Gives the device room for so many more events, and hears what it says.
    fn listen(
        &mut self,
        queues: &mut Queues<ENTRIES, 1>,
        input: &mut Input<ROOM>,
        room: u16,
    ) -> Served {
        self.given += room;
        let mut used = Vec::new();
        let mut rings = Shared {
            given: self.given,
            length: self.length,
            writable: true,
            before: self.published as u16,
            used: &mut used,
        };
        let mut memory = Pool(&mut self.pool);
        let served = queues.tell(input, &map(), &mut rings, &mut memory, usize::MAX);
        let served = served.unwrap();
        for element in used {
            // Its buffer, and how many bytes of it were written.
            assert_eq!(element >> 32, 8);
            let at = 16 * (element & 0xffff_ffff) as usize;
            assert_eq!(at, 16 * (self.published % ENTRIES));
            self.published += 1;
            self.heard.push(self.pool[at..at + 8].try_into().unwrap());
        }
        served
    }

    /// Everything heard since the last call.
    fn heard(&mut self) -> Vec<[u8; 8]> {
        core::mem::take(&mut self.heard)
    }
}

fn started() -> Queues<ENTRIES, 1> {
    Queues::start([Some(ENTRIES as u32); 2], 1 << 29).unwrap()
}

const fn key(code: u16, down: bool) -> Event {
    Event::Key { code, down }
}

/// Events as a device writes them.
fn bytes(kind: Kind, events: &[Event]) -> Vec<[u8; 8]> {
    let events = events.iter();
    events.map(|event| kind.encode(*event).unwrap()).collect()
}

#[test]
fn each_device_says_what_is_its_own_and_in_order() {
    let script = [
        key(30, true),
        Event::Report,
        key(0x110, true),
        Event::Report,
        Event::Across(5),
        Event::Downwards(6),
        Event::Report,
    ];
    for (kind, own) in [
        (Kind::Keyboard, [0, 1].as_slice()),
        (Kind::Pointer, &[2, 3, 4, 5, 6]),
    ] {
        let (mut guest, mut queues) = (Guest::new(), started());
        let mut input = Input::new(kind);
        assert!(!input.is_waiting());
        for event in script {
            input.hear(event);
        }
        assert!(input.is_waiting());
        let served = guest.listen(&mut queues, &mut input, 8);
        assert!(served.signal && !served.more && !input.is_waiting());
        let own: Vec<_> = own.iter().map(|n| script[*n]).collect();
        assert_eq!(guest.heard(), bytes(kind, &own));
    }
}

#[test]
fn events_wait_for_the_driver_and_none_is_told_twice() {
    let (mut guest, mut queues) = (Guest::new(), started());
    let mut input = Input::new(Kind::Keyboard);
    let script = [
        key(30, true),
        Event::Report,
        key(30, false),
        Event::Report,
        key(31, true),
        Event::Report,
    ];
    for event in script {
        input.hear(event);
    }
    for room in [0, 1, 2, 0, 3] {
        let served = guest.listen(&mut queues, &mut input, room);
        assert_eq!(served.signal, room > 0);
        // With no buffer left it says that the driver will call.
        assert!(!served.more);
    }
    assert_eq!(guest.heard(), bytes(Kind::Keyboard, &script));
    assert!(!input.is_waiting());
}

/// What a guest believes to be held after what it heard, and where the pointer is.
fn belief(heard: &[[u8; 8]]) -> (Keys, [u32; 2]) {
    let (mut keys, mut place) = (Keys::new(), [0; 2]);
    for [kind, _, low, high, a, b, c, d] in heard {
        let code = u16::from_le_bytes([*low, *high]);
        let value = u32::from_le_bytes([*a, *b, *c, *d]);
        match kind {
            1 => keys.hear(key(code, value == 1)),
            3 => place[usize::from(code)] = value,
            _ => {}
        }
    }
    (keys, place)
}

#[test]
fn a_guest_that_does_not_listen_is_told_what_is_so_in_the_end() {
    for seed in 0..200_u32 {
        let mut number = seed.wrapping_mul(0x9e37_79b9) | 1;
        let mut random = |below: u32| {
            number ^= number << 13;
            number ^= number >> 17;
            number ^= number << 5;
            number % below
        };
        let (mut guest, mut queues) = (Guest::new(), started());
        let kind = [Kind::Keyboard, Kind::Pointer][seed as usize % 2];
        let mut input = Input::new(kind);
        let (mut held, mut place) = (Keys::new(), [0; 2]);
        for _ in 0..random(120) {
            let down = random(2) == 1;
            let event = match (kind, random(3)) {
                (Kind::Keyboard, _) => key(1 + random(100) as u16, down),
                (Kind::Pointer, 0) => key(0x110 + random(3) as u16, down),
                (Kind::Pointer, 1) => {
                    place[0] = random(0x8000);
                    Event::Across(place[0] as u16)
                }
                (Kind::Pointer, _) => {
                    place[1] = random(0x8000);
                    Event::Downwards(place[1] as u16)
                }
            };
            held.hear(event);
            input.hear(event);
            input.hear(Event::Report);
            if random(20) == 0 {
                let _ = guest.listen(&mut queues, &mut input, random(4) as u16);
            }
        }
        let mut rounds = 0;
        while input.is_waiting() {
            let _ = guest.listen(&mut queues, &mut input, 1);
            rounds += 1;
            assert!(rounds < 400, "it never ends");
        }
        let heard = guest.heard();
        assert_eq!(belief(&heard), (held, place), "{seed}");
        // What it was told is complete, and no two ends follow each other.
        let ends = bytes(Kind::Keyboard, &[Event::Report]);
        assert!(heard.last().is_none_or(|last| *last == ends[0]));
        assert!(!heard.windows(2).any(|two| two == [ends[0], ends[0]]));
    }
}

#[test]
fn a_driver_that_starts_again_is_told_what_is_held() {
    let mut input = Input::<ROOM>::new(Kind::Keyboard);
    for event in [key(30, true), Event::Report, key(31, true), Event::Report] {
        input.hear(event);
    }
    let mut first = Guest::new();
    let _ = first.listen(&mut started(), &mut input, 8);
    input.hear(key(30, false));
    input.hear(Event::Report);
    input.restart();
    let mut second = Guest::new();
    let _ = second.listen(&mut started(), &mut input, 8);
    let told = bytes(Kind::Keyboard, &[key(31, true), Event::Report]);
    assert_eq!(second.heard(), told);
}

#[test]
fn a_buffer_with_no_room_for_an_event_breaks_the_driver() {
    let mut input = Input::<ROOM>::new(Kind::Keyboard);
    input.hear(key(30, true));
    let mut used = Vec::new();
    for (length, writable) in [(7, true), (8, false)] {
        let mut rings = Shared {
            given: 1,
            length,
            writable,
            before: 0,
            used: &mut used,
        };
        let mut pool = vec![0xee; 0x1000];
        let told = started().tell(&mut input, &map(), &mut rings, &mut Pool(&mut pool), 1);
        assert_eq!(told, Err(None));
        assert_eq!(pool, [0xee; 0x1000]);
        assert_eq!(rings.used, &[]);
    }
}

#[test]
fn lights_are_given_back_unread() {
    let mut used = Vec::new();
    let mut rings = Shared {
        given: 3,
        length: 8,
        writable: false,
        before: 0,
        used: &mut used,
    };
    let mut queues = started();
    let served = queues.ignore_lights(&map(), &mut rings, 2).unwrap();
    assert!(served.more);
    let served = queues.ignore_lights(&map(), &mut rings, 2).unwrap();
    assert!(!served.more);
    assert_eq!(used, [0, 1, 2]);
}
