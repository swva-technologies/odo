// SPDX-License-Identifier: MIT
//! Requests of every kind, from a driver that is honest and one that is not.

#![allow(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::unwrap_used
)]

use odo_buffers::{Memory, Served};
use odo_core_extent::{Changes, Extent, Extents};
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::{Refusal, Rings};
use odo_disk::{Disk, Failed, Part, Store, NAME, SECTOR};
use odo_types::{Ipa, Untrusted};

const POOL: u64 = 0x4000_0000;
const SIZE: usize = 0x1_2000;
const SECTORS: usize = 8;
const FEATURES: u64 = 1 << 29;

/// The memory that the guest shares with the disk.
struct Guest {
    pool: Vec<u8>,
}

impl Memory for Guest {
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]) {
        assert!(at + into.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        into.copy_from_slice(&self.pool[at..at + into.len()]);
    }
    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        assert!(at + from.len() as u64 <= buffer.length());
        let at = (buffer.offset() + at) as usize;
        self.pool[at..at + from.len()].copy_from_slice(from);
    }
}

/// The guest's queue.  Its rings are not in the pool.
#[derive(Default)]
struct Queue {
    descriptors: Vec<[u64; 2]>,
    heads: Vec<u16>,
    used: Vec<u64>,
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

struct Sectors {
    data: Vec<[u8; SECTOR]>,
    broken: Option<u64>,
    flushed: usize,
}

impl Sectors {
    fn at(&mut self, sector: u64) -> Result<&mut [u8; SECTOR], Failed> {
        if self.broken == Some(sector) {
            return Err(Failed);
        }
        Ok(&mut self.data[sector as usize])
    }
}

impl Store for Sectors {
    fn capacity(&self) -> u64 {
        self.data.len() as u64
    }
    fn name(&self) -> [u8; NAME] {
        *b"a disk\0\0\0\0\0\0\0\0\0\0\0\0\0\0"
    }
    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed> {
        *into = *self.at(sector)?;
        Ok(())
    }
    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed> {
        *self.at(sector)? = *from;
        Ok(())
    }
    fn flush(&mut self) -> Result<(), Failed> {
        self.flushed += 1;
        Ok(())
    }
}

/// A driver, and the disk it uses.
struct Bench {
    guest: Guest,
    queue: Queue,
    store: Sectors,
    /// The parts of the store that are the guest's, or all of it.
    parts: Option<Extents<2>>,
    /// Which sectors the guest changed.
    changes: [u64; 1],
}

impl Bench {
    fn new() -> Self {
        let guest = Guest {
            pool: vec![0xee; SIZE],
        };
        let store = Sectors {
            data: (0..SECTORS).map(|n| [n as u8 + 1; SECTOR]).collect(),
            broken: None,
            flushed: 0,
        };
        Self {
            guest,
            queue: Queue::default(),
            store,
            parts: None,
            changes: [0],
        }
    }

    /// Puts a request in the queue: its header at `0x100` of the pool, split in two, then
    /// buffers of these lengths from `0x1000` on, the first `readable` of them for the disk to
    /// read.
    fn ask(&mut self, kind: u32, sector: u64, lengths: &[u32], readable: usize) {
        let mut header = [0; 16];
        header[..4].copy_from_slice(&kind.to_le_bytes());
        header[8..].copy_from_slice(&sector.to_le_bytes());
        self.guest.pool[0x100..0x110].copy_from_slice(&header);
        let mut buffers = vec![(0x100, 5, false), (0x105, 11, false)];
        let mut at = 0x1000;
        for (n, length) in lengths.iter().enumerate() {
            buffers.push((at, *length, n >= readable));
            at += u64::from(*length);
        }
        self.chain(&buffers);
    }

    fn chain(&mut self, buffers: &[(u64, u32, bool)]) {
        let first = self.queue.descriptors.len();
        self.queue.heads.push(first as u16);
        for (n, (at, length, writable)) in buffers.iter().enumerate() {
            let more = n + 1 < buffers.len();
            let flags = u64::from(more) | u64::from(*writable) << 1;
            let next = (first + n + 1) as u64;
            let detail = u64::from(*length) | flags << 32 | next << 48;
            self.queue.descriptors.push([POOL + at, detail]);
        }
    }

    fn serve(&mut self, most: usize) -> Result<Served, Option<Refusal>> {
        let mut map = MemoryMap::<1>::new();
        map.add(Use::Ram, Ipa::new(POOL), SIZE as u64).unwrap();
        let mut disk = Disk::<64, 1>::start(64, FEATURES).unwrap();
        let (queue, guest, store) = (&mut self.queue, &mut self.guest, &mut self.store);
        match &self.parts {
            Some(parts) => {
                let changes = Changes::new(&mut self.changes);
                let mut part = Part::new(parts, changes, store).unwrap();
                disk.serve(&map, queue, guest, &mut part, most)
            }
            None => disk.serve(&map, queue, guest, store, most),
        }
    }

    /// Does the one request there is, and gives how many bytes the disk says it wrote.
    fn written(&mut self) -> u64 {
        let done = Served {
            signal: true,
            more: false,
        };
        assert_eq!(self.serve(4), Ok(done));
        assert_eq!(self.queue.used.len(), 1);
        self.queue.used[0] >> 32
    }
}

#[test]
fn a_read_fills_buffers_split_anywhere() {
    let mut bench = Bench::new();
    bench.ask(0, 3, &[1, 700, 0, 323, 1], 0);
    assert_eq!(bench.written(), 1025);
    let data = &bench.guest.pool[0x1000..0x1402];
    assert!(data[..512].iter().all(|byte| *byte == 4));
    assert!(data[512..1024].iter().all(|byte| *byte == 5));
    assert_eq!(data[1024..], [0, 0xee]);
}

#[test]
fn a_write_takes_what_follows_the_header() {
    let mut bench = Bench::new();
    bench.guest.pool[0x1000..0x1200].fill(7);
    bench.guest.pool[0x1200..0x1400].fill(9);
    bench.ask(1, 6, &[100, 924, 1], 2);
    assert_eq!((bench.written(), bench.guest.pool[0x1400]), (1, 0));
    assert_eq!(
        bench.store.data[5..],
        [[6; SECTOR], [7; SECTOR], [9; SECTOR]]
    );
}

#[test]
fn a_flush_and_a_name_are_answered() {
    let mut bench = Bench::new();
    bench.ask(4, 0, &[1], 0);
    assert_eq!((bench.written(), bench.store.flushed), (1, 1));
    let mut bench = Bench::new();
    bench.ask(8, 0, &[20, 1], 0);
    assert_eq!(bench.written(), 21);
    assert_eq!(bench.guest.pool[0x1000..0x1008], *b"a disk\0\0");
    assert_eq!(bench.guest.pool[0x1014], 0);
}

/// The status byte, and a promise of no more bytes than were written.
fn ends(bench: &mut Bench, status: u8, written: u64, at: usize) {
    assert_eq!((bench.written(), bench.guest.pool[at]), (written, status));
}

#[test]
fn a_sector_that_the_disk_does_not_have_fails_and_moves_nothing() {
    for (sector, kind, lengths, readable) in [
        (7, 0, [1024, 1], 0),
        (8, 0, [512, 1], 0),
        (u64::MAX, 0, [512, 1], 0),
        (0, 0, [511, 1], 0),
        (7, 1, [1024, 1], 1),
        (u64::MAX - 1, 1, [1024, 1], 1),
    ] {
        let mut bench = Bench::new();
        let before = bench.store.data.clone();
        bench.ask(kind, sector, &lengths, readable);
        let status = 0x1000 + lengths[0] as usize;
        let written = u64::from(kind == 1);
        ends(&mut bench, 1, written, status);
        assert!(bench.guest.pool[0x1000..status]
            .iter()
            .all(|byte| *byte == 0xee));
        assert_eq!(bench.store.data, before);
    }
}

/// A guest whose disk is sectors 5 and 6 of the store and then sector 1, to which it may do this.
fn sharer_of(access: u64, changes: u64) -> Bench {
    let mut parts = Extents::new();
    for (first, count, access, changes) in [(5, 2, 0, 0), (1, 1, access, changes)] {
        let extent = Extent {
            first,
            count,
            access,
            changes,
        };
        parts.add(extent).unwrap();
    }
    Bench {
        parts: Some(parts),
        ..Bench::new()
    }
}

fn sharer() -> Bench {
    sharer_of(0, 0)
}

#[test]
fn a_request_goes_on_from_one_part_to_the_next() {
    let mut bench = sharer();
    bench.ask(0, 1, &[1024, 1], 0);
    assert_eq!(bench.written(), 1025);
    let data = &bench.guest.pool[0x1000..0x1400];
    assert!(data[..512].iter().all(|byte| *byte == 7));
    assert!(data[512..].iter().all(|byte| *byte == 2));
}

#[test]
fn a_write_changes_only_the_guests_own_parts() {
    let mut bench = sharer();
    let mut after = bench.store.data.clone();
    bench.guest.pool[0x1000..0x1600].fill(0x77);
    bench.ask(1, 0, &[1536, 1], 1);
    ends(&mut bench, 0, 1, 0x1600);
    for own in [1, 5, 6] {
        after[own] = [0x77; SECTOR];
    }
    assert_eq!(bench.store.data, after);
    // The store has a sector 3, and the guest's disk ends before it.
    let mut bench = sharer();
    let before = bench.store.data.clone();
    bench.ask(1, 3, &[512, 1], 1);
    ends(&mut bench, 1, 1, 0x1200);
    assert_eq!(bench.store.data, before);
}

#[test]
fn a_write_to_what_is_only_read_fails_and_a_read_does_not() {
    let mut bench = sharer_of(1, 0);
    let mut after = bench.store.data.clone();
    bench.guest.pool[0x1000..0x1400].fill(0x77);
    bench.ask(1, 1, &[1024, 1], 1);
    ends(&mut bench, 1, 1, 0x1400);
    after[6] = [0x77; SECTOR];
    assert_eq!(bench.store.data, after);
    assert_eq!(reads(&mut sharer_of(1, 0), 2), 2);
}

/// Reads a sector whose bytes are all the same, and gives one of them.
fn reads(bench: &mut Bench, sector: u64) -> u8 {
    bench.queue = Queue::default();
    bench.ask(0, sector, &[512, 1], 0);
    ends(bench, 0, 513, 0x1200);
    let data = &bench.guest.pool[0x1000..0x1200];
    assert!(data.iter().all(|byte| *byte == data[0]));
    data[0]
}

#[test]
fn what_is_written_to_a_shared_system_goes_elsewhere_and_is_forgotten() {
    // Sector 1 is the system's, and 3 is where the guest's changes go.
    let mut bench = sharer_of(2, 3);
    let mut after = bench.store.data.clone();
    assert_eq!(reads(&mut bench, 2), 2);
    bench.guest.pool[0x1000..0x1200].fill(0x77);
    bench.queue = Queue::default();
    bench.ask(1, 2, &[512, 1], 1);
    ends(&mut bench, 0, 1, 0x1200);
    after[3] = [0x77; SECTOR];
    assert_eq!(bench.store.data, after);
    assert_eq!(reads(&mut bench, 2), 0x77);
    assert_eq!(reads(&mut bench, 1), 7);
    Changes::new(&mut bench.changes).forget();
    assert_eq!(reads(&mut bench, 2), 2);
}

#[test]
fn a_write_that_the_store_fails_is_no_change() {
    let mut bench = sharer_of(2, 3);
    bench.store.broken = Some(3);
    bench.ask(1, 2, &[512, 1], 1);
    ends(&mut bench, 1, 1, 0x1200);
    assert_eq!(reads(&mut bench, 2), 2);
}

#[test]
fn a_store_that_fails_midway_is_reported_and_nothing_is_promised() {
    let mut bench = Bench::new();
    bench.store.broken = Some(4);
    bench.ask(0, 3, &[1024, 1], 0);
    ends(&mut bench, 1, 0, 0x1400);
}

#[test]
fn an_unknown_request_is_not_supported() {
    let mut bench = Bench::new();
    bench.ask(13, 0, &[1], 0);
    ends(&mut bench, 2, 1, 0x1000);
}

#[test]
fn a_request_without_room_for_a_status_or_a_header_breaks_the_disk() {
    let mut bench = Bench::new();
    bench.ask(4, 0, &[], 0);
    assert_eq!(bench.serve(4), Err(None));
    let mut bench = Bench::new();
    bench.chain(&[(0x100, 15, false), (0x200, 1, true)]);
    assert_eq!(bench.serve(4), Err(None));
    assert!(bench.queue.used.is_empty());
}

#[test]
fn a_buffer_outside_the_pool_is_refused() {
    let mut bench = Bench::new();
    bench.chain(&[(0x100, 16, false), (SIZE as u64, 1, true)]);
    assert_eq!(bench.serve(4), Err(Some(Refusal::OutOfBounds)));
}

#[test]
fn one_call_does_no_more_than_it_was_told() {
    let mut bench = Bench::new();
    for _ in 0..3 {
        bench.ask(4, 0, &[1], 0);
    }
    let served = bench.serve(2).unwrap();
    assert!(served.more);
    assert_eq!((bench.queue.used.len(), bench.store.flushed), (2, 2));
}

/// A disk that is large enough for the longest request, and that request, which names the same 64 KiB
/// for each of its buffers, with so many sectors more.
fn longest(kind: u32, more: u32) -> Bench {
    let mut bench = Bench::new();
    bench.store.data = vec![[5; SECTOR]; 0x2000];
    let mut header = [0; 16];
    header[..4].copy_from_slice(&kind.to_le_bytes());
    bench.guest.pool[0x100..0x110].copy_from_slice(&header);
    let mut buffers = vec![(0x100, 16, false)];
    buffers.extend([(0x1000, 0x1_0000 + more * 256, kind == 0); 2]);
    buffers.extend([(0x1000, 0x1_0000, kind == 0); 60]);
    buffers.push((0x200, 1, true));
    bench.chain(&buffers);
    bench
}

#[test]
fn the_longest_request_is_done() {
    let mut bench = longest(0, 0);
    assert!(bench.serve(4).unwrap().more);
    assert_eq!(bench.queue.used[0] >> 32, 62 * 0x1_0000 + 1);
    assert_eq!(bench.guest.pool[0x200], 0);
    assert!(bench.guest.pool[0x1000..0x1_1000]
        .iter()
        .all(|byte| *byte == 5));
    let mut bench = longest(1, 0);
    assert!(bench.serve(4).unwrap().more);
    assert_eq!(bench.guest.pool[0x200], 0);
    let changed = |bench: &Bench| bench.store.data.iter().filter(|s| s[0] == 0xee).count();
    assert_eq!(changed(&bench), 62 * 128);
}

#[test]
fn a_request_for_more_than_the_disk_told_fails_and_moves_nothing() {
    for kind in [0, 1] {
        let mut bench = longest(kind, 2);
        assert!(!bench.serve(4).unwrap().more);
        assert_eq!(bench.guest.pool[0x200], 1);
        assert!(bench.guest.pool[0x1000..].iter().all(|byte| *byte == 0xee));
        assert!(bench.store.data.iter().all(|sector| *sector == [5; SECTOR]));
    }
}

#[test]
fn a_call_ends_once_it_moved_as_much_as_the_longest_request() {
    for (kind, done) in [(0, 1), (1, 1), (8, 3)] {
        let mut bench = longest(kind, 0);
        // The same one twice more.
        bench.queue.heads.extend([0, 0]);
        let served = bench.serve(4).unwrap();
        assert_eq!((bench.queue.used.len(), served.more), (done, done == 1));
    }
}
