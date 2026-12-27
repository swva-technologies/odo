// SPDX-License-Identifier: MIT
//! The disk of a guest on the bench: `odo-disk` over a part of the bench's own RAM.
//!
//! On Odo a component of its own serves a disk, and the kernel maps it the disk's pool and
//! nothing else of the guest.  Here the bench does, on whichever processor asked for it,
//! while the guest's others may run.

use odo_core_device_tree::{POOL_SIZE, RAM_BASE};
use odo_core_memory_map::{Buffer, MemoryMap, Use};
use odo_core_virtqueue::Rings;
use odo_disk::{Failed, Memory, Store, NAME, SECTOR};
use odo_monitor::{Machine, Queue, DISK_QUEUE};
use odo_types::{Ipa, Untrusted};

use crate::hardware::{barrier, number, stop, Window};

/// The most requests done at once.
const AT_ONCE: usize = 8;

/// The disk and its driver's queue.
pub(crate) struct Disk {
    sectors: Sectors,
    pool: Window,
    map: MemoryMap<1>,
    serving: Option<(
        odo_disk::Disk<DISK_QUEUE, { DISK_QUEUE.div_ceil(64) }>,
        Areas,
    )>,
    /// Whether there may be requests.
    waiting: bool,
}

impl Disk {
    /// A disk whose sectors are `content`, for the guest that has this pool.
    pub(crate) fn new(content: &'static mut [u8], pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, RAM_BASE, POOL_SIZE).is_err() {
            stop(format_args!("bench: no pool"));
        }
        Self {
            sectors: Sectors(content),
            pool,
            map,
            serving: None,
            waiting: false,
        }
    }

    /// How many sectors it has.
    pub(crate) fn capacity(&self) -> u64 {
        self.sectors.capacity()
    }

    /// Does some of the requests that wait, and tells the machine what came of them.  Whether
    /// more may wait: the guest can make them for as long as this goes on.
    pub(crate) fn serve(&mut self, machine: &mut Machine) -> bool {
        self.waiting = self.waiting && self.serve_some(machine);
        self.waiting
    }

    /// Does some of the requests.  Whether more may wait.
    fn serve_some(&mut self, machine: &mut Machine) -> bool {
        let Some((disk, areas)) = &mut self.serving else {
            return false;
        };
        let mut rings = SharedRings {
            pool: self.pool,
            areas: *areas,
        };
        let (map, store) = (&self.map, &mut self.sectors);
        let Ok(served) = disk.serve(map, &mut rings, &mut Pool(self.pool), store, AT_ONCE) else {
            self.serving = None;
            machine.disk_broken();
            return false;
        };
        if served.signal {
            machine.disk_answered();
        }
        served.more
    }
}

impl odo_monitor::Disk for Disk {
    fn start(&mut self, features: u64, queue: &Queue) {
        let in_pool = |address: Ipa| address.raw().wrapping_sub(RAM_BASE.raw());
        let areas = Areas {
            size: queue.size.into(),
            descriptors: in_pool(queue.descriptors),
            available: in_pool(queue.available),
            used: in_pool(queue.used),
        };
        let disk = odo_disk::Disk::start(queue.size, features);
        self.serving = disk.map(|disk| (disk, areas));
        self.waiting = true;
    }

    fn notify(&mut self) {
        self.waiting = true;
    }

    fn release(&mut self) {
        self.serving = None;
        self.waiting = false;
    }
}

/// The disk's content.
struct Sectors(&'static mut [u8]);

impl Sectors {
    fn sector(&mut self, sector: u64) -> Result<&mut [u8; SECTOR], Failed> {
        let (sectors, _) = self.0.as_chunks_mut();
        usize::try_from(sector)
            .ok()
            .and_then(|sector| sectors.get_mut(sector))
            .ok_or(Failed)
    }
}

impl Store for Sectors {
    fn capacity(&self) -> u64 {
        number(self.0.len() / SECTOR)
    }

    fn name(&self) -> [u8; NAME] {
        *b"odo-bench-disk\0\0\0\0\0\0"
    }

    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed> {
        *into = *self.sector(sector)?;
        Ok(())
    }

    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed> {
        *self.sector(sector)? = *from;
        Ok(())
    }

    fn flush(&mut self) -> Result<(), Failed> {
        Ok(())
    }
}

/// The disk's pool.
struct Pool(Window);

impl Memory for Pool {
    fn read(&mut self, buffer: &Buffer, at: u64, into: &mut [u8]) {
        self.0.read(buffer.offset() + at, into);
    }

    fn write(&mut self, buffer: &Buffer, at: u64, from: &[u8]) {
        self.0.write(buffer.offset() + at, from);
    }
}

/// Where in the pool the areas of the queue are, and how many entries it has.
#[derive(Clone, Copy)]
struct Areas {
    size: u64,
    descriptors: u64,
    available: u64,
    used: u64,
}

/// The queue in the pool.
struct SharedRings {
    pool: Window,
    areas: Areas,
}

impl SharedRings {
    fn half(&self, offset: u64) -> Untrusted<u16> {
        let mut half = [0; 2];
        self.pool.read(offset, &mut half);
        Untrusted::new(u16::from_le_bytes(half))
    }
}

impl Rings for SharedRings {
    fn published(&mut self) -> Untrusted<u16> {
        let index = self.half(self.areas.available + 2);
        barrier();
        index
    }

    fn head(&mut self, place: usize) -> Untrusted<u16> {
        self.half(self.areas.available + 4 + 2 * number(place))
    }

    fn descriptor(&mut self, entry: usize) -> [Untrusted<u64>; 2] {
        let entry = self.areas.descriptors + 16 * number(entry);
        [0, 8].map(|word| {
            let mut bytes = [0; 8];
            self.pool.read(entry + word, &mut bytes);
            Untrusted::new(u64::from_le_bytes(bytes))
        })
    }

    fn put(&mut self, place: usize, element: u64) {
        let place = self.areas.used + 4 + 8 * number(place);
        self.pool.write(place, &element.to_le_bytes());
    }

    fn publish(&mut self, index: u16) {
        barrier();
        self.pool.write(self.areas.used + 2, &index.to_le_bytes());
    }

    fn wish(&mut self, named: bool) -> Untrusted<u16> {
        let place = if named { 4 + 2 * self.areas.size } else { 0 };
        barrier();
        self.half(self.areas.available + place)
    }

    fn listen(&mut self, index: u16) {
        let place = self.areas.used + 4 + 8 * self.areas.size;
        self.pool.write(place, &index.to_le_bytes());
        barrier();
    }
}

/// Word `n` of the disk before the first run.  `odo-bench-init` expects it.
pub(crate) const fn first_word(n: u64) -> u64 {
    n.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}
