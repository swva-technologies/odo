// SPDX-License-Identifier: MIT
//! The disk of a guest on the bench: `odo-disk` over a part of the bench's own RAM, or over a file
//! on the host.
//!
//! On Odo a component of its own serves a disk, and the kernel maps it the disk's pool and
//! nothing else of the guest.  Here the bench does, on whichever processor asked for it,
//! while the guest's others may run.

use core::ffi::CStr;

use odo_core_memory_map::{MemoryMap, Use};
use odo_disk::{Failed, Store, NAME, SECTOR};
use odo_monitor::{Machine, Queue, Virtio, QUEUE};
use odo_types::Ipa;

use crate::hardware::{number, stop, File, Window};
use crate::queue::{Areas, Pool, SharedRings};

/// The most requests done at once.
const AT_ONCE: usize = 8;

/// The disk and its driver's queue.
pub(crate) struct Disk {
    sectors: Sectors,
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
    map: MemoryMap<1>,
    serving: Option<(odo_disk::Disk<QUEUE, { QUEUE.div_ceil(64) }>, Areas)>,
    /// Whether there may be requests.
    waiting: bool,
}

impl Disk {
    /// A disk with these sectors, for the guest that has this pool at `base`.
    pub(crate) fn new(sectors: Sectors, base: Ipa, pool: Window) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, base, pool.size()).is_err() {
            stop(format_args!("bench: no pool"));
        }
        Self {
            sectors,
            pool,
            base,
            map,
            serving: None,
            waiting: false,
        }
    }

    /// Makes one in memory what it was before it was ever used.  A file is the host's to renew.
    pub(crate) fn renew(&mut self) {
        if let Sectors::Memory(content) = &mut self.sectors {
            for (n, word) in (0..).zip(content.as_chunks_mut().0) {
                *word = first_word(n).to_le_bytes();
            }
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
            machine.broken(Virtio::Disk);
            return false;
        };
        if served.signal {
            machine.answered(Virtio::Disk);
        }
        served.more
    }

    /// The guest's driver starts it.
    pub(crate) fn start(&mut self, features: u64, queue: &Queue) {
        let disk = odo_disk::Disk::start(queue.size, features);
        self.serving = disk.map(|disk| (disk, Areas::new(queue, self.base)));
        self.waiting = true;
    }

    /// There may be requests.
    pub(crate) fn notify(&mut self) {
        self.waiting = true;
    }

    /// Lets go of the queue.
    pub(crate) fn release(&mut self) {
        self.serving = None;
        self.waiting = false;
    }
}

/// The disk's content.
pub(crate) enum Sectors {
    Memory(&'static mut [u8]),
    File {
        file: File,
        /// How many of them there are.
        count: u64,
    },
}

impl Sectors {
    /// Those of a file on the host.
    pub(crate) fn of_file(name: &CStr) -> Self {
        let file = File::open(name);
        let Some((length, file)) = file.and_then(|file| Some((file.length()?, file))) else {
            stop(format_args!("bench: no file {name:?}"));
        };
        Self::File {
            file,
            count: length / number(SECTOR),
        }
    }
}

/// The sector of a disk in memory.
fn sector(content: &mut [u8], sector: u64) -> Result<&mut [u8; SECTOR], Failed> {
    let (sectors, _) = content.as_chunks_mut();
    usize::try_from(sector)
        .ok()
        .and_then(|sector| sectors.get_mut(sector))
        .ok_or(Failed)
}

impl Store for Sectors {
    fn capacity(&self) -> u64 {
        match self {
            Self::Memory(content) => number(content.len() / SECTOR),
            Self::File { count, .. } => *count,
        }
    }

    fn name(&self) -> [u8; NAME] {
        *b"odo-bench-disk\0\0\0\0\0\0"
    }

    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed> {
        let done = match self {
            Self::Memory(content) => {
                *into = *self::sector(content, sector)?;
                true
            }
            Self::File { file, .. } => file.read(sector * number(SECTOR), into),
        };
        done.then_some(()).ok_or(Failed)
    }

    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed> {
        let done = match self {
            Self::Memory(content) => {
                *self::sector(content, sector)? = *from;
                true
            }
            Self::File { file, .. } => file.write(sector * number(SECTOR), from),
        };
        done.then_some(()).ok_or(Failed)
    }

    fn flush(&mut self) -> Result<(), Failed> {
        Ok(())
    }
}

/// Word `n` of a new disk.  `odo-bench-init` expects it.
const fn first_word(n: u64) -> u64 {
    n.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}
