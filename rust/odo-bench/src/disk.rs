// SPDX-License-Identifier: MIT
//! The disk of the bench, of which each guest has parts, for itself and for its firmware's variables:
//! `odo-disk` over some of the bench's own RAM, or over a file on the host.
//!
//! On Odo a component of its own serves a disk, and the kernel maps it the disk's pool and
//! nothing else of the guest.  Here the bench does, on whichever processor asked for it,
//! while the guest's others may run.  Guests that run side by side take turns at the [`STORE`].

use core::ffi::CStr;

use odo_core_extent::{Changes, Extents};
use odo_core_memory_map::{MemoryMap, Use};
use odo_disk::{Failed, Part, Store, NAME, SECTOR};
use odo_monitor::{Machine, Queue, Virtio, QUEUE};
use odo_types::Ipa;

use crate::described::PARTS;
use crate::hardware::{number, stop, File, Lock, Window, MOST_GUESTS};
use crate::queue::{Areas, Pool, SharedRings};
use crate::trace::{Kind, Of};

/// The most requests done at once.
const AT_ONCE: usize = 8;

/// All of the one real disk.
pub(crate) static STORE: Lock<Option<Sectors>> = Lock::new(None);

/// Which sectors of each of its disks each guest changed since it started, of at most 4 GiB of a
/// system that is not its own alone.
static CHANGES: [[Lock<[u64; 1 << 17]>; 2]; MOST_GUESTS] =
    [const { [const { Lock::new([0; 1 << 17]) }; 2] }; MOST_GUESTS];

/// One of a guest's disks and its driver's queue.
pub(crate) struct Disk {
    /// Which.
    device: Virtio,
    of: Of,
    /// Which sectors the guest changed since it started.
    changes: &'static Lock<[u64; 1 << 17]>,
    /// Where its sectors are in the [`STORE`].
    parts: Extents<PARTS>,
    pool: Window,
    /// Where the guest has it.
    base: Ipa,
    map: MemoryMap<1>,
    serving: Option<(odo_disk::Disk<QUEUE, { QUEUE.div_ceil(64) }>, Areas)>,
    /// Whether there may be requests.
    waiting: bool,
}

impl Disk {
    /// A disk of these parts of the [`STORE`], for the guest that has this pool at `base`.
    pub(crate) fn new(
        guest: usize,
        device: Virtio,
        parts: &Extents<PARTS>,
        base: Ipa,
        pool: Window,
    ) -> Self {
        let mut map = MemoryMap::new();
        if map.add(Use::Ram, base, pool.size()).is_err() {
            stop(format_args!("bench: no pool"));
        }
        let Some([own, variables]) = CHANGES.get(guest) else {
            stop(format_args!("bench: no guest {guest}"));
        };
        let changes = if device == Virtio::Variables {
            variables
        } else {
            own
        };
        Self {
            device,
            of: Of::device(guest, device),
            changes,
            parts: *parts,
            pool,
            base,
            map,
            serving: None,
            waiting: false,
        }
    }

    /// How many sectors it has.
    pub(crate) fn capacity(&self) -> u64 {
        self.parts.capacity()
    }

    /// The guest starts, and finds a system that is not its own alone as it was at first.
    pub(crate) fn start_fresh(&self) {
        Changes::new(&mut *self.changes.take()).forget();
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
            of: self.of,
        };
        let mut store = STORE.take();
        let Some(store) = store.as_mut() else {
            stop(format_args!("bench: no disk"));
        };
        let store = &mut Noted(store, self.of);
        let mut changes = self.changes.take();
        let changes = Changes::new(&mut *changes);
        let Some(mut part) = Part::new(&self.parts, changes, store) else {
            stop(format_args!("bench: too large a system"));
        };
        let mut pool = Pool(self.pool, self.of);
        let Ok(served) = disk.serve(&self.map, &mut rings, &mut pool, &mut part, AT_ONCE) else {
            self.serving = None;
            self.of.broken(machine, self.device);
            return false;
        };
        if served.signal {
            self.of.answered(machine, self.device);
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

/// The [`STORE`], and who uses it now.
struct Noted<'a>(&'a mut Sectors, Of);

impl Store for Noted<'_> {
    fn capacity(&self) -> u64 {
        self.0.capacity()
    }

    fn name(&self) -> [u8; NAME] {
        self.0.name()
    }

    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed> {
        self.0.read(sector, into)?;
        self.1.bytes(Kind::SECTOR_READ, &[sector], into);
        Ok(())
    }

    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed> {
        self.1.bytes(Kind::SECTOR_WRITE, &[sector], from);
        self.0.write(sector, from)
    }

    fn flush(&mut self) -> Result<(), Failed> {
        self.0.flush()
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
    /// Makes those in memory what they were before they were ever used.  A file is the host's to
    /// renew.
    pub(crate) fn renew(&mut self) {
        if let Self::Memory(content) = self {
            for (n, word) in (0..).zip(content.as_chunks_mut().0) {
                *word = first_word(n).to_le_bytes();
            }
        }
    }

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

    /// There is nothing to do.  The host has a write by the time that it is done, and keeps it when
    /// QEMU ends.  What a failure of the host's own power does is not the bench's to show.
    fn flush(&mut self) -> Result<(), Failed> {
        Ok(())
    }
}

/// Word `n` of a new disk.  `odo-bench-init` expects it.
const fn first_word(n: u64) -> u64 {
    n.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}
