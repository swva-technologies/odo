// SPDX-License-Identifier: MIT
//! A virtio disk's backend: it takes a guest's requests from the disk's one queue, does them
//! on a [`Store`] and gives them back.
//!
//! It decides nothing about what the guest chose.  The queue's core takes each chain of
//! buffers, all of which then lie in the memory that the disk can reach, and
//! `odo-core-virtio-device` says what a request asks for and refuses every sector that the
//! disk does not have.  What is left is to copy bytes between the two.
//!
//! **The memory is hostile.**  Each byte of a request is read once, and nothing that was read
//! is read again.  A guest that changes its data while the disk copies it gets either.
//!
//! A guest's disk is [`Part`] of a store that others have parts of too.  `odo-core-extent` finds
//! each sector of the guest's in the store, and gives none that is not the guest's, or that it only
//! reads and wants to write: such a write fails.  What it writes to a system that others start from
//! too goes to sectors of its own, and it finds the system as it was when it starts again.
//!
//! It allocates nothing, and one call does a limited number of requests, so a guest that asks
//! without end does not keep the disk from its other guests.

#![no_std]
#![forbid(unsafe_code)]

use odo_buffers::{Bytes, Memory, Served};
use odo_core_extent::{Changes, Extents};
use odo_core_memory_map::MemoryMap;
use odo_core_virtio_device::{block, Block, BLOCK_HEADER};
use odo_core_virtqueue::{Chain, Refusal, Rings, Virtqueue};
use odo_types::Untrusted;

/// The bytes in a sector.
pub const SECTOR: usize = 512;

/// The bytes in a disk's name.
pub const NAME: usize = 20;

/// The store could not do what it was asked to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed;

/// Where the disk's sectors are.  Every sector it is asked for is below its capacity.
pub trait Store {
    /// How many sectors there are.  It never changes.
    fn capacity(&self) -> u64;

    /// The disk's name, with zeros after it.
    fn name(&self) -> [u8; NAME];

    /// Reads a sector.
    ///
    /// # Errors
    ///
    /// If it cannot.
    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed>;

    /// Writes a sector.  It need not last until [`Self::flush`].
    ///
    /// # Errors
    ///
    /// If it cannot.
    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed>;

    /// Makes every write that was done last.
    ///
    /// # Errors
    ///
    /// If it cannot.
    fn flush(&mut self) -> Result<(), Failed>;
}

/// The part of a store that is one guest's, made of at most `N` extents.
///
/// It is a store itself, with the capacity of its extents, and has no sector outside them.
#[derive(Debug)]
pub struct Part<'a, S, const N: usize> {
    /// Where in the store it is.
    extents: &'a Extents<N>,
    /// Which of its sectors the guest changed since it started.
    changes: Changes<'a>,
    /// All of the store.
    store: &'a mut S,
}

impl<'a, S: Store, const N: usize> Part<'a, S, N> {
    /// These extents of this store, after these changes.  `None` if there is no room to say what
    /// more is changed.
    #[must_use]
    pub fn new(extents: &'a Extents<N>, changes: Changes<'a>, store: &'a mut S) -> Option<Self> {
        changes.suffice(extents).then_some(Self {
            extents,
            changes,
            store,
        })
    }
}

impl<S: Store, const N: usize> Store for Part<'_, S, N> {
    fn capacity(&self) -> u64 {
        self.extents.capacity()
    }

    fn name(&self) -> [u8; NAME] {
        self.store.name()
    }

    fn read(&mut self, sector: u64, into: &mut [u8; SECTOR]) -> Result<(), Failed> {
        let place = self.extents.locate(sector, &self.changes);
        self.store.read(place.ok_or(Failed)?, into)
    }

    fn write(&mut self, sector: u64, from: &[u8; SECTOR]) -> Result<(), Failed> {
        let place = self.extents.locate_to_write(sector);
        self.store.write(place.ok_or(Failed)?, from)?;
        self.changes.add(sector);
        Ok(())
    }

    fn flush(&mut self) -> Result<(), Failed> {
        self.store.flush()
    }
}

/// A disk whose queue has at most `N` entries, for which a walk needs `W` words.
#[derive(Debug)]
pub struct Disk<const N: usize, const W: usize> {
    queue: Virtqueue<N, W>,
    chain: Chain<N>,
}

impl<const N: usize, const W: usize> Disk<N, W> {
    /// A disk whose driver agreed to `features` and enabled a queue of `size` entries, or
    /// `None` if the queue is too long.
    #[must_use]
    pub fn start(size: u32, features: u64) -> Option<Self> {
        Some(Self {
            queue: Virtqueue::new(size, features)?,
            chain: Chain::new(),
        })
    }

    /// Does the requests that wait, up to `most` of them.
    ///
    /// # Errors
    ///
    /// Why a chain was refused, or `None` if a request had no room for a header or a status.
    /// The driver is broken, and the disk does nothing more until it is started again.
    pub fn serve<const R: usize>(
        &mut self,
        map: &MemoryMap<R>,
        rings: &mut impl Rings,
        memory: &mut impl Memory,
        store: &mut impl Store,
        most: usize,
    ) -> Result<Served, Option<Refusal>> {
        let mut more = true;
        for _ in 0..most {
            if self.queue.take(map, rings, &mut self.chain)? {
                let written = answer(&self.chain, memory, store).ok_or(None)?;
                self.queue.give(rings, &mut self.chain, written);
            } else {
                more = self.queue.listen(rings)?;
                if !more {
                    break;
                }
            }
        }
        Ok(Served {
            signal: self.queue.signal(rings),
            more,
        })
    }
}

/// Does one request, and gives how many bytes at the start of the buffers it writes were
/// written, or `None` if the driver is broken.
fn answer<const N: usize>(
    chain: &Chain<N>,
    memory: &mut impl Memory,
    store: &mut impl Store,
) -> Option<u32> {
    const DONE: u8 = 0;
    const FAILED: u8 = 1;
    const UNSUPPORTED: u8 = 2;
    let [readable, writable] = [false, true].map(|side| odo_buffers::length(chain, side));
    let mut from = Bytes::new(chain, false);
    let mut header = [0; 16];
    from.read(memory, &mut header);
    let (words, _) = header.as_chunks::<8>();
    let [kind, sector] = words else {
        return None;
    };
    let header = [kind, sector].map(|word| Untrusted::new(u64::from_le_bytes(*word)));

    let room = writable.checked_sub(1)?;
    let mut to = Bytes::new(chain, true);
    let mut data = [0; SECTOR];
    let sectors = |bytes: u64| 0..bytes / 512;
    let asked = block(store.capacity(), header, readable, writable);
    let done = match asked {
        Block::Refuse => return None,
        Block::Read(first) => sectors(room).try_for_each(|n| {
            store.read(first.saturating_add(n), &mut data)?;
            to.write(memory, &data);
            Ok(())
        }),
        Block::Write(first) => sectors(readable.saturating_sub(BLOCK_HEADER)).try_for_each(|n| {
            from.read(memory, &mut data);
            store.write(first.saturating_add(n), &data)
        }),
        Block::Flush => store.flush(),
        Block::Name => {
            to.write(memory, &store.name());
            Ok(())
        }
        Block::Failed | Block::Unsupported => Err(Failed),
    };
    let status = match done {
        Ok(()) => DONE,
        Err(Failed) if asked == Block::Unsupported => UNSUPPORTED,
        Err(Failed) => FAILED,
    };
    // The driver may trust only as many bytes as were written without a gap.
    let whole = to.passed() == room;
    to.skip(room.saturating_sub(to.passed()));
    to.write(memory, &[status]);
    Some(if whole {
        u32::try_from(writable).unwrap_or(u32::MAX)
    } else {
        0
    })
}
