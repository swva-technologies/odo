// SPDX-License-Identifier: MIT
//! Rust face of the proved core of what virtio devices tell a guest and take from it,
//! `Odo.Core.VirtioDevice`.
//!
//! [`Configuration`] is what a guest reads above a device's registers, and [`block`] says
//! what a disk does with a request.  `Odo.Refinement.VirtioDevice` proves that the core
//! answers both as `Odo.Spec.VirtioDevice` does.  It answers a read or a write only if every
//! sector it names is one the disk has (`action_in_capacity`).

#![no_std]

use odo_core_decode::Width;
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// A device's configuration space of `8 * N` bytes.
#[derive(Clone, Copy, Debug)]
pub struct Configuration<const N: usize> {
    /// Its bytes, the first the lowest of the first word
    /// (`Odo.Refinement.VirtioDevice.space`).
    words: [u64; N],
}

/// What a disk tells its driver.
#[derive(Clone, Copy, Debug)]
pub struct BlockLimits {
    /// Its size in 512-byte sectors.
    pub capacity: u64,
    /// The longest buffer in a request.
    pub buffer_limit: u32,
    /// The most buffers in a request.
    pub buffer_count: u32,
    /// The size of a block in bytes.
    pub block_size: u32,
}

impl Configuration<3> {
    /// A disk's configuration (`Odo.Refinement.VirtioDevice.space_blockWords`).
    #[must_use]
    pub fn block(limits: BlockLimits) -> Self {
        Self {
            words: [
                limits.capacity,
                u64::from(limits.buffer_limit) | u64::from(limits.buffer_count) << 32,
                u64::from(limits.block_size) << 32,
            ],
        }
    }

    /// The configuration of a guest's screen device: it has one screen, whose size does not
    /// change (`Odo.Refinement.VirtioDevice.space_screenWords`).
    #[must_use]
    pub const fn screen() -> Self {
        Self { words: [0, 1, 0] }
    }
}

impl<const N: usize> Configuration<N> {
    /// What a guest reads at an offset, which is a multiple of the width.  Past the end are
    /// zeros.
    #[must_use]
    pub fn read(&self, offset: u64, width: Width) -> u64 {
        let word = usize::try_from(offset / 8)
            .ok()
            .and_then(|place| self.words.get(place));
        field(offset, width, word.copied().unwrap_or(0))
    }
}

/// What a guest reads at an offset, which is a multiple of the width, of a configuration
/// space with this word there: the 8 bytes from the last multiple of 8 on.
#[must_use]
pub fn field(offset: u64, width: Width, word: u64) -> u64 {
    linked::odo_core_device_configuration(offset, width.bytes(), word)
}

/// What a disk does with a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Block {
    /// Nothing: the driver gave no room for a header or a status, so it is broken.
    Refuse,
    /// Fill the buffers it writes, but for their last byte, from this sector on.
    Read(u64),
    /// Put what follows the header at this sector and on.
    Write(u64),
    /// Make earlier writes durable.
    Flush,
    /// Give its name.
    Name,
    /// Say that the request failed.
    Failed,
    /// Say that there is no such request.
    Unsupported,
}

/// The bytes in the header of a disk's request.
pub const BLOCK_HEADER: u64 = 16;

/// What a disk of `capacity` sectors does with a request.  `header` is the device's one copy
/// of the header's two words, which mean nothing if fewer than [`BLOCK_HEADER`] bytes are
/// `readable`.
#[must_use]
pub fn block(capacity: u64, header: [Untrusted<u64>; 2], readable: u64, writable: u64) -> Block {
    let [kind, sector] = header.map(open);
    match linked::odo_core_device_block(capacity, kind, sector, readable, writable) {
        0 => Block::Refuse,
        1 => Block::Read(sector),
        2 => Block::Write(sector),
        3 => Block::Flush,
        4 => Block::Name,
        5 => Block::Failed,
        _ => Block::Unsupported,
    }
}
