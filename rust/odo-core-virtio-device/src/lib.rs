// SPDX-License-Identifier: MIT
//! Rust face of the proved core of what virtio devices tell a guest and take from it,
//! `Odo.Core.VirtioDevice`.
//!
//! [`Configuration`] is what a guest reads above a device's registers, and [`block`] says
//! what a disk does with a request.  `Odo.Refinement.VirtioDevice` proves that the core
//! answers both as `Odo.Spec.VirtioDevice` does.  It answers a read or a write only if every
//! sector it names is one the disk has (`action_in_capacity`) and it asks for no more than the disk told its
//! driver (`action_limited`).  [`sent`] and [`frame_fits`] are
//! the same for a network device's two queues.

#![no_std]

use odo_core_decode::Width;
use odo_types::LinkAddress;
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

impl Configuration<2> {
    /// The configuration of a network device with this address, whose link is up and whose
    /// packets have at most so many bytes (`Odo.Refinement.VirtioDevice.space_networkWords`).
    #[must_use]
    pub fn network(address: LinkAddress, longest_packet: u16) -> Self {
        Self {
            words: [address.raw() | 1 << 48, 1 | u64::from(longest_packet) << 16],
        }
    }

    /// The configuration of a console of this size with one port
    /// (`Odo.Refinement.VirtioDevice.space_consoleWords`).
    #[must_use]
    pub fn console(columns: u16, rows: u16) -> Self {
        Self {
            words: [u64::from(columns) | u64::from(rows) << 16 | 1 << 32, 0],
        }
    }

    /// The configuration of a socket device of the guest with this number
    /// (`Odo.Refinement.VirtioDevice.space_socketWords`).
    #[must_use]
    pub const fn socket(guest: u64) -> Self {
        Self { words: [guest, 0] }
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

/// The longest buffer that a disk tells its driver to put in a request.
pub const LONGEST_BUFFER: u32 = 65536;

/// The most buffers of data that it tells it to put in one.
pub const MOST_BUFFERS: u32 = 62;

/// The most bytes that one request moves (`action_limited`).
pub const LONGEST_TRANSFER: u64 = 62 * 65536;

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

/// The bytes in the header of a packet.
pub const NETWORK_HEADER: u64 = 12;

/// The header of a packet that a guest receives: nothing is left for it to do, and the packet
/// is in one chain (`Odo.Spec.VirtioDevice.networkReceived`).
pub const RECEIVED: [u8; 12] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0];

/// The bytes in the longest frame, with the mark of a virtual network.
pub const LONGEST_FRAME: usize = 1518;

/// What a network device does with a chain that its driver sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sent {
    /// Nothing: the driver is broken.
    Refuse,
    /// Give the chain back and forget what is in it: no frame has that length.
    Drop,
    /// Take the frame of so many bytes after the header, at most [`LONGEST_FRAME`]
    /// (`sent_in_buffers`).
    Frame(u64),
}

/// What a network device does with a chain that its driver sends.  `header` is the device's one
/// copy of the header's first 8 bytes, which mean nothing if fewer than [`NETWORK_HEADER`] are
/// `readable`.
#[must_use]
pub fn sent(header: Untrusted<u64>, readable: u64, writable: u64) -> Sent {
    match linked::odo_core_device_network_send(open(header), readable, writable) {
        0 => Sent::Refuse,
        1 => Sent::Drop,
        length => Sent::Frame(length),
    }
}

/// Whether a frame and its header fit in a chain that the driver gave to receive one.
#[must_use]
pub fn frame_fits(writable: u64, length: u64) -> bool {
    linked::odo_core_device_network_fits(writable, length) == 1
}
