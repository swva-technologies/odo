// SPDX-License-Identifier: MIT
//! Rust face of the proved core that says where a packet between two machines' sockets goes,
//! `Odo.Core.Socket`.
//!
//! A [`Header`] is the relay's one copy of the header that a machine sent.  `Odo.Refinement.Socket`
//! proves that the core answers for it as `Odo.Spec.Socket` does.  Then
//! `delivered_respects_reach` says that a packet goes only to a machine that its sender reaches,
//! `source_is_the_senders` that it says who sent it, and `refused_at_once` that a connection to any
//! other machine is refused.

#![no_std]

use odo_types::Untrusted;
use odo_untrusted::open;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The bytes in a packet's header.
pub const HEADER: usize = 44;

/// The most machines that a relay is between.
pub const MOST_MACHINES: usize = 64;

/// The number by which others name the machine at this place in the manifest
/// (`Odo.Spec.Socket.address`).
#[must_use]
pub fn address(machine: u32) -> u64 {
    u64::from(machine) + 3
}

/// What the relay does with a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Nothing: the driver is broken.
    Refuse,
    /// Forget it.
    Drop,
    /// Give its sender the [`Header::reset`].
    Reset,
    /// Pass it on to the machine at this place.
    Pass(usize),
}

/// The header of a packet.
#[derive(Clone, Copy, Debug)]
pub struct Header {
    /// The place of the machine that sent it.
    own: u32,
    /// Its bytes, the first the lowest of the first word.  The last word has 4.
    words: [u64; 6],
}

impl Header {
    /// The header that the machine at place `own` sent.  Its bytes are the relay's own copy.
    #[must_use]
    pub fn new(own: u32, bytes: Untrusted<[u8; HEADER]>) -> Self {
        let bytes = open(bytes);
        let mut words = [0; 6];
        for (word, part) in words.iter_mut().zip(bytes.chunks(8)) {
            let whole = part.iter().rev();
            *word = whole.fold(0, |word, byte| word << 8 | u64::from(*byte));
        }
        Self { own, words }
    }

    /// What to do with the packet, if bit `j` of `reach` says that its sender reaches machine `j`, and
    /// so many bytes of it are there to read and to write.  The header means nothing if
    /// fewer than [`HEADER`] are there to read.
    #[must_use]
    pub fn judge(&self, reach: u64, readable: u64, writable: u64) -> Verdict {
        let [source, destination, _, kind, ..] = self.words;
        let own = self.own.into();
        let word = linked::odo_core_socket_judge(
            own,
            reach,
            source,
            destination,
            kind,
            readable,
            writable,
        );
        match word {
            0 => Verdict::Refuse,
            1 => Verdict::Drop,
            2 => Verdict::Reset,
            receiver => usize::try_from(receiver)
                .ok()
                .and_then(|receiver| receiver.checked_sub(3))
                .map_or(Verdict::Drop, Verdict::Pass),
        }
    }

    /// How many bytes of data the packet has.
    #[must_use]
    pub const fn length(&self) -> u64 {
        let [_, _, _, kind, ..] = self.words;
        kind & 0xffff_ffff
    }

    /// The header that its receiver gets, with this much of the data.
    #[must_use]
    pub fn passed(&self, piece: u32) -> [u8; HEADER] {
        self.given(0, piece)
    }

    /// The header of the reset that its sender gets.
    #[must_use]
    pub fn reset(&self) -> [u8; HEADER] {
        self.given(1, 0)
    }

    fn given(&self, reset: u64, piece: u32) -> [u8; HEADER] {
        let [source, destination, ports, kind, flags, taken] = self.words;
        let mut bytes = [0; HEADER];
        for (k, part) in (0..).zip(bytes.chunks_mut(8)) {
            let word = linked::odo_core_socket_word(
                k,
                self.own.into(),
                reset,
                piece.into(),
                source,
                destination,
                ports,
                kind,
                flags,
                taken,
            );
            for (to, from) in part.iter_mut().zip(word.to_le_bytes()) {
                *to = from;
            }
        }
        bytes
    }
}

/// How many of the `left` bytes of data go after the header in a chain with this much room, or `None`
/// if the receiver's driver is broken: it gave no room for a header, or for any data.
#[must_use]
pub fn piece(left: u32, writable: u64) -> Option<u32> {
    let more = linked::odo_core_socket_piece(left.into(), writable).checked_sub(1)?;
    u32::try_from(more).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A request from the second machine to the first.
    fn request() -> Header {
        let mut bytes = [0; HEADER];
        for (at, value) in [(0, 4), (8, 3), (16, 9), (20, 80), (28, 1), (30, 1), (36, 7)] {
            bytes[at] = value;
        }
        Header::new(1, Untrusted::new(bytes))
    }

    #[test]
    fn a_packet_goes_where_its_sender_reaches() {
        assert_eq!(request().judge(1, 44, 0), Verdict::Pass(0));
        assert_eq!(request().judge(2, 44, 0), Verdict::Reset);
        assert_eq!(request().judge(1, 43, 0), Verdict::Refuse);
        assert_eq!(request().judge(1, 44, 1), Verdict::Refuse);
    }

    #[test]
    fn a_reset_goes_the_other_way() {
        let reset = request().reset();
        assert_eq!([reset[0], reset[8], reset[16], reset[20]], [3, 4, 80, 9]);
        assert_eq!([reset[28], reset[30], reset[36]], [1, 3, 0]);
        let passed = request().passed(0);
        assert_eq!([passed[0], passed[30], passed[36]], [4, 1, 7]);
    }

    #[test]
    fn data_goes_as_far_as_there_is_room() {
        assert_eq!(piece(100, 144), Some(100));
        assert_eq!(piece(100, 143), Some(99));
        assert_eq!(piece(0, 44), Some(0));
        assert_eq!(piece(1, 44), None);
        assert_eq!(piece(0, 43), None);
    }
}
