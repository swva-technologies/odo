// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that accepts messages between Odo's programs,
//! `Odo.Core.Message`.
//!
//! `Odo.Spec.Message` states the messages and how each is laid out.  The core
//! decides which message a [`Frame`] carries, if any; this crate puts fields
//! in the words the specification gives them and reads them back.  By
//! `Odo.Spec.Message.message_roundTrip` a receiver gets what was sent.
//!
//! A field the core has checked is an ordinary value.  One it has not, such as
//! an address, stays [`Untrusted`], because the sender may be another domain.

#![no_std]

use odo_core_decode::Width;
use odo_types::OdoError;
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's two functions on plain words, for the replay of the
/// specification's vectors.
pub mod words {
    pub use super::linked::{odo_core_message_info as info, odo_core_message_kind as kind};
}

/// A message as the kernel carries it: the message-info word and the four
/// message registers.  The registers past the length mean nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The message-info word.
    pub info: u64,
    /// The message registers.
    pub words: [u64; 4],
}

/// What a guest's access to a device register does.
#[must_use]
pub enum Operation {
    /// Reads the register.
    Read,
    /// Writes this value, which fits the access.
    Write(Untrusted<u64>),
}

/// A message.
#[must_use]
pub enum Message {
    /// Carry out a guest's access to a device register.
    Access {
        /// The register's guest-physical address.
        address: Untrusted<u64>,
        /// How many bytes it moves.
        width: Width,
        /// What it does.
        operation: Operation,
    },
    /// Carry out a guest's power call, given by its first four registers.
    Power([Untrusted<u64>; 4]),
    /// It was done, with this result.
    Done(Untrusted<u64>),
    /// It was refused.
    Refused(OdoError),
    /// Something happened: a number for what, and three words about it.
    Trace([Untrusted<u64>; 4]),
}

impl Message {
    /// The frame that carries the message.
    ///
    /// The receiver refuses an access that writes a value too large for its
    /// width; every other message is accepted.
    pub fn encode(self) -> Frame {
        let (kind, words) = match self {
            Self::Access {
                address,
                width,
                operation,
            } => {
                let bytes = match width {
                    Width::Byte => 1,
                    Width::Half => 2,
                    Width::Word => 4,
                    Width::Double => 8,
                };
                let (write, value) = match operation {
                    Operation::Read => (0, 0),
                    Operation::Write(value) => (1, open(value)),
                };
                (1, [open(address), bytes, write, value])
            }
            Self::Power(registers) => (2, registers.map(open)),
            Self::Done(value) => (3, [open(value), 0, 0, 0]),
            Self::Refused(error) => (4, [error.code().into(), 0, 0, 0]),
            Self::Trace(record) => (5, record.map(open)),
        };
        Frame {
            info: words::info(kind),
            words,
        }
    }

    /// The message a frame carries, or `None` if it carries none.
    pub fn decode(frame: Untrusted<Frame>) -> Option<Self> {
        let Frame { info, words } = open(frame);
        let [first, second, third, fourth] = words;
        // The core accepts only the values each match below names, so its last
        // arm stands for the one value left.
        match words::kind(info, first, second, third, fourth) {
            1 => Some(Self::Access {
                address: Untrusted::new(first),
                width: match second {
                    1 => Width::Byte,
                    2 => Width::Half,
                    4 => Width::Word,
                    _ => Width::Double,
                },
                operation: match third {
                    0 => Operation::Read,
                    _ => Operation::Write(Untrusted::new(fourth)),
                },
            }),
            2 => Some(Self::Power(words.map(Untrusted::new))),
            3 => Some(Self::Done(Untrusted::new(first))),
            4 => Some(Self::Refused(match first {
                1 => OdoError::Misaligned,
                2 => OdoError::InvalidRange,
                3 => OdoError::Overlap,
                4 => OdoError::CapacityExhausted,
                _ => OdoError::NotFound,
            })),
            5 => Some(Self::Trace(words.map(Untrusted::new))),
            _ => None,
        }
    }
}

/// The length of a [`trace_line`].
pub const TRACE_LINE: usize = 5 * 17 + 1;

/// A trace record as a line of text: the number of the program that sent it
/// and the record's four words, in hexadecimal.
///
/// Every line has the same length and holds only digits, spaces and its own
/// end, so no sender can write a control sequence or a second line.
#[must_use]
pub fn trace_line(sender: u64, record: [Untrusted<u64>; 4]) -> [u8; TRACE_LINE] {
    let [event, a, b, c] = record.map(open);
    let mut line = [b' '; TRACE_LINE];
    for (field, word) in line.chunks_exact_mut(17).zip([sender, event, a, b, c]) {
        for (place, digit) in field.iter_mut().take(16).enumerate() {
            let value = (word << (4 * place)).to_be_bytes()[0] >> 4;
            *digit = if value < 10 {
                b'0' + value
            } else {
                b'a' + (value - 10)
            };
        }
    }
    let [.., before_last, last] = &mut line;
    (*before_last, *last) = (b'\r', b'\n');
    line
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Decodes the frame and encodes what it carried.
    fn again(frame: Frame) -> Option<Frame> {
        Message::decode(Untrusted::new(frame)).map(Message::encode)
    }

    #[test]
    fn every_message_comes_back_as_it_was_sent() {
        let mut frames = 0;
        let mut check = |message: Message| {
            let frame = message.encode();
            assert_eq!(again(frame), Some(frame));
            frames += 1;
        };
        for (width, largest) in [
            (Width::Byte, 0xff),
            (Width::Half, 0xffff),
            (Width::Word, 0xffff_ffff),
            (Width::Double, u64::MAX),
        ] {
            for operation in [
                Operation::Read,
                Operation::Write(Untrusted::new(0)),
                Operation::Write(Untrusted::new(largest)),
            ] {
                check(Message::Access {
                    address: Untrusted::new(0x900_0000),
                    width,
                    operation,
                });
            }
        }
        check(Message::Power([1, 2, 3, 4].map(Untrusted::new)));
        check(Message::Trace([1, 2, 3, 4].map(Untrusted::new)));
        check(Message::Done(Untrusted::new(u64::MAX)));
        for error in [
            OdoError::Misaligned,
            OdoError::InvalidRange,
            OdoError::Overlap,
            OdoError::CapacityExhausted,
            OdoError::NotFound,
        ] {
            check(Message::Refused(error));
        }
        assert_eq!(frames, 20);
    }

    #[test]
    fn a_value_too_large_for_its_access_is_refused() {
        let message = Message::Access {
            address: Untrusted::new(0),
            width: Width::Byte,
            operation: Operation::Write(Untrusted::new(0x100)),
        };
        assert_eq!(again(message.encode()), None);
    }

    #[test]
    fn words_past_the_length_are_ignored() {
        let mut frame = Message::Done(Untrusted::new(7)).encode();
        let sent = frame;
        frame.words[3] = 1;
        assert_eq!(again(frame), Some(sent));
    }
}
