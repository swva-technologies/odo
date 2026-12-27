// SPDX-License-Identifier: MIT
//! What a guest is answered.

/// Why a request was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is too short, or there is no such request on its queue.
    Unknown,
    /// The picture is larger than a slot, no slot is free, or its memory is in too many pieces.
    NoRoom,
    /// There is one screen, number 0.
    NoSuchScreen,
    /// There is no picture with this number, or for a new one, there is.
    NoSuchPicture,
    /// Something in it is empty, out of bounds, or not taken here.
    BadParameter,
}

impl Refusal {
    /// The refusal that the core gave the number of.
    pub(crate) const fn of(code: u64) -> Self {
        match code {
            0x1201 => Self::NoRoom,
            0x1202 => Self::NoSuchScreen,
            0x1203 => Self::NoSuchPicture,
            0x1205 => Self::BadParameter,
            _ => Self::Unknown,
        }
    }

    const fn code(self) -> u32 {
        match self {
            Self::Unknown => 0x1200,
            Self::NoRoom => 0x1201,
            Self::NoSuchScreen => 0x1202,
            Self::NoSuchPicture => 0x1203,
            Self::BadParameter => 0x1205,
        }
    }
}

/// What a guest is answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// It was done.
    Done,
    /// The screen's size in pixels.
    ScreenSize {
        /// The pixels of a line.
        width: u32,
        /// The lines.
        height: u32,
    },
    /// It was not done.
    Refused(Refusal),
}

/// The bytes of a header, and of the longest answer: a size for each of 16 screens follows.
const HEADER: usize = 24;
const LONGEST: usize = HEADER + 16 * 24;

/// An answer as the guest reads it.
#[derive(Clone, Copy, Debug)]
pub struct Reply {
    bytes: [u8; LONGEST],
    length: usize,
}

impl Reply {
    /// The bytes to write.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or_default()
    }
}

impl Answer {
    /// The answer to a request with this fence (`Odo.Spec.VirtioGpu.Answer.bytes`).
    #[must_use]
    pub fn reply(self, fence: Option<u64>) -> Reply {
        let (code, screen, length) = match self {
            Self::Done => (0x1100, [0; 2], HEADER),
            Self::ScreenSize { width, height } => (0x1101, [width, height], LONGEST),
            Self::Refused(why) => (why.code(), [0; 2], HEADER),
        };
        let [width, height] = screen;
        let shown = u32::from(length == LONGEST);
        let fenced = u32::from(fence.is_some());
        let fence = fence.unwrap_or(0).to_le_bytes();
        let words = [code, fenced, 0, 0, 0, 0, 0, 0, width, height, shown];
        let mut bytes = [0; LONGEST];
        for (place, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(words) {
            *place = word.to_le_bytes();
        }
        if let Some(place) = bytes.get_mut(8..16) {
            place.copy_from_slice(&fence);
        }
        Reply { bytes, length }
    }
}
