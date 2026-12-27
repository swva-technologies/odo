// SPDX-License-Identifier: MIT
//! What each Linux draws and hears and its address on the network, which the bench and the program in Linux must agree on.
//! Both include this file.

/// What a Linux draws, and which keys it hears.  Two that run side by side differ in both.
#[derive(Clone, Copy)]
pub(crate) struct Drawing {
    /// The size of its screen in pixels, and of its picture.
    pub(crate) width: usize,
    pub(crate) height: usize,
    /// It is the second of two.
    pub(crate) other: bool,
}

/// What a Linux that runs alone draws, and what two side by side do.
pub(crate) const ALONE: Drawing = Drawing {
    width: 1024,
    height: 768,
    other: false,
};
pub(crate) const BESIDE: [Drawing; 2] = [
    Drawing {
        width: 800,
        height: 600,
        other: false,
    },
    Drawing {
        width: 800,
        height: 600,
        other: true,
    },
];

/// The addresses of the two that run side by side.
pub(crate) const ADDRESSES: [[u8; 6]; 2] = [[2, 0x64, 0x6f, 0, 0, 1], [2, 0x64, 0x6f, 0, 0, 2]];

/// The part that the second picture changes: its left, upper, right and lower edge, the last two
/// outside of it.
pub(crate) const CHANGED: [usize; 4] = [101, 53, 303, 151];

/// The column and the line of the picture that the pointer is moved to, and then moved to when the
/// guest hears again.
pub(crate) const POINTED: [(usize, usize); 2] = [(31, 46), (125, 46)];

impl Drawing {
    /// The bytes of its picture.
    pub(crate) const fn size(self) -> usize {
        4 * self.width * self.height
    }

    /// Pixel `n` of a picture, line by line.  No two pixels of the two guests' pictures are the
    /// same, so one that is in the wrong place, or in the wrong window, is a wrong one.
    pub(crate) const fn pixel(self, n: usize, second: bool) -> u32 {
        let (across, down) = (n % self.width, n / self.width);
        let [low, high, ..] = across.to_le_bytes();
        let [lower, higher, ..] = down.to_le_bytes();
        let [left, top, right, bottom] = CHANGED;
        let changed = left <= across && across < right && top <= down && down < bottom;
        // Both sizes are at most 1024, so these take the lowest six bits.
        let mut rest = high | higher << 2;
        if self.other {
            rest |= 0x10;
        }
        if second && changed {
            rest |= 0x20;
        }
        u32::from_le_bytes([low, lower, rest << 2, 0])
    }

    /// The codes of the keys that are typed for it, before it loses the focus and after.
    pub(crate) const fn letters(self) -> [u16; 2] {
        if self.other {
            [31, 33]
        } else {
            [30, 32]
        }
    }
}

/// Where a pointer says it is, on an axis with places from 0 to 32767, when it is in the middle
/// of one of `size` pixels.
pub(crate) const fn place(pixel: usize, size: usize) -> u16 {
    let [low, high, ..] = ((2 * pixel + 1) * 0x4000 / size).to_le_bytes();
    u16::from_le_bytes([low, high])
}
