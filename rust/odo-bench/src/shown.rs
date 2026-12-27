// SPDX-License-Identifier: MIT
//! What Linux draws, which the bench looks for on the guest's screen.  The bench and the program
//! in Linux both include this file.

/// The screen's size in pixels.
pub(crate) const WIDTH: usize = 1024;
pub(crate) const HEIGHT: usize = 768;

/// The bytes of a picture that fills it.
pub(crate) const PICTURE: usize = 4 * WIDTH * HEIGHT;

/// The part that the second picture changes: its left, upper, right and lower edge, the last two
/// outside of it.
pub(crate) const CHANGED: [usize; 4] = [101, 53, 303, 151];

/// Pixel `n` of a picture, line by line.  No two pixels near each other are the same, so one
/// that is in the wrong place is a wrong one.
pub(crate) const fn pixel(n: usize, second: bool) -> u32 {
    let [low, high, middle, other, ..] = n.wrapping_mul(0x9e37_79b9_7f4a_7c15).to_le_bytes();
    let pixel = u32::from_le_bytes([low, high, middle, other]);
    let (across, down) = (n % WIDTH, n / WIDTH);
    let [left, top, right, bottom] = CHANGED;
    let changed = left <= across && across < right && top <= down && down < bottom;
    if second && changed {
        !pixel
    } else {
        pixel
    }
}
