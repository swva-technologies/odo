// SPDX-License-Identifier: MIT
//! Draws the screen: each window's picture in its frame, the bar and the pointer.
//!
//! It decides nothing about who draws a pixel: the proved core of `odo-core-windows` says so
//! for each, and what is left is to fill each stretch of a line with what its owner has there.
//! A machine's picture is asked for only where the core says that the machine draws, so nothing
//! that a machine puts in its picture is seen anywhere else.
//!
//! The bar says who hears the keyboard.  If a machine does, all of the bar has the color of
//! its window and shows its name.  If Odo does, the bar is dark and lists the windows, each in its
//! color, with the number of the key that chooses it.  A name has no space, so no name looks
//! like an entry of that list.
//!
//! It allocates nothing, and a line takes at most four answers of the core for each window and
//! one more.

#![no_std]
#![forbid(unsafe_code)]

use odo_core_windows::{Desk, Owner, Place};
use odo_types::VmId;

mod letters;

/// How a machine's window is told from the others, as the manifest has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Look {
    /// The machine.
    pub machine: VmId,
    /// Its name: letters, digits and hyphens, and then zeros.
    pub name: [u8; 16],
    /// Its color: blue in the lowest byte, then green and red.
    pub color: u32,
}

/// Where the machines' pictures are.
pub trait Pictures {
    /// Fills a line with a machine's pixels from this column and line of its picture on.  It
    /// leaves those that the machine does not have as they are, which is black.
    fn line(&mut self, machine: VmId, column: u64, line: u64, into: &mut [u32]);
}

/// The ground behind the windows.
const GROUND: u32 = 0x20_2830;
/// The bar while Odo hears the keyboard.
const BAR: u32 = 0x10_1010;
/// The frame of a machine without a look, which has no name either.
const NAMELESS: u32 = 0x80_8080;
const WHITE: u32 = 0xff_ffff;
const BLACK: u32 = 0;

/// The screen's pixels for each pixel of a character, across and down.
const SCALE: u64 = 2;
/// The width of a character with the space after it.
const LETTER: u64 = 12;
/// The space before a text.
const MARGIN: u64 = 6;
/// The lines of the bar, and those of a frame above its picture, that are above the text.
const ABOVE_IN_BAR: u64 = 4;
const ABOVE_IN_FRAME: u64 = 2;
/// The lines of a frame above its picture.
const TITLE: u64 = 20;

/// The pointer: for each line, how many pixels it has and whether all are its edge.
const POINTER: [(u64, bool); 14] = [
    (1, true),
    (2, true),
    (3, false),
    (4, false),
    (5, false),
    (6, false),
    (7, false),
    (8, false),
    (9, false),
    (10, false),
    (11, true),
    (4, false),
    (3, false),
    (2, true),
];

/// What is to be on the screen.
#[derive(Clone, Copy, Debug)]
pub struct Scene<'a, const N: usize> {
    /// The windows and their places.
    pub desk: &'a Desk<N>,
    /// How they look, in the order of the keys that choose them.
    pub looks: &'a [Look],
    /// The machine that hears the keyboard, or `None` if Odo does.
    pub focus: Option<VmId>,
    /// The column and the line that the pointer points at.
    pub pointer: Option<(u64, u64)>,
}

impl<const N: usize> Scene<'_, N> {
    /// Draws line `y` of the screen.  Pixels that are not on the screen stay as they are.
    pub fn draw(&self, y: u64, line: &mut [u32], pictures: &mut impl Pictures) {
        let mut x = 0;
        // Each stretch ends right of where it begins.
        while let Some(stretch) = self.desk.at(x, y) {
            let Some(part) = part(line, x, stretch.end) else {
                break;
            };
            match stretch.owner {
                Owner::Ground => part.fill(GROUND),
                Owner::Bar => self.bar(y, part),
                Owner::Frame(machine) => self.frame(machine, x, y, part),
                Owner::Picture {
                    machine,
                    column,
                    line,
                } => {
                    part.fill(BLACK);
                    pictures.line(machine, column, line, part);
                    // The highest byte of a machine's pixel means nothing.
                    for pixel in part {
                        *pixel &= WHITE;
                    }
                }
            }
            x = stretch.end;
        }
        self.point(y, line);
    }

    fn look(&self, machine: VmId) -> Option<&Look> {
        self.looks.iter().find(|look| look.machine == machine)
    }

    /// A part of a window's frame, from column `x` on.
    fn frame(&self, machine: VmId, x: u64, y: u64, part: &mut [u32]) {
        let Some(look) = self.look(machine) else {
            return part.fill(NAMELESS);
        };
        part.fill(look.color);
        let Some(Place {
            x: left, y: top, ..
        }) = self.desk.place(machine)
        else {
            return;
        };
        let above = top.saturating_sub(TITLE).saturating_add(ABOVE_IN_FRAME);
        if let Some(down) = y.checked_sub(above) {
            write(&look.name, down, left, x, readable(look.color), part);
        }
    }

    /// Line `y` of the bar.
    fn bar(&self, y: u64, line: &mut [u32]) {
        let down = y.checked_sub(ABOVE_IN_BAR);
        if let Some(focus) = self.focus {
            let (name, color) = self
                .look(focus)
                .map_or(([0; 16], NAMELESS), |look| (look.name, look.color));
            line.fill(color);
            if let Some(down) = down {
                write(&name, down, MARGIN, 0, readable(color), line);
            }
            return;
        }
        line.fill(BAR);
        let mut left = 0_u64;
        for (key, look) in (b'1'..=b'9').zip(self.looks) {
            let mut text = [0; 18];
            let [number, _space, name @ ..] = &mut text;
            *number = key;
            *name = look.name;
            let letters = name.iter().take_while(|letter| **letter != 0).count();
            let letters = u64::try_from(letters).unwrap_or(0).saturating_add(2);
            let start = left.saturating_add(MARGIN);
            let end = letters.saturating_mul(LETTER).saturating_add(start);
            // An entry that is not whole might be taken for another.
            let Some(entry) = part(line, left, end) else {
                break;
            };
            entry.fill(look.color);
            if let Some(down) = down {
                write(&text, down, start, left, readable(look.color), entry);
            }
            left = end.saturating_add(MARGIN);
        }
    }

    /// The pointer's pixels in line `y`.  It is Odo's, and in front of everything.
    fn point(&self, y: u64, line: &mut [u32]) {
        let Some((x, top)) = self.pointer else { return };
        let row = y
            .checked_sub(top)
            .and_then(|down| usize::try_from(down).ok());
        let Some((width, edge)) = row.and_then(|row| POINTER.get(row)) else {
            return;
        };
        for n in 0..*width {
            let last = n.saturating_add(1) == *width;
            let color = if *edge || n == 0 || last {
                BLACK
            } else {
                WHITE
            };
            let place = usize::try_from(x.saturating_add(n)).ok();
            if let Some(pixel) = place.and_then(|place| line.get_mut(place)) {
                *pixel = color;
            }
        }
    }
}

/// The pixels from column `from` to `to`, if there are any and the line has them all.
fn part(line: &mut [u32], from: u64, to: u64) -> Option<&mut [u32]> {
    let [from, to] = [from, to].map(|column| usize::try_from(column).ok());
    line.get_mut(from?..to?).filter(|part| !part.is_empty())
}

/// Black or white, whichever is seen better on a color.
fn readable(color: u32) -> u32 {
    let [blue, green, red, _] = color.to_le_bytes().map(u32::from);
    // How bright it looks, in eighths.
    let bright = 2 * red + 5 * green + blue;
    if bright > 4 * 0xff {
        BLACK
    } else {
        WHITE
    }
}

/// Writes a line of a text, `down` lines from its top, that starts in column `left`, as far as
/// it is in a part of the screen's line that begins at column `x`.
fn write(text: &[u8], down: u64, left: u64, x: u64, color: u32, part: &mut [u32]) {
    let Ok(row) = usize::try_from(down / SCALE) else {
        return;
    };
    for (column, pixel) in (x..).zip(part) {
        let Some(across) = column.checked_sub(left) else {
            continue;
        };
        let letter = usize::try_from(across / LETTER).ok();
        let within = usize::try_from(across % LETTER / SCALE).unwrap_or(0);
        let Some(letter) = letter.and_then(|n| text.get(n)) else {
            break;
        };
        if letters::has(*letter, within, row) {
            *pixel = color;
        }
    }
}

const _: () = assert!(LETTER == SCALE * 6 && letters::WIDTH == 6 && letters::HEIGHT == 8);
