// SPDX-License-Identifier: MIT
//! Rust face of the proved core of what a guest's screen device does, `Odo.Core.Display`.
//!
//! A [`Display`] is one guest's device: the pictures that the guest made, each in a slot of its
//! own, and what is on its screen.  [`Display::take`] does what `Odo.Spec.Display.Device.take`
//! says with one request of the guest's.
//!
//! **A picture is copied, never shared.**  The guest attaches pieces of its memory to a picture,
//! and the machine's address map has resolved each of them before it gets here.  A copy is a
//! list of [`Run`]s, which the loop that `Odo.Refinement.Display.loop` states finds.
//! `copy_correct` there proves that they are the bytes the guest named, and `copy_in_bounds`
//! that each lies in a piece that the guest attached and in the picture's own bytes of its own
//! slot.  A copy takes at most one round for each line and each piece.
//!
//! It allocates nothing, and nothing that one guest does takes a slot from another's device.

#![no_std]

use odo_core_memory_map::Buffer;
use odo_untrusted::{open, Untrusted};

mod answer;

pub use answer::{Answer, Refusal, Reply};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The most bytes of a request that the device looks at, but for the list of pieces that
/// follows a request to attach them.
pub const REQUEST: usize = 56;

/// Where the list of pieces begins in a request to attach them.
pub const LIST: usize = 32;

/// The queue that a request came by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Queue {
    /// The one for pictures and the screen.
    Control,
    /// The one for the pointer.
    Cursor,
}

/// The device's one copy of the start of a request.
#[derive(Clone, Copy, Debug)]
pub struct Request {
    /// The header's words, and those after it.  They are zero past the length.
    words: [u64; REQUEST / 8],
    length: u64,
}

impl Request {
    /// A request of `length` bytes that begins with these.  Those past the length are not
    /// looked at.
    #[must_use]
    pub fn new(bytes: Untrusted<[u8; REQUEST]>, length: usize) -> Self {
        let mut bytes = open(bytes);
        if let Some(past) = bytes.get_mut(length..) {
            past.fill(0);
        }
        let mut words = [0; REQUEST / 8];
        for (word, bytes) in words.iter_mut().zip(bytes.as_chunks::<8>().0) {
            *word = u64::from_le_bytes(*bytes);
        }
        Self {
            words,
            length: u64::try_from(length).unwrap_or(u64::MAX),
        }
    }

    /// The number that the driver waits to see again, if it does.
    #[must_use]
    pub fn fence(&self) -> Option<u64> {
        let [kind, fence, ..] = self.words;
        (linked::odo_core_display_fenced(self.length, kind) == 1).then_some(fence)
    }
}

/// What the pixels of a picture mean.  Each has four bytes: blue, green, red and one more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// The fourth byte says how much of the pixel covers what is behind it.
    Transparent,
    /// The fourth byte means nothing.
    Opaque,
}

/// A part of a picture, in pixels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    /// Its left edge.
    pub x: u64,
    /// Its upper edge.
    pub y: u64,
    /// How wide it is.
    pub width: u64,
    /// How high it is.
    pub height: u64,
}

/// What is on the guest's screen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shown {
    /// The slot.
    pub slot: usize,
    /// The part of the picture there.
    pub part: Part,
}

/// The pointer's picture.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Image {
    /// The slot.
    pub slot: usize,
    /// The column of the pixel that points.  The guest chose it, and it need not be in the
    /// picture.
    pub x: u64,
    /// Its line, likewise.
    pub y: u64,
}

/// The pointer, where the guest put it, which need not be on the screen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pointer {
    /// The column that it points at.
    pub x: u64,
    /// The line.
    pub y: u64,
    /// Its picture, unless it is hidden.
    pub image: Option<Image>,
}

/// Bytes to copy from the guest's memory into a slot.
#[derive(Debug)]
pub struct Run<'a> {
    /// The guest's memory that they are in.
    pub piece: &'a Buffer,
    /// Where they begin in it.
    pub from: u64,
    /// The slot.
    pub slot: usize,
    /// Where they go in it.
    pub to: u64,
    /// How many they are.
    pub length: u64,
}

/// A slot, and the picture in it.
#[derive(Debug)]
struct Slot<const P: usize> {
    /// The guest's number for the picture, or 0 if there is none: the core refuses that number.
    number: u64,
    format: Format,
    /// Its width, and its height in the upper half.
    size: u64,
    /// The guest's memory for it: the first `count`.
    pieces: [Option<Buffer>; P],
    count: usize,
    /// The bytes in all of them.
    total: u64,
}

impl<const P: usize> Slot<P> {
    const EMPTY: Self = Self {
        number: 0,
        format: Format::Opaque,
        size: 0,
        pieces: [const { None }; P],
        count: 0,
        total: 0,
    };
}

/// One guest's screen device, with `S` slots for pictures, each in at most `P` pieces of the
/// guest's memory.
#[derive(Debug)]
pub struct Display<const S: usize, const P: usize> {
    /// The bytes of a slot.
    room: u64,
    /// The size that the guest is told its screen has.
    width: u32,
    height: u32,
    slots: [Slot<P>; S],
    shown: Option<Shown>,
    pointer: Pointer,
}

impl<const S: usize, const P: usize> Display<S, P> {
    /// A device as a guest finds it, with slots of `room` bytes and a screen of this size.
    #[must_use]
    pub const fn new(room: u64, width: u32, height: u32) -> Self {
        Self {
            room,
            width,
            height,
            slots: [const { Slot::EMPTY }; S],
            shown: None,
            pointer: Pointer {
                x: 0,
                y: 0,
                image: None,
            },
        }
    }

    /// What is on the guest's screen, if anything.
    #[must_use]
    pub const fn shown(&self) -> Option<Shown> {
        self.shown
    }

    /// The guest's pointer.
    #[must_use]
    pub const fn pointer(&self) -> Pointer {
        self.pointer
    }

    /// What the pixels of the picture in a slot mean, and how many are in a line of it.
    #[must_use]
    pub fn picture(&self, slot: usize) -> Option<(Format, u64)> {
        let slot = self.slots.get(slot).filter(|slot| slot.number != 0)?;
        Some((slot.format, low(slot.size)))
    }

    /// Does one request, and says what to answer.
    ///
    /// `pieces` gives the list of a request to attach memory, each piece as the machine's
    /// address map resolved it, or nothing where it refused.  No other request reads from it,
    /// and none reads more than `P`.  `copy` copies bytes, before the request is answered.
    pub fn take(
        &mut self,
        queue: Queue,
        request: &Request,
        pieces: impl Iterator<Item = Option<Buffer>>,
        copy: impl FnMut(Run<'_>),
    ) -> Answer {
        let done = match queue {
            Queue::Control => self.control(request, pieces, copy),
            Queue::Cursor => self.cursor(request),
        };
        done.unwrap_or_else(Answer::Refused)
    }

    /// Does a request about pictures or the screen.
    fn control(
        &mut self,
        request: &Request,
        pieces: impl Iterator<Item = Option<Buffer>>,
        copy: impl FnMut(Run<'_>),
    ) -> Result<Answer, Refusal> {
        let [kind, _, _, a, b, c, d] = request.words;
        match linked::odo_core_display_command(0, request.length, kind, a, b, c, d) {
            0x100 => {
                return Ok(Answer::ScreenSize {
                    width: self.width,
                    height: self.height,
                });
            }
            0x101 => {
                let format = match high(a) {
                    1 => Format::Transparent,
                    _ => Format::Opaque,
                };
                self.create(low(a), format, b)?;
            }
            0x102 => {
                let (slot, picture) = self.find(low(a))?;
                picture.number = 0;
                picture.detach();
                self.shown = self.shown.filter(|shown| shown.slot != slot);
                self.pointer.image = self.pointer.image.filter(|image| image.slot != slot);
            }
            0x103 => {
                let slot = self.find_part(high(c), a, b)?.0;
                self.shown = Some(Shown {
                    slot,
                    part: Part {
                        x: low(a),
                        y: high(a),
                        width: low(b),
                        height: high(b),
                    },
                });
            }
            0x203 => self.shown = None,
            0x104 => {
                self.find_part(low(c), a, b)?;
            }
            0x105 => {
                let (slot, picture) = self.find_part(low(d), a, b)?;
                picture.copy(slot, a, b, c, copy)?;
            }
            0x106 => self.find(low(a))?.1.attach(high(a), pieces)?,
            0x107 => self.find(low(a))?.1.detach(),
            code => return Err(Refusal::of(code)),
        }
        Ok(Answer::Done)
    }

    /// Does a request about the pointer.
    fn cursor(&mut self, request: &Request) -> Result<Answer, Refusal> {
        let [kind, _, _, a, b, c, d] = request.words;
        match linked::odo_core_display_command(1, request.length, kind, a, b, c, d) {
            0x300 => {
                let image = match low(c) {
                    0 => None,
                    number => Some(Image {
                        slot: self.find(number)?.0,
                        x: high(c),
                        y: low(d),
                    }),
                };
                self.pointer.image = image;
            }
            0x301 => {}
            code => return Err(Refusal::of(code)),
        }
        self.pointer.x = high(a);
        self.pointer.y = low(b);
        Ok(Answer::Done)
    }

    /// Makes a picture in the first slot that has none.
    fn create(&mut self, number: u64, format: Format, size: u64) -> Result<(), Refusal> {
        if self.find(number).is_ok() {
            return Err(Refusal::NoSuchPicture);
        }
        if linked::odo_core_display_fits(self.room, size) == 0 {
            return Err(Refusal::NoRoom);
        }
        let slot = self.slots.iter_mut().find(|slot| slot.number == 0);
        let slot = slot.ok_or(Refusal::NoRoom)?;
        slot.number = number;
        slot.format = format;
        slot.size = size;
        slot.detach();
        Ok(())
    }

    /// The slot of the picture with this number, which is not 0.
    fn find(&mut self, number: u64) -> Result<(usize, &mut Slot<P>), Refusal> {
        let mut slots = self.slots.iter_mut().enumerate();
        slots
            .find(|(_, slot)| slot.number == number)
            .ok_or(Refusal::NoSuchPicture)
    }

    /// The slot of the picture with this number, if the part is wholly in the picture.
    fn find_part(
        &mut self,
        number: u64,
        corner: u64,
        extent: u64,
    ) -> Result<(usize, &mut Slot<P>), Refusal> {
        let (slot, picture) = self.find(number)?;
        if linked::odo_core_display_has(picture.size, corner, extent) == 0 {
            return Err(Refusal::BadParameter);
        }
        Ok((slot, picture))
    }
}

impl<const P: usize> Slot<P> {
    /// Keeps the memory that holds the picture, `count` pieces of it.
    fn attach(
        &mut self,
        count: u64,
        mut pieces: impl Iterator<Item = Option<Buffer>>,
    ) -> Result<(), Refusal> {
        if self.count != 0 {
            return Err(Refusal::BadParameter);
        }
        let count = usize::try_from(count).map_err(|_| Refusal::NoRoom)?;
        let kept = self.pieces.get_mut(..count).ok_or(Refusal::NoRoom)?;
        let mut total = 0_u64;
        for kept in kept {
            let piece = pieces.next().flatten().ok_or(Refusal::BadParameter)?;
            // A guest writes a length in 32 bits, so this does not overflow.
            total = total
                .checked_add(piece.length())
                .ok_or(Refusal::BadParameter)?;
            *kept = Some(piece);
        }
        self.count = count;
        self.total = total;
        Ok(())
    }

    /// Gives the guest its memory back.
    fn detach(&mut self) {
        self.count = 0;
        self.total = 0;
    }

    /// Copies a part of the picture from `offset` of the guest's memory for it, as
    /// `Odo.Refinement.Display.copy` does.
    fn copy(
        &self,
        slot: usize,
        corner: u64,
        extent: u64,
        offset: u64,
        mut copy: impl FnMut(Run<'_>),
    ) -> Result<(), Refusal> {
        let last = linked::odo_core_display_last(self.size, extent, offset, self.total);
        if last == 0 {
            return Err(Refusal::BadParameter);
        }
        let line = low(self.size).wrapping_mul(4);
        let stretch = linked::odo_core_display_stretch(self.size, extent);
        let target = linked::odo_core_display_target(self.size, corner);
        let gap = line.wrapping_sub(stretch);
        let mut at = offset;
        let mut end = offset.wrapping_add(stretch);
        let mut start = 0_u64;
        for piece in self.pieces.iter().take(self.count).flatten() {
            let stop = start.wrapping_add(piece.length());
            loop {
                let length = linked::odo_core_display_run(at, end, stop);
                if length == 0 {
                    break;
                }
                copy(Run {
                    piece,
                    from: at.wrapping_sub(start),
                    slot,
                    to: at.wrapping_sub(offset).wrapping_add(target),
                    length,
                });
                at = at.wrapping_add(length);
                if at < end {
                    break;
                }
                if last <= end {
                    return Ok(());
                }
                at = end.wrapping_add(gap);
                end = end.wrapping_add(line);
            }
            start = stop;
        }
        Ok(())
    }
}

/// The lower number of a word.
const fn low(word: u64) -> u64 {
    word & 0xffff_ffff
}

/// The upper number of a word.
const fn high(word: u64) -> u64 {
    word >> 32
}
