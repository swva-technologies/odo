// SPDX-License-Identifier: GPL-3.0-or-later
//! Puts a guest's kernel in its RAM.
//!
//! [`load`] hashes the kernel's file where it lies, compares the hash with the
//! manifest's, unpacks the file into guest RAM if it is a gzip member and copies it if
//! it is a plain arm64 `Image`, and says where the kernel, its initial file system
//! and its device tree go.
//!
//! `Odo.Spec.KernelLoad` states what it does, and `Odo.Refinement.KernelLoad` proves a
//! Lean form of its steps: an accepted file has the manifest's hash and is in RAM as
//! Lean-gz's specification unpacks it, the layout is what Linux's boot protocol asks for,
//! and nothing before the kernel's address or past its last byte changes.  This crate
//! makes the same steps in the same order.  That it does rests on review and on the
//! vectors that `odo-core-image` replays.
//!
//! The decoder loads and stores eight bytes at any address, so all the memory given
//! here must be normal memory, with the MMU on.  Its stack is at most 752 bytes, which is
//! measured by Lean-gz and not proved.

#![no_std]
#![forbid(unsafe_code)]
#![deny(clippy::arithmetic_side_effects)]

use lean_gz::{Answer, Decoder, WORK_WORDS};
use odo_core_kernel_image::{place, Layout, Lengths, HEADER_LENGTH};
use odo_core_sha256::{digest, Digest};
use odo_types::Ipa;

/// The room in which a kernel's first bytes are unpacked.
///
/// The decoder writes a match or a stored block whole or not at all, and the longest is a
/// stored block of 65,535 bytes.  One that begins inside the header fits here, so
/// no kernel is refused for want of this room (`Odo.Refinement.KernelPeek.peek_agrees`).
const PEEK_ROOM: usize = 65_600;

/// The memory that loading works in, 90,624 bytes.  It may hold anything at first, and can
/// be used again.  It is too large for a component's stack.
#[derive(Debug)]
pub struct Work {
    /// The decoder's.
    decoder: [u64; WORK_WORDS],
    /// The kernel's first bytes.
    peek: [u8; PEEK_ROOM],
}

impl Work {
    /// A work area, for a `static` or for memory that a heap gave.
    #[must_use]
    #[expect(
        clippy::large_stack_arrays,
        reason = "a static's is built at compile time"
    )]
    pub const fn new() -> Self {
        Self {
            decoder: [0; WORK_WORDS],
            peek: [0; PEEK_ROOM],
        }
    }
}

impl Default for Work {
    fn default() -> Self {
        Self::new()
    }
}

/// Why a guest's kernel is not loaded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The file does not have the manifest's hash, or is too long to have one.
    WrongHash,
    /// The file is a gzip member that cannot be unpacked into the room there is.
    Gzip(lean_gz::Refusal),
    /// The gzip member ends before the file does.
    TrailingBytes,
    /// The kernel is shorter than its header.
    TooShort,
    /// The images cannot be placed.
    Image(odo_core_kernel_image::Refusal),
    /// The kernel's address is not the one it was unpacked to.
    /// `Odo.Refinement.KernelPeek.never_moved` proves that this does not happen.
    Moved,
}

/// The region is too small for the kernel.
const NO_ROOM: Refusal = Refusal::Image(odo_core_kernel_image::Refusal::DoesNotFit);

/// How long the images beside the kernel are, in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Beside {
    /// The initial file system; 0 if there is none.
    pub initramfs: u64,
    /// The device tree.
    pub tree: u64,
}

/// A kernel that is in guest RAM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loaded {
    /// Where each image goes.  The kernel is there already.
    pub layout: Layout,
    /// The kernel's exact length in bytes.
    pub length: u64,
}

/// Loads the kernel in `file`, whose hash must be `hash`, into `ram`, the guest's
/// region of RAM at the address `base`.
///
/// Nothing else may be able to write `file` until this returns, nor the kernel from then
/// until the guest's first instruction.  The caller writes the initial file system and the
/// device tree, and only after this accepts the kernel.
///
/// # Errors
///
/// Why `Odo.Spec.KernelLoad.load` refuses the file.  `ram` may then hold a part of the
/// kernel: the guest must not start, and the memory must be scrubbed before it is used
/// again.
pub fn load(
    file: &[u8],
    hash: &Digest,
    base: Ipa,
    ram: &mut [u8],
    beside: Beside,
    work: &mut Work,
) -> Result<Loaded, Refusal> {
    // First, so that a file nobody vouches for costs no more than its hash.
    if digest(file).as_ref() != Some(hash) {
        return Err(Refusal::WrongHash);
    }
    let first = peek(file, work)?;
    let size = length_of(ram);
    // Only the kernel's address is used, and it does not depend on the length.
    let early = place_for(base, size, &first, length_of(&first), beside)?;
    let start = offset(base, early.kernel)?;
    let room = ram.get_mut(start..).ok_or(NO_ROOM)?;
    let length = fill(file, room, work)?;
    settle(base, ram, start, length, beside)
}

/// The kernel's first bytes.
fn peek(file: &[u8], work: &mut Work) -> Result<[u8; HEADER_LENGTH], Refusal> {
    if !is_gzip(file) {
        return file.first_chunk().copied().ok_or(Refusal::TooShort);
    }
    let limit = length_of(&[0; HEADER_LENGTH]);
    match Decoder::new(file, &mut work.peek, &mut work.decoder).decode(limit) {
        Answer::Done { written, .. } | Answer::More { written } if written == limit => {
            work.peek.first_chunk().copied().ok_or(Refusal::TooShort)
        }
        Answer::Done { .. } | Answer::More { .. } => Err(Refusal::TooShort),
        Answer::Refused(why) => Err(Refusal::Gzip(why)),
    }
}

/// Puts the kernel at the start of `room`, and gives its length.
fn fill(file: &[u8], room: &mut [u8], work: &mut Work) -> Result<u64, Refusal> {
    if !is_gzip(file) {
        room.get_mut(..file.len())
            .ok_or(NO_ROOM)?
            .copy_from_slice(file);
        return Ok(length_of(file));
    }
    match Decoder::new(file, room, &mut work.decoder).decode(u64::MAX) {
        // The decoder ignores what follows the member.
        Answer::Done { consumed, written } if consumed == length_of(file) => Ok(written),
        Answer::Done { .. } => Err(Refusal::TrailingBytes),
        // Not so: there was no limit.
        Answer::More { .. } => Err(Refusal::Gzip(lean_gz::Refusal::OutputFull)),
        Answer::Refused(why) => Err(Refusal::Gzip(why)),
    }
}

/// Places the images for the kernel of `length` bytes that is at `start` in `ram`, by its
/// own header.
fn settle(
    base: Ipa,
    ram: &[u8],
    start: usize,
    length: u64,
    beside: Beside,
) -> Result<Loaded, Refusal> {
    let header = usize::try_from(length)
        .ok()
        .and_then(|length| ram.get(start..)?.get(..length)?.first_chunk())
        .ok_or(Refusal::TooShort)?;
    let layout = place_for(base, length_of(ram), header, length, beside)?;
    if offset(base, layout.kernel)? != start {
        return Err(Refusal::Moved);
    }
    Ok(Loaded { layout, length })
}

/// Places the images for a kernel of `kernel` bytes with this header.
fn place_for(
    base: Ipa,
    size: u64,
    header: &[u8; HEADER_LENGTH],
    kernel: u64,
    beside: Beside,
) -> Result<Layout, Refusal> {
    let lengths = Lengths {
        kernel,
        initramfs: beside.initramfs,
        tree: beside.tree,
    };
    place(base, size, header, lengths).map_err(Refusal::Image)
}

/// How far `address` is into the region at `base`.
fn offset(base: Ipa, address: Ipa) -> Result<usize, Refusal> {
    address
        .raw()
        .checked_sub(base.raw())
        .and_then(|offset| usize::try_from(offset).ok())
        .ok_or(NO_ROOM)
}

/// Whether a file starts with gzip's two magic bytes.
fn is_gzip(file: &[u8]) -> bool {
    file.starts_with(&[0x1f, 0x8b])
}

/// The length of some bytes.  A length fits in 64 bits on every target Rust has.
fn length_of(bytes: &[u8]) -> u64 {
    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
}

#[cfg(test)]
mod tests {
    use odo_core_kernel_image::Refusal as Placement;

    use super::*;

    const RAM: Ipa = Ipa::new(0x4000_0000);
    const NONE: Beside = Beside {
        initramfs: 0,
        tree: 0,
    };

    /// A plain kernel of 0x1100 bytes that asks for one page.
    fn kernel() -> [u8; 0x1100] {
        let mut kernel = [0xc3; 0x1100];
        kernel[8..24].fill(0);
        kernel[16..24].copy_from_slice(&0x1000_u64.to_le_bytes());
        kernel[56..60].copy_from_slice(b"ARM\x64");
        kernel
    }

    fn load_at(base: Ipa, ram: &mut [u8], beside: Beside) -> Result<Loaded, Refusal> {
        let kernel = kernel();
        let hash = digest(&kernel).unwrap();
        load(&kernel, &hash, base, ram, beside, &mut Work::new())
    }

    #[test]
    fn a_region_that_is_not_one_is_refused_before_it_is_written() {
        for (base, size) in [
            (0x4000_0800, 0x3000),
            (0x4000_0000, 0x3001),
            (!0xfff, 0x3000),
        ] {
            let mut ram = [7; 0x4000];
            let refused = load_at(Ipa::new(base), &mut ram[..size], NONE);
            assert_eq!(refused, Err(Refusal::Image(Placement::DoesNotFit)));
            assert!(ram.iter().all(|byte| *byte == 7));
        }
    }

    #[test]
    fn the_images_beside_the_kernel_start_after_its_real_length() {
        let beside = Beside {
            initramfs: 0x1000,
            tree: 0x800,
        };
        let loaded = load_at(RAM, &mut [0; 0x4000], beside).unwrap();
        assert_eq!(loaded.length, 0x1100);
        assert_eq!(loaded.layout.initramfs, Ipa::new(0x4000_2000));
        // As placed for what the header asks, they would fit.
        let refused = load_at(RAM, &mut [0; 0x3000], beside);
        assert_eq!(refused, Err(Refusal::Image(Placement::DoesNotFit)));
    }

    #[test]
    fn a_kernel_away_from_the_address_its_header_asks_for_is_refused() {
        let kernel = kernel();
        let mut ram = [0; 0x4000];
        ram[0x1000..0x2100].copy_from_slice(&kernel);
        let settle = |ram: &[u8], start| settle(RAM, ram, start, 0x1100, NONE);
        assert_eq!(settle(&ram, 0x1000), Err(Refusal::Moved));
        ram[..0x1100].copy_from_slice(&kernel);
        assert!(settle(&ram, 0).is_ok());
    }

    #[test]
    fn a_header_that_the_kernel_does_not_fill_is_refused() {
        // RAM holds a whole header, of which the kernel wrote all but a byte.
        let refused = settle(RAM, &kernel()[..0x1000], 0, 63, NONE);
        assert_eq!(refused, Err(Refusal::TooShort));
    }
}
