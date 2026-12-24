// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that places a guest kernel in its RAM,
//! `Odo.Core.KernelImage`.
//!
//! [`place`] reads the header of an arm64 `Image` and says where the kernel, its
//! initial file system and its device tree go.
//! `Odo.Refinement.KernelImage.layout_eq_spec` proves the three calls it makes to
//! be `Odo.Spec.KernelImage.place`, whose layouts are what Linux's boot protocol
//! asks for (`place_good`).

#![no_std]
#![deny(clippy::arithmetic_side_effects)]

use odo_types::Ipa;

/// The linked core, declared by the build script.
#[allow(unsafe_code, unreachable_pub)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's functions on plain words, for the replay of the specification's
/// vectors.
pub mod words {
    pub use super::linked::{
        odo_core_image_initramfs as initramfs, odo_core_image_kernel as kernel,
        odo_core_image_tree as tree,
    };
}

/// The length of the header, in bytes.
pub const HEADER_LENGTH: usize = 64;

/// Why a guest's images are refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The kernel is not an arm64 `Image`.
    NotAnImage,
    /// Its header does not say how much memory it needs.
    NoSize,
    /// Its first instruction would not be aligned.
    Misaligned,
    /// The device tree is longer than 2 MiB.
    TreeTooLong,
    /// The region has no room for all three, or is not one: its base and size
    /// must be multiples of 4 KiB, and its end below 2^64.
    DoesNotFit,
}

/// How long each image is, in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lengths {
    /// The kernel's file.
    pub kernel: u64,
    /// The initial file system; 0 if there is none.
    pub initramfs: u64,
    /// The device tree.
    pub tree: u64,
}

/// Where each image begins.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The kernel, whose first byte is its entry point.
    pub kernel: Ipa,
    /// The initial file system.
    pub initramfs: Ipa,
    /// The device tree.
    pub tree: Ipa,
}

/// Places a guest's images in the region of its RAM at `base`, `size` bytes long.
///
/// # Errors
///
/// Why `Odo.Spec.KernelImage.place` refuses them.
pub fn place(
    base: Ipa,
    size: u64,
    header: &[u8; HEADER_LENGTH],
    lengths: Lengths,
) -> Result<Layout, Refusal> {
    let base = base.raw();
    // What `layout_eq_spec` assumes of the region.
    if (base | size) & 0xfff != 0 || base.checked_add(size).is_none() {
        return Err(Refusal::DoesNotFit);
    }
    let [word1, word2, word7] = [1, 2, 7].map(|i| word(header, i));
    let kernel = offset(words::kernel(
        base,
        size,
        word1,
        word2,
        word7,
        lengths.kernel,
    ))?;
    let initramfs = offset(words::initramfs(
        base,
        size,
        kernel,
        word2,
        lengths.kernel,
        lengths.initramfs,
    ))?;
    let tree = offset(words::tree(
        base,
        size,
        kernel,
        initramfs,
        lengths.initramfs,
        lengths.tree,
    ))?;
    let at = |offset| {
        base.checked_add(offset)
            .map(Ipa::new)
            .ok_or(Refusal::DoesNotFit)
    };
    Ok(Layout {
        kernel: at(kernel)?,
        initramfs: at(initramfs)?,
        tree: at(tree)?,
    })
}

/// An offset, or the refusal an odd word stands for.
#[inline]
const fn offset(word: u64) -> Result<u64, Refusal> {
    if word & 1 == 0 {
        return Ok(word);
    }
    Err(match word {
        1 => Refusal::NotAnImage,
        3 => Refusal::NoSize,
        5 => Refusal::Misaligned,
        7 => Refusal::TreeTooLong,
        _ => Refusal::DoesNotFit,
    })
}

/// A header's word `i`, 0 to 7.
#[inline]
fn word(header: &[u8; HEADER_LENGTH], i: usize) -> u64 {
    let (words, _) = header.as_chunks::<8>();
    words.get(i).map_or(0, |bytes| u64::from_le_bytes(*bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A header with this `text_offset` and `image_size`.
    fn header(text_offset: u64, image_size: u64) -> [u8; HEADER_LENGTH] {
        let mut header = [0; HEADER_LENGTH];
        header[8..16].copy_from_slice(&text_offset.to_le_bytes());
        header[16..24].copy_from_slice(&image_size.to_le_bytes());
        header[56..60].copy_from_slice(b"ARM\x64");
        header
    }

    const RAM: Ipa = Ipa::new(0x4010_0000);
    const LENGTHS: Lengths = Lengths {
        kernel: 0x1ff_0000,
        initramfs: 0x12_3456,
        tree: 0x4000,
    };

    #[test]
    fn a_kernel_goes_low_and_the_others_after_it() {
        let layout = place(RAM, 0x1000_0000, &header(0x8_0000, 0x200_0001), LENGTHS);
        assert_eq!(
            layout,
            Ok(Layout {
                kernel: Ipa::new(0x4028_0000),
                initramfs: Ipa::new(0x4228_1000),
                tree: Ipa::new(0x423a_5000),
            })
        );
    }

    #[test]
    fn each_refusal_is_named() {
        let size = 0x1000_0000;
        let good = header(0, 0x200_0000);
        let place = |size, header: [u8; HEADER_LENGTH], lengths| place(RAM, size, &header, lengths);
        assert_eq!(
            place(size, [0; HEADER_LENGTH], LENGTHS),
            Err(Refusal::NotAnImage)
        );
        assert_eq!(place(size, header(0, 0), LENGTHS), Err(Refusal::NoSize));
        assert_eq!(place(size, header(2, 1), LENGTHS), Err(Refusal::Misaligned));
        let long = Lengths {
            tree: 0x20_0001,
            ..LENGTHS
        };
        assert_eq!(place(size, good, long), Err(Refusal::TreeTooLong));
        // One page short of the last byte needed.
        assert!(place(0x222_8000, good, LENGTHS).is_ok());
        assert_eq!(place(0x222_7000, good, LENGTHS), Err(Refusal::DoesNotFit));
        assert_eq!(place(size + 1, good, LENGTHS), Err(Refusal::DoesNotFit));
    }
}
