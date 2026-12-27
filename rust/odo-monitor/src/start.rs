// SPDX-License-Identifier: MIT
//! Puts a guest's images in its RAM.

use odo_core_device_tree::{self as device_tree, Guest, POOL_SIZE, RAM_BASE};
use odo_core_kernel_image::Layout;
use odo_core_sha256::{digest, Digest};
use odo_kernel_loader::{load, Beside, Work};
use odo_types::Ipa;

/// What a guest is started from.
#[derive(Clone, Copy, Debug)]
pub struct Images<'a> {
    /// The kernel's file: an arm64 `Image`, or one in a gzip member.
    pub kernel: &'a [u8],
    /// The hash the kernel's file must have.
    pub kernel_hash: &'a Digest,
    /// The initial file system; empty if there is none.
    pub initramfs: &'a [u8],
    /// The hash the initial file system must have.
    pub initramfs_hash: &'a Digest,
    /// The kernel's command line, without a zero at its end.
    pub command_line: &'a [u8],
    /// How many processors the guest has.
    pub processors: u64,
    /// Whether the guest has the development console.
    pub console: bool,
    /// Whether it has a disk.  The disk's pool is then the start of its RAM, and holds none
    /// of the images.
    pub disk: bool,
}

/// Where the guest's first processor begins, with its MMU and caches off, at EL1 with every
/// interrupt masked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Begin {
    /// Its program counter.
    pub entry: Ipa,
    /// Its `X0`: the device tree.  Every other register is 0.
    pub tree: Ipa,
}

/// Why a guest is not started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The kernel is not loaded.
    Kernel(odo_kernel_loader::Refusal),
    /// The initial file system does not have its hash.
    InitramfsHash,
    /// The guest's board cannot be described.
    Board(device_tree::Refusal),
    /// An image does not lie in RAM.  The cores' theorems say that this does not happen.
    Misplaced,
}

/// Puts the images and the device tree in `ram`, all of the guest's RAM.
///
/// The guest's first reads go past the cache, so what this wrote must be cleaned to the
/// point of coherency before the guest runs.
///
/// # Errors
///
/// Why the guest is not started.  `ram` may then hold a part of its images: the guest must
/// not run, and the memory must be scrubbed before it is used again.
pub fn prepare(images: &Images<'_>, ram: &mut [u8], work: &mut Work) -> Result<Begin, Refusal> {
    let ram_size = length_of(ram);
    let processors = images.processors;
    let length = device_tree::length(processors, images.command_line, images.console, images.disk)
        .map_err(Refusal::Board)?;
    if digest(images.initramfs).as_ref() != Some(images.initramfs_hash) {
        return Err(Refusal::InitramfsHash);
    }
    let beside = Beside {
        initramfs: length_of(images.initramfs),
        tree: u64::try_from(length).map_err(|_| Refusal::Misplaced)?,
    };
    let pool = if images.disk { POOL_SIZE } else { 0 };
    let base = RAM_BASE.raw().saturating_add(pool);
    let rest = usize::try_from(pool)
        .ok()
        .and_then(|pool| ram.get_mut(pool..))
        .ok_or(Refusal::Misplaced)?;
    let loaded = load(
        images.kernel,
        images.kernel_hash,
        Ipa::new(base),
        rest,
        beside,
        work,
    )
    .map_err(Refusal::Kernel)?;
    let Layout {
        kernel,
        initramfs,
        tree,
    } = loaded.layout;
    room(ram, initramfs, images.initramfs.len())?.copy_from_slice(images.initramfs);
    let end = initramfs
        .raw()
        .checked_add(beside.initramfs)
        .ok_or(Refusal::Misplaced)?;
    let guest = Guest {
        processors,
        ram_size,
        initramfs: initramfs..Ipa::new(end),
        command_line: images.command_line,
        console: images.console,
        disk: images.disk,
    };
    device_tree::write(&guest, room(ram, tree, length)?).map_err(Refusal::Board)?;
    Ok(Begin {
        entry: kernel,
        tree,
    })
}

/// The `length` bytes of the guest's RAM at an address.
fn room(ram: &mut [u8], address: Ipa, length: usize) -> Result<&mut [u8], Refusal> {
    address
        .raw()
        .checked_sub(RAM_BASE.raw())
        .and_then(|offset| usize::try_from(offset).ok())
        .and_then(|offset| ram.get_mut(offset..)?.get_mut(..length))
        .ok_or(Refusal::Misplaced)
}

/// The length of some bytes.  A length fits in 64 bits on every target Rust has.
fn length_of(bytes: &[u8]) -> u64 {
    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
}
