// SPDX-License-Identifier: MIT
//! Puts a guest's images in its RAM.

use odo_core_device_tree::{self as device_tree, Guest, RAM_BASE};
use odo_core_kernel_image::Layout;
use odo_core_sha256::{digest, Digest};
use odo_kernel_loader::{load, Beside, Work};
use odo_types::Ipa;

use crate::board::Board;

/// A file, and the hash that the manifest says it must have.
#[derive(Clone, Copy, Debug)]
pub struct File<'a> {
    /// What it holds.
    pub content: &'a [u8],
    /// Its hash.
    pub hash: Digest,
}

impl File<'_> {
    /// Whether it has its hash.  One that is not there has nothing to have.
    fn is_right(file: Option<&Self>) -> bool {
        file.is_none_or(|file| digest(file.content) == Some(file.hash))
    }
}

/// What a guest is started from.
#[derive(Clone, Copy, Debug)]
pub struct Images<'a> {
    /// The kernel: an arm64 `Image`, or one in a gzip member.
    pub kernel: File<'a>,
    /// The initial file system, if there is one.
    pub initramfs: Option<File<'a>>,
    /// The kernel's command line, if there is one, without a zero at its end.
    pub command_line: Option<File<'a>>,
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
    /// The command line does not have its hash.
    CommandLineHash,
    /// The RAM is not as large as the board says.
    Ram,
    /// The guest's board cannot be described.
    Board(device_tree::Refusal),
    /// An image does not lie in RAM.  The cores' theorems say that this does not happen.
    Misplaced,
}

/// Puts the images and the description of the board in `ram`, all of the guest's RAM.  None of
/// them is in a device's pool.
///
/// The guest's first reads go past the cache, so what this wrote must be cleaned to the
/// point of coherency before the guest runs.
///
/// # Errors
///
/// Why the guest is not started.  `ram` may then hold a part of its images: the guest must
/// not run, and the memory must be scrubbed before it is used again.
pub fn prepare(
    images: &Images<'_>,
    board: &Board,
    ram: &mut [u8],
    work: &mut Work,
) -> Result<Begin, Refusal> {
    let &Board {
        ram: ram_size,
        console,
        devices,
        ..
    } = board;
    if length_of(ram) != ram_size {
        return Err(Refusal::Ram);
    }
    if !File::is_right(images.command_line.as_ref()) {
        return Err(Refusal::CommandLineHash);
    }
    if !File::is_right(images.initramfs.as_ref()) {
        return Err(Refusal::InitramfsHash);
    }
    let [files, command_line] =
        [images.initramfs, images.command_line].map(|file| file.map_or(&[][..], |f| f.content));
    let processors = board.processors.into();
    let length =
        device_tree::length(processors, command_line, console, devices).map_err(Refusal::Board)?;
    let beside = Beside {
        initramfs: length_of(files),
        tree: u64::try_from(length).map_err(|_| Refusal::Misplaced)?,
    };
    let base = devices.pools_end();
    let rest = base
        .raw()
        .checked_sub(RAM_BASE.raw())
        .and_then(|pools| usize::try_from(pools).ok())
        .and_then(|pools| ram.get_mut(pools..))
        .ok_or(Refusal::Misplaced)?;
    let loaded = load(
        images.kernel.content,
        &images.kernel.hash,
        base,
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
    room(ram, initramfs, files.len())?.copy_from_slice(files);
    let end = initramfs
        .raw()
        .checked_add(beside.initramfs)
        .ok_or(Refusal::Misplaced)?;
    let guest = Guest {
        processors,
        ram_size,
        initramfs: initramfs..Ipa::new(end),
        command_line,
        console,
        devices,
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
