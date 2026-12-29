// SPDX-License-Identifier: MIT
//! Rust face of the proved core that writes a guest's device tree,
//! `Odo.Core.DeviceTree`.
//!
//! A guest learns what its board has from this tree alone.  [`write`] asks the
//! core for each word in turn.  `Odo.Refinement.DeviceTree.words_eq` proves the
//! words to be those of the tree `Odo.Spec.Board` gives the guest, and
//! `read_words` that a reader of the format finds that tree in them, and the memory that it
//! reserves.

#![no_std]
#![deny(clippy::arithmetic_side_effects)]

use core::ops::Range;

use odo_types::Ipa;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// No tree is longer than this, in bytes (`length_eq`).
pub const LONGEST: usize = 6636;

/// Where a guest's RAM begins.
pub const RAM_BASE: Ipa = Ipa::new(0x4000_0000);

/// The size of the disk's own pool, the RAM that the guest's driver shares with what serves the
/// disk.  It begins at [`RAM_BASE`].
pub const POOL_SIZE: u64 = 0x80_0000;

/// Where the network device's own pool begins, also in a guest without a disk.
pub const NETWORK_POOL: Ipa = Ipa::new(0x4080_0000);

/// Its size.
pub const NETWORK_POOL_SIZE: u64 = 0x20_0000;

/// Where the console's own pool begins, also in a guest without the other two.
pub const TERMINAL_POOL: Ipa = Ipa::new(0x40a0_0000);

/// Its size.
pub const TERMINAL_POOL_SIZE: u64 = 0x20_0000;

/// Where the pool for random numbers begins, also in a guest without the others.
pub const ENTROPY_POOL: Ipa = Ipa::new(0x40c0_0000);

/// Its size.
pub const ENTROPY_POOL_SIZE: u64 = 0x20_0000;

/// Where the sockets' pool begins, also in a guest without the others.
pub const SOCKET_POOL: Ipa = Ipa::new(0x40e0_0000);

/// Its size.
pub const SOCKET_POOL_SIZE: u64 = 0x20_0000;

/// Where the pool for the variables of the guest's firmware begins in a guest without a common
/// pool.  In one with it, it begins at [`RAM_BASE`].
pub const VARIABLES_POOL: Ipa = Ipa::new(0x4100_0000);

/// Its size.
pub const VARIABLES_POOL_SIZE: u64 = 0x20_0000;

/// Where the pool of the guest's window begins, also in a guest without the others.
pub const WINDOW_POOL: Ipa = Ipa::new(0x4120_0000);

/// Why a guest's tree is not written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The board has 1 to 8 processors, and an arm64 kernel keeps at most 2047
    /// bytes of command line.
    TooMany,
    /// The command line has a zero, which would end it early.
    ZeroInCommandLine,
    /// The RAM is not whole pages below 2^39, or does not hold the initial file
    /// system beyond the pools; or the window's pool is not whole blocks of 2 MiB up to
    /// 1 GiB; or a guest without a window is to hear; or a common pool is not whole pages up to
    /// 1 GiB, or a guest has one with a window or without a device to use it.
    Memory,
    /// The buffer is shorter than the tree.
    NoRoom,
}

/// What differs between guests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guest<'a> {
    /// How many processors it has.
    pub processors: u64,
    /// The size of its RAM, which begins at [`RAM_BASE`], in bytes.
    pub ram_size: u64,
    /// Where its initial file system is.  Empty if there is none, and in RAM all
    /// the same.
    pub initramfs: Range<Ipa>,
    /// The kernel's command line, without a zero at its end.
    pub command_line: &'a [u8],
    /// Whether it has the development console.
    pub console: bool,
    /// The devices it has.
    pub devices: Devices,
}

/// The virtio devices of a guest.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one device, which a guest has or has not"
)]
pub struct Devices {
    /// Whether it has a disk.
    pub disk: bool,
    /// Whether it has a network device.
    pub network: bool,
    /// Whether it has a console that it is typed to at.
    pub terminal: bool,
    /// Whether it has a source of random numbers.
    pub entropy: bool,
    /// Whether it has sockets to other guests.
    pub socket: bool,
    /// Whether it has a disk for its firmware's variables.
    pub variables: bool,
    /// The size of its window's pool in bytes, or 0 if it has no window.
    pub window: u64,
    /// Whether it hears the keyboard and the pointer.
    pub hears: bool,
    /// The size of the pool that they have in common in bytes, or 0 if each has its own.  It is
    /// for a guest whose kernel knows no pools, and starts with firmware.
    pub common: u64,
}

impl Devices {
    /// The RAM that what serves the disk may reach: where it begins, and its size.
    #[must_use]
    pub const fn disk_pool(self) -> (Ipa, u64) {
        self.common_or(RAM_BASE, POOL_SIZE)
    }

    /// The same for the network device.
    #[must_use]
    pub const fn network_pool(self) -> (Ipa, u64) {
        self.common_or(NETWORK_POOL, NETWORK_POOL_SIZE)
    }

    /// The same for the console.
    #[must_use]
    pub const fn terminal_pool(self) -> (Ipa, u64) {
        self.common_or(TERMINAL_POOL, TERMINAL_POOL_SIZE)
    }

    /// The same for random numbers.
    #[must_use]
    pub const fn entropy_pool(self) -> (Ipa, u64) {
        self.common_or(ENTROPY_POOL, ENTROPY_POOL_SIZE)
    }

    /// The same for sockets.
    #[must_use]
    pub const fn socket_pool(self) -> (Ipa, u64) {
        self.common_or(SOCKET_POOL, SOCKET_POOL_SIZE)
    }

    /// The same for the screen, the keyboard and the pointer.
    #[must_use]
    pub const fn window_pool(self) -> (Ipa, u64) {
        self.common_or(WINDOW_POOL, self.window)
    }

    /// The same for the disk of the firmware's variables, which shares its pool with nothing.
    #[must_use]
    pub const fn variables_pool(self) -> (Ipa, u64) {
        if self.common == 0 {
            (VARIABLES_POOL, VARIABLES_POOL_SIZE)
        } else {
            (RAM_BASE, VARIABLES_POOL_SIZE)
        }
    }

    /// Where a common pool begins: after the pool for variables, if there is one.
    const fn common_start(self) -> Ipa {
        if self.variables {
            Ipa::new(RAM_BASE.raw().saturating_add(VARIABLES_POOL_SIZE))
        } else {
            RAM_BASE
        }
    }

    /// The common pool if there is one, or else a device's own.
    const fn common_or(self, start: Ipa, size: u64) -> (Ipa, u64) {
        if self.common == 0 {
            (start, size)
        } else {
            (self.common_start(), self.common)
        }
    }

    /// Where the pools of these devices end in the guest's RAM.  Without any, that is where
    /// the RAM begins.  For a pool that no guest can have, the answer means nothing.
    #[must_use]
    pub const fn pools_end(self) -> Ipa {
        if self.common != 0 {
            Ipa::new(self.common_start().raw().saturating_add(self.common))
        } else if self.disk
            || self.network
            || self.terminal
            || self.entropy
            || self.socket
            || self.variables
            || self.window != 0
        {
            Ipa::new(WINDOW_POOL.raw().saturating_add(self.window))
        } else {
            RAM_BASE
        }
    }

    /// What a guest has, as the core takes it: a bit for each device.
    fn bits(self, console: bool) -> u64 {
        let devices = [
            console,
            self.disk,
            self.network,
            self.hears,
            self.terminal,
            self.entropy,
            self.socket,
            self.variables,
        ];
        let (bits, _) = devices.iter().fold((0, 1_u64), |(bits, bit), there| {
            (if *there { bits | bit } else { bits }, bit << 1)
        });
        bits
    }
}

/// How long the tree is, in bytes, for a guest with this many processors, this
/// command line, and a console or none, and these devices.  It does not depend on where
/// anything is, so the tree can be given its place before it is written.
///
/// # Errors
///
/// [`Refusal::TooMany`].
pub fn length(
    processors: u64,
    command_line: &[u8],
    console: bool,
    devices: Devices,
) -> Result<usize, Refusal> {
    let text = u64::try_from(command_line.len()).map_err(|_| Refusal::TooMany)?;
    match linked::odo_core_device_tree_length(
        processors,
        text,
        devices.bits(console),
        devices.window,
        devices.common,
    ) {
        0 => Err(Refusal::TooMany),
        length => usize::try_from(length).map_err(|_| Refusal::TooMany),
    }
}

/// Writes a guest's tree at the start of `buffer`, and gives the part it takes.
///
/// # Errors
///
/// Why there is no such guest (`valid_iff`), or [`Refusal::NoRoom`].  The buffer
/// is then as it was.
pub fn write<'b>(guest: &Guest<'_>, buffer: &'b mut [u8]) -> Result<&'b [u8], Refusal> {
    let Guest {
        processors,
        ram_size,
        ref initramfs,
        command_line,
        console,
        devices,
    } = *guest;
    let (start, end) = (initramfs.start.raw(), initramfs.end.raw());
    let has = devices.bits(console);
    let length = length(processors, command_line, console, devices)?;
    if command_line.contains(&0) {
        return Err(Refusal::ZeroInCommandLine);
    }
    if linked::odo_core_device_tree_fits(ram_size, start, end, has, devices.window, devices.common)
        != 1
    {
        return Err(Refusal::Memory);
    }
    let tree = buffer.get_mut(..length).ok_or(Refusal::NoRoom)?;
    let text = u64::try_from(command_line.len()).map_err(|_| Refusal::TooMany)?;
    let (words, _) = tree.as_chunks_mut::<4>();
    for (n, bytes) in (0..).zip(words) {
        let word = linked::odo_core_device_tree_word(
            n,
            processors,
            text,
            ram_size,
            start,
            end,
            has,
            devices.window,
            devices.common,
        );
        *bytes = match u32::try_from(word) {
            Ok(word) => word.to_be_bytes(),
            // Past the 32-bit words, a place in the command line.
            Err(_) => text_word(command_line, word & 0xffff_ffff),
        };
    }
    Ok(tree)
}

/// Word `k` of the command line and the zeros after it.
#[inline]
fn text_word(command_line: &[u8], k: u64) -> [u8; 4] {
    let mut word = [0; 4];
    let part = usize::try_from(k)
        .ok()
        .and_then(|k| command_line.chunks(4).nth(k))
        .unwrap_or(&[]);
    for (to, from) in word.iter_mut().zip(part) {
        *to = *from;
    }
    word
}

#[cfg(test)]
mod tests {
    use super::*;

    const GUEST: Guest<'_> = Guest {
        processors: 2,
        ram_size: 0x1000_0000,
        initramfs: Ipa::new(0x4220_0000)..Ipa::new(0x4232_3456),
        command_line: b"console=hvc0",
        console: true,
        devices: Devices {
            disk: true,
            network: true,
            terminal: true,
            entropy: true,
            socket: true,
            variables: true,
            window: 0x100_0000,
            hears: true,
            common: 0,
        },
    };

    #[test]
    fn a_tree_has_its_header_and_its_length() {
        let mut buffer = [0x55; LONGEST];
        let tree = write(&GUEST, &mut buffer).unwrap();
        assert_eq!(
            Ok(tree.len()),
            length(2, GUEST.command_line, true, GUEST.devices)
        );
        assert_eq!(tree[..4], [0xd0, 0x0d, 0xfe, 0xed]);
        assert_eq!(tree[4..8], u32::try_from(tree.len()).unwrap().to_be_bytes());
        assert!(tree.windows(13).any(|part| part == b"console=hvc0\0"));
        let end = tree.len();
        assert!(buffer[end..].iter().all(|byte| *byte == 0x55));
    }

    #[test]
    fn the_longest_tree_fits_exactly() {
        let guest = Guest {
            processors: 8,
            command_line: &[b'a'; 2047],
            ..GUEST
        };
        let mut buffer = [0; LONGEST];
        assert_eq!(write(&guest, &mut buffer).map(<[u8]>::len), Ok(LONGEST));
        assert_eq!(
            write(&guest, &mut buffer[1..]).map(<[u8]>::len),
            Err(Refusal::NoRoom)
        );
    }

    #[test]
    fn each_refusal_is_named() {
        let refusal = |guest: Guest<'_>| write(&guest, &mut [0; LONGEST]).err();
        for processors in [0, 9, u64::MAX] {
            assert_eq!(
                refusal(Guest {
                    processors,
                    ..GUEST
                }),
                Some(Refusal::TooMany)
            );
        }
        let command_line = &[b'a'; 2048];
        assert_eq!(
            refusal(Guest {
                command_line,
                ..GUEST
            }),
            Some(Refusal::TooMany)
        );
        let command_line = b"quiet\0";
        assert_eq!(
            refusal(Guest {
                command_line,
                ..GUEST
            }),
            Some(Refusal::ZeroInCommandLine)
        );
        let ram_size = 0x220_0000;
        assert_eq!(refusal(Guest { ram_size, ..GUEST }), Some(Refusal::Memory));
        // An initial file system in the pool for variables, which no guest without a
        // device has.
        let initramfs = Ipa::new(0x411f_ffff)..Ipa::new(0x4120_0000);
        let mut guest = Guest { initramfs, ..GUEST };
        assert_eq!(refusal(guest.clone()), Some(Refusal::Memory));
        guest.devices = Devices::default();
        assert_eq!(refusal(guest.clone()), None);
        // A window's pool of no whole blocks, and a guest that would hear without a window.
        for (window, hears) in [(0x10_0000, false), (0x4020_0000, false), (0, true)] {
            guest.devices = Devices {
                window,
                hears,
                ..Devices::default()
            };
            assert_eq!(refusal(guest.clone()), Some(Refusal::Memory));
        }
        // A common pool that ends where the initial file system begins, then one byte more, one a
        // page larger, and one of a guest without a device or with a window.
        let disk = Devices {
            disk: true,
            common: 0xa0_0000,
            ..Devices::default()
        };
        guest.initramfs = Ipa::new(0x40a0_0000)..Ipa::new(0x40a0_0000);
        for (devices, answer) in [
            (disk, None),
            (
                Devices {
                    common: 0xa0_0001,
                    ..disk
                },
                Some(Refusal::Memory),
            ),
            (
                Devices {
                    common: 0xa0_1000,
                    ..disk
                },
                Some(Refusal::Memory),
            ),
            (
                Devices {
                    disk: false,
                    ..disk
                },
                Some(Refusal::Memory),
            ),
            (
                Devices {
                    window: 0x20_0000,
                    ..disk
                },
                Some(Refusal::Memory),
            ),
            // The pool for variables is before the common one.
            (
                Devices {
                    variables: true,
                    ..disk
                },
                Some(Refusal::Memory),
            ),
            (
                Devices {
                    variables: true,
                    common: 0x80_0000,
                    ..disk
                },
                None,
            ),
        ] {
            guest.devices = devices;
            assert_eq!(refusal(guest.clone()), answer);
        }
    }
}
