// SPDX-License-Identifier: MIT
//! What a manifest says of one machine, `Odo.Spec.GuestPlan`.  The replay of the
//! specification's manifests compares every field.

use crate::{answer, linked, Manifest, Refusal, Table};

/// An image that a machine starts from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Image {
    /// Its position in the boot bundle.
    pub item: u64,
    /// The SHA-256 that it must have, as `lean-sha256` gives it.
    pub hash: [u64; 4],
}

/// What a machine is started from and what its guest is to find.
#[allow(
    clippy::struct_excessive_bools,
    reason = "each says whether the machine has one thing, as a flag of its row does"
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The kernel.
    pub kernel: Image,
    /// The initial file system, if it has one.
    pub initramfs: Option<Image>,
    /// The kernel's command line, if it has one.
    pub command_line: Option<Image>,
    /// How many virtual CPUs it has: 1 to 4.
    pub processors: u64,
    /// The size of its RAM in bytes.
    pub ram: u64,
    /// Whether it has the development console.
    pub console: bool,
    /// Whether it ends when it accesses an address where nothing is.
    pub ends: bool,
    /// Whether it has a disk.
    pub disk: bool,
    /// Whether it has a console that it is typed to at.
    pub terminal: bool,
    /// Whether it has a source of random numbers.
    pub entropy: bool,
    /// Whether it has sockets to other machines.
    pub sockets: bool,
    /// Whether it is started again when it ends by itself, unless it switched itself off.
    pub restarts: bool,
    /// The address of its network device, the first byte on the wire lowest, or 0 if it has
    /// none.
    pub address: u64,
    /// The size of its window's pool in bytes, or 0 if it has no window.
    pub window: u64,
    /// Whether it hears the keyboard and the pointer.
    pub hears: bool,
    /// The size of the pool that its devices have in common in bytes, or 0 if each has its own.
    pub common: u64,
    /// Whether it has a disk for its firmware's variables.
    pub variables: bool,
}

/// A region of a machine's RAM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory {
    /// How far it is from where the guest's RAM begins.
    pub offset: u64,
    /// Its physical address.
    pub base: u64,
    /// Its length in bytes.
    pub length: u64,
    /// Whether others may share it: it is a device's pool.
    pub shareable: bool,
}

/// Where the pool of a window begins in RAM.
const WINDOW_POOL: u64 = 0x120_0000;

/// Where the pool that a machine's devices have in common begins, after one for variables.
const COMMON_POOL: u64 = 0x20_0000;

/// What the validator asks of a machine beside its RAM.
struct Shape {
    flags: u64,
    address: u64,
    /// The length of the region for its window's pictures, or 0 if it has no window.
    pictures: u64,
}

impl Manifest<'_> {
    /// What this machine is started from, and what its guest is to find.  `None` if there is no
    /// such machine.
    #[must_use]
    pub fn plan(&self, machine: u64) -> Option<Plan> {
        let [_, kernel, initramfs, command_line, flags, address] =
            self.row(Table::Machines, machine)?;
        let named = |field: u64| self.image(field.checked_sub(1)?);
        let (mut window, mut common) = (0, 0);
        let variables = flags & 1024 != 0;
        let common_place = if variables { COMMON_POOL } else { 0 };
        let ram = self.memory(machine, |part| {
            if part.offset == WINDOW_POOL && part.shareable {
                window = part.length;
            }
            if part.offset == common_place && flags & 32 != 0 {
                common = part.length;
            }
        })?;
        Some(Plan {
            kernel: self.image(kernel)?,
            initramfs: named(initramfs),
            command_line: named(command_line),
            processors: self.processors(machine).ok()?,
            ram,
            console: flags & 4 != 0,
            ends: flags & 8 != 0,
            disk: flags & 16 != 0,
            terminal: flags & 64 != 0,
            entropy: flags & 128 != 0,
            sockets: flags & 256 != 0,
            restarts: flags & 512 != 0,
            address,
            window,
            hears: self.window(machine).is_some_and(|[.., hears]| hears == 1),
            common,
            variables,
        })
    }

    /// Shows the regions of this machine's RAM in their order, and gives its size.  `None` if
    /// there is no such machine.
    pub fn memory(&self, machine: u64, mut show: impl FnMut(Memory)) -> Option<u64> {
        let shape = self.shape(machine)?;
        self.pieces(machine, &shape, &mut show).ok()
    }

    /// The row of this machine's window.
    #[must_use]
    pub fn window(&self, machine: u64) -> Option<[u64; 9]> {
        (0..self.rows(Table::Windows))
            .filter_map(|row| self.row(Table::Windows, row))
            .find(|[owner, ..]: &[u64; 9]| *owner == machine)
    }

    /// Where this machine's frames may go, by `Odo.Spec.Switch.ofManifest`: bit `j` is for the
    /// `j`-th of the machines that have a network device.
    #[must_use]
    pub fn flows(&self, machine: u64) -> u64 {
        let domain = |machine| self.domain(self.keeper(1, machine));
        let reach = self
            .row(Table::Domains, domain(machine))
            .map_or(0, |[_, reach]| reach);
        let networked = (0..self.rows(Table::Machines)).filter(|other| {
            self.row(Table::Machines, *other)
                .is_some_and(|[.., address]: [u64; 6]| address != 0)
        });
        // There are at most 32 machines, and as many domains.
        (0..64_u32)
            .zip(networked)
            .filter(|(_, other)| reach.checked_shr(low(domain(*other))).unwrap_or(0) & 1 == 1)
            .fold(0, |flows, (port, _)| flows | 1 << port)
    }

    /// Which machines this one's sockets reach, by `Odo.Spec.Socket.reachOf`: bit `j` is for
    /// machine `j`.  They both have sockets, and information may flow both ways.
    #[must_use]
    pub fn peers(&self, machine: u64) -> u64 {
        let domain = |machine| self.domain(self.keeper(1, machine));
        let flows = |from: u64, to: u64| {
            self.row(Table::Domains, domain(from))
                .and_then(|[_, reach]: [u64; 2]| reach.checked_shr(low(domain(to))))
                .is_some_and(|reach| reach & 1 == 1)
        };
        let has = |machine| {
            self.row(Table::Machines, machine)
                .is_some_and(|[_, _, _, _, flags, _]: [u64; 6]| flags & 256 != 0)
        };
        // There are at most 32 machines.
        (0..64_u32)
            .zip(0..self.rows(Table::Machines))
            .filter(|(_, other)| *other != machine && has(machine) && has(*other))
            .filter(|(_, other)| flows(machine, *other) && flows(*other, machine))
            .fold(0, |peers, (place, _)| peers | 1 << place)
    }

    /// Checks that every machine has an address of its own, and its virtual CPUs and its RAM as
    /// its guest is to find them.
    pub(crate) fn guests(&self) -> Result<(), Refusal> {
        let machines = self.rows(Table::Machines);
        let address = |machine| {
            self.row(Table::Machines, machine)
                .map(|[.., address]: [u64; 6]| address)
                .ok_or(Refusal::Layout)
        };
        for a in 0..machines {
            for b in a.saturating_add(1)..machines {
                answer(linked::odo_core_manifest_apart(address(a)?, address(b)?))?;
            }
        }
        for machine in 0..machines {
            let count = self.processors(machine)?;
            answer(linked::odo_core_manifest_processors(count))?;
            let shape = self.shape(machine).ok_or(Refusal::Layout)?;
            let size = self.pieces(machine, &shape, &mut |_| {})?;
            let Shape {
                flags,
                address,
                pictures,
            } = shape;
            answer(linked::odo_core_manifest_enough(
                size, flags, address, pictures,
            ))?;
        }
        Ok(())
    }

    /// The virtual CPUs of a machine, unless they are too many.
    fn processors(&self, machine: u64) -> Result<u64, Refusal> {
        self.each(Table::Vcpus, 0, |count, [owner]| {
            linked::odo_core_manifest_tally(count, machine, owner)
        })
    }

    /// Puts a machine's RAM together, and shows each region of it.
    fn pieces(
        &self,
        machine: u64,
        shape: &Shape,
        show: &mut impl FnMut(Memory),
    ) -> Result<u64, Refusal> {
        let mut offset = 0;
        for row in 0..self.rows(Table::Regions) {
            let [base, length, usage, guest, owner] =
                self.row(Table::Regions, row).ok_or(Refusal::Layout)?;
            let end = answer(linked::odo_core_manifest_piece(
                offset,
                machine,
                shape.flags,
                shape.address,
                shape.pictures,
                length,
                usage,
                guest,
                owner,
            ))?;
            // No region is empty, so only one that is not of this RAM leaves the end as it was.
            if end != offset {
                show(Memory {
                    offset,
                    base,
                    length,
                    shareable: usage == 1,
                });
            }
            offset = end;
        }
        Ok(offset)
    }

    /// `Odo.Spec.Manifest.Manifest.picturesOf` a machine, with its flags and its address.
    fn shape(&self, machine: u64) -> Option<Shape> {
        let [_, _, _, _, flags, address] = self.row(Table::Machines, machine)?;
        let pictures = self
            .window(machine)
            .and_then(|[_, region, ..]| self.row(Table::Regions, region))
            .map_or(0, |[_, length]| length);
        Some(Shape {
            flags,
            address,
            pictures,
        })
    }

    /// An image by its row.
    fn image(&self, row: u64) -> Option<Image> {
        let [item, a, b, c, d] = self.row(Table::Images, row)?;
        Some(Image {
            item,
            hash: [a, b, c, d],
        })
    }
}

/// A small number as a shift takes it.
fn low(number: u64) -> u32 {
    u32::try_from(number).unwrap_or(u32::MAX)
}
