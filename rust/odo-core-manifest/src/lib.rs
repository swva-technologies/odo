// SPDX-License-Identifier: MIT
//! Rust face of the proved core that validates the manifest,
//! `Odo.Core.Manifest`.
//!
//! `Odo.Spec.Manifest` states the layout, what makes a manifest well formed and
//! why one is refused.  The core decides, one row at a time; this crate reads
//! the words and runs the loops of `Odo.Refinement.Manifest.validate`, in the
//! same order.  By `validate_iff_wellFormed`, those loops accept exactly the
//! well-formed manifests.  [`Manifest::plan`] is what an accepted one says of a machine.

#![no_std]

mod disk;
mod plan;
mod refusal;

pub use disk::{Disk, Part};
pub use plan::{Image, Memory, Plan};
pub use refusal::Refusal;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// A table of the manifest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    /// Domains: label, reach.
    Domains,
    /// Images: bundle item, four words of SHA-256.
    Images,
    /// Programs: domain, image, core, priority, budget, period.
    Programs,
    /// Machines: monitor, image, initial file system, command line, flags,
    /// network address.  The two after the image name one from 1 on.
    Machines,
    /// Virtual CPUs: machine, core, priority, budget, period.
    Vcpus,
    /// Regions: base, length, use, guest, owner.
    Regions,
    /// Shares: region, program, write.
    Shares,
    /// Interrupts: number, guest, owner.
    Interrupts,
    /// Channels: from, to, signal.
    Channels,
    /// The desktop, at most one: screen, input.
    Desktops,
    /// Windows: machine, pictures, two words of name, color, width, height,
    /// slots, hears.
    Windows,
    /// Disks: server, sectors.
    Disks,
    /// Extents: machine, disk, first, count, use, access, changes.
    Extents,
}

/// Every table, in the manifest's order.
const TABLES: [Table; 13] = [
    Table::Domains,
    Table::Images,
    Table::Programs,
    Table::Machines,
    Table::Vcpus,
    Table::Regions,
    Table::Shares,
    Table::Interrupts,
    Table::Channels,
    Table::Desktops,
    Table::Windows,
    Table::Disks,
    Table::Extents,
];

/// Where a table starts, in words, and how many rows it has.
#[derive(Clone, Copy, Debug, Default)]
struct Place {
    start: u64,
    rows: u64,
}

/// A well-formed manifest.
#[derive(Clone, Copy, Debug)]
pub struct Manifest<'a> {
    memory: &'a [u8],
    places: [Place; 13],
}

impl<'a> Manifest<'a> {
    /// Accepts the manifest that `memory` holds, all of it.
    ///
    /// # Errors
    ///
    /// The first reason `Odo.Spec.Manifest` has to refuse it.
    pub fn new(memory: &'a [u8]) -> Result<Self, Refusal> {
        let manifest = Self::laid_out(memory)?;
        manifest.check()?;
        Ok(manifest)
    }

    /// The number of rows in a table.
    #[must_use]
    pub fn rows(&self, table: Table) -> u64 {
        self.place(table).rows
    }

    /// The first `N` words of a row, if it is there and has as many.
    #[must_use]
    pub fn row<const N: usize>(&self, table: Table, row: u64) -> Option<[u64; N]> {
        let place = self.place(table);
        if row >= place.rows || N > width(table) {
            return None;
        }
        let offset = usize::try_from(row).ok()?.checked_mul(width(table))?;
        let first = usize::try_from(place.start).ok()?.checked_add(offset)?;
        let mut words = [0; N];
        for (i, out) in words.iter_mut().enumerate() {
            *out = word(self.memory, first.checked_add(i)?)?;
        }
        Some(words)
    }

    /// Finds the tables.
    fn laid_out(memory: &'a [u8]) -> Result<Self, Refusal> {
        if !memory.len().is_multiple_of(8) {
            return Err(Refusal::Layout);
        }
        let length = u64::try_from(memory.len() / 8).map_err(|_| Refusal::Layout)?;
        let header = |i| word(memory, i).ok_or(Refusal::Layout);
        let mut start = answer(linked::odo_core_manifest_begin(header(0)?, length))?;
        let mut places = [Place::default(); 13];
        for (place, (table, i)) in places.iter_mut().zip((0..).zip(1..)) {
            let rows = header(i)?;
            *place = Place { start, rows };
            start = answer(linked::odo_core_manifest_table(table, start, rows, length))?;
        }
        Ok(Self { memory, places })
    }

    /// Checks every row of every table.
    fn check(&self) -> Result<(), Refusal> {
        let [domains, images, programs, machines, _, regions, ..] = TABLES.map(|t| self.rows(t));
        self.each(Table::Domains, 0, |_, [label, reach]| {
            linked::odo_core_manifest_domain(domains, label, reach)
        })?;
        for a in 0..domains {
            let [label, reach] = self.row(Table::Domains, a).ok_or(Refusal::Layout)?;
            for b in 0..domains {
                let [other] = self.row(Table::Domains, b).ok_or(Refusal::Layout)?;
                answer(linked::odo_core_manifest_flow(label, reach, b, other))?;
            }
        }
        self.each(Table::Images, 0, |lowest, [item]| {
            linked::odo_core_manifest_image(lowest, item)
        })?;
        let used = self.each(Table::Programs, 0, |used, [d, i, c, p, budget, period]| {
            linked::odo_core_manifest_program(used, domains, images, d, i, c, p, budget, period)
        })?;
        self.each(
            Table::Machines,
            0,
            |lowest, [m, image, initramfs, line, flags, address]| {
                linked::odo_core_manifest_machine(
                    lowest, programs, images, m, image, initramfs, line, flags, address,
                )
            },
        )?;
        self.each(Table::Vcpus, used, |used, [m, c, p, budget, period]| {
            linked::odo_core_manifest_vcpu(used, machines, m, c, p, budget, period)
        })?;
        self.each(
            Table::Regions,
            0,
            |lowest, [base, length, usage, guest, owner]| {
                linked::odo_core_manifest_region(
                    lowest, programs, machines, base, length, usage, guest, owner,
                )
            },
        )?;
        self.each(Table::Shares, 0, |lowest, [region, program, write]| {
            // A region that is not there reads as zeros, and is refused.
            let [_, _, usage, guest, owner] = self.row(Table::Regions, region).unwrap_or_default();
            let flags = if guest == 1 {
                self.row(Table::Machines, owner)
                    .map_or(0, |[_, _, _, _, flags]| flags)
            } else {
                0
            };
            let owner_label = self.label(self.keeper(guest, owner));
            linked::odo_core_manifest_share(
                lowest,
                programs,
                regions,
                region,
                program,
                write,
                usage,
                guest,
                flags,
                owner_label,
                self.label(program),
            )
        })?;
        self.each(Table::Interrupts, 0, |lowest, [number, guest, owner]| {
            linked::odo_core_manifest_interrupt(lowest, programs, machines, number, guest, owner)
        })?;
        self.each(Table::Channels, 0, |lowest, [source, target, signal]| {
            let labels = [source, target].map(|p| self.label(p));
            linked::odo_core_manifest_channel(
                lowest, programs, source, target, signal, labels[0], labels[1],
            )
        })?;
        self.desktop(programs, machines, regions)?;
        self.guests()?;
        self.disks()
    }

    /// Checks the desktop and every window.
    fn desktop(&self, programs: u64, machines: u64, regions: u64) -> Result<(), Refusal> {
        self.each(Table::Desktops, 0, |_, [screen, input]| {
            linked::odo_core_manifest_desktop(programs, screen, input)
        })?;
        let desktops = self.rows(Table::Desktops);
        let desk: [u64; 2] = self.row(Table::Desktops, 0).unwrap_or_default();
        let [screen, input] = desk.map(|p| self.label(p));
        self.each(
            Table::Windows,
            0,
            |lowest, [machine, _, name0, name1, color, _, _, _, hears]| {
                let label = self.label(self.keeper(1, machine));
                linked::odo_core_manifest_window(
                    lowest, machines, desktops, machine, name0, name1, color, hears, label, screen,
                    input,
                )
            },
        )?;
        self.each(
            Table::Windows,
            0,
            |_, [machine, region, _, _, _, width, height, slots]| {
                // A region that is not there reads as zeros, and is refused.
                let [_, length, usage, guest, owner] =
                    self.row(Table::Regions, region).unwrap_or_default();
                let home = self.domain(self.keeper(1, machine));
                linked::odo_core_manifest_pictures(
                    regions,
                    region,
                    width,
                    height,
                    slots,
                    usage,
                    guest,
                    length,
                    self.domain(owner),
                    home,
                )
            },
        )?;
        let windows = self.rows(Table::Windows);
        for a in 0..windows {
            let [_, r, m, n, c] = self.row(Table::Windows, a).ok_or(Refusal::Layout)?;
            for b in a.saturating_add(1)..windows {
                let [_, r1, m1, n1, c1] = self.row(Table::Windows, b).ok_or(Refusal::Layout)?;
                answer(linked::odo_core_manifest_alike(m, n, c, r, m1, n1, c1, r1))?;
            }
        }
        Ok(())
    }

    /// Runs a step over a table's rows, each with what the one before it left.
    fn each<const N: usize>(
        &self,
        table: Table,
        first: u64,
        step: impl Fn(u64, [u64; N]) -> u64,
    ) -> Result<u64, Refusal> {
        (0..self.rows(table)).try_fold(first, |left, row| {
            answer(step(left, self.row(table, row).ok_or(Refusal::Layout)?))
        })
    }

    /// `Odo.Spec.Manifest.Manifest.labelOf`.
    fn label(&self, program: u64) -> u64 {
        self.row(Table::Programs, program)
            .and_then(|[domain]| self.row(Table::Domains, domain))
            .map_or(0, |[label]| label)
    }

    /// `Odo.Spec.Manifest.Manifest.domainOf`.
    fn domain(&self, program: u64) -> u64 {
        self.row(Table::Programs, program)
            .map_or(0, |[domain]| domain)
    }

    /// `Odo.Spec.Manifest.Manifest.keeper`.
    fn keeper(&self, guest: u64, owner: u64) -> u64 {
        if guest == 1 {
            self.row(Table::Machines, owner)
                .map_or(0, |[monitor]| monitor)
        } else {
            owner
        }
    }

    fn place(&self, table: Table) -> Place {
        let [domains, images, programs, machines, vcpus, regions, shares, interrupts, channels, desktops, windows, disks, extents] =
            self.places;
        match table {
            Table::Domains => domains,
            Table::Images => images,
            Table::Programs => programs,
            Table::Machines => machines,
            Table::Vcpus => vcpus,
            Table::Regions => regions,
            Table::Shares => shares,
            Table::Interrupts => interrupts,
            Table::Channels => channels,
            Table::Desktops => desktops,
            Table::Windows => windows,
            Table::Disks => disks,
            Table::Extents => extents,
        }
    }
}

/// The words of a table's row.
const fn width(table: Table) -> usize {
    match table {
        Table::Domains | Table::Desktops | Table::Disks => 2,
        Table::Images | Table::Vcpus | Table::Regions => 5,
        Table::Programs | Table::Machines => 6,
        Table::Extents => 7,
        Table::Windows => 9,
        Table::Shares | Table::Interrupts | Table::Channels => 3,
    }
}

/// Reads the core's answer: what it leaves to the next row, or a refusal.
fn answer(word: u64) -> Result<u64, Refusal> {
    match word.checked_sub(1 << 63) {
        None => Ok(word),
        Some(code) => Err(Refusal::from_code(code)),
    }
}

/// Word `i` of the manifest.
fn word(memory: &[u8], i: usize) -> Option<u64> {
    let bytes = memory.get(i.checked_mul(8)?..)?.first_chunk()?;
    Some(u64::from_le_bytes(*bytes))
}
