// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that validates the manifest,
//! `Odo.Core.Manifest`.
//!
//! `Odo.Spec.Manifest` states the layout, what makes a manifest well formed and
//! why one is refused.  The core decides, one row at a time; this crate reads
//! the words and runs the loops of `Odo.Refinement.Manifest.validate`, in the
//! same order.  By `validate_iff_wellFormed`, those loops accept exactly the
//! well-formed manifests.

#![no_std]

mod refusal;

pub use refusal::Refusal;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's functions on plain words, for the replay of the specification's
/// vectors.
pub mod words {
    pub use super::linked::{
        odo_core_manifest_begin as begin, odo_core_manifest_channel as channel,
        odo_core_manifest_domain as domain, odo_core_manifest_flow as flow,
        odo_core_manifest_image as image, odo_core_manifest_interrupt as interrupt,
        odo_core_manifest_machine as machine, odo_core_manifest_program as program,
        odo_core_manifest_region as region, odo_core_manifest_share as share,
        odo_core_manifest_table as table, odo_core_manifest_vcpu as vcpu,
    };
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
    /// Machines: monitor, image, flags.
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
}

/// Every table, in the manifest's order.
const TABLES: [Table; 9] = [
    Table::Domains,
    Table::Images,
    Table::Programs,
    Table::Machines,
    Table::Vcpus,
    Table::Regions,
    Table::Shares,
    Table::Interrupts,
    Table::Channels,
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
    places: [Place; 9],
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
        let mut start = answer(words::begin(header(0)?, length))?;
        let mut places = [Place::default(); 9];
        for (place, (table, i)) in places.iter_mut().zip((0..).zip(1..)) {
            let rows = header(i)?;
            *place = Place { start, rows };
            start = answer(words::table(table, start, rows, length))?;
        }
        Ok(Self { memory, places })
    }

    /// Checks every row of every table.
    fn check(&self) -> Result<(), Refusal> {
        let [domains, images, programs, machines, _, regions, ..] = TABLES.map(|t| self.rows(t));
        self.each(Table::Domains, 0, |_, [label, reach]| {
            words::domain(domains, label, reach)
        })?;
        for a in 0..domains {
            let [label, reach] = self.row(Table::Domains, a).ok_or(Refusal::Layout)?;
            for b in 0..domains {
                let [other] = self.row(Table::Domains, b).ok_or(Refusal::Layout)?;
                answer(words::flow(label, reach, b, other))?;
            }
        }
        self.each(Table::Images, 0, |lowest, [item]| {
            words::image(lowest, item)
        })?;
        let used = self.each(Table::Programs, 0, |used, [d, i, c, p, budget, period]| {
            words::program(used, domains, images, d, i, c, p, budget, period)
        })?;
        self.each(Table::Machines, 0, |lowest, [monitor, image, flags]| {
            words::machine(lowest, programs, images, monitor, image, flags)
        })?;
        self.each(Table::Vcpus, used, |used, [m, c, p, budget, period]| {
            words::vcpu(used, machines, m, c, p, budget, period)
        })?;
        self.each(
            Table::Regions,
            0,
            |lowest, [base, length, usage, guest, owner]| {
                words::region(
                    lowest, programs, machines, base, length, usage, guest, owner,
                )
            },
        )?;
        self.each(Table::Shares, 0, |lowest, [region, program, write]| {
            // A region that is not there reads as zeros, and is refused.
            let [_, _, usage, guest, owner] = self.row(Table::Regions, region).unwrap_or_default();
            let flags = if guest == 1 {
                self.row(Table::Machines, owner)
                    .map_or(0, |[_, _, flags]| flags)
            } else {
                0
            };
            let owner_label = self.label(self.keeper(guest, owner));
            words::share(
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
            words::interrupt(lowest, programs, machines, number, guest, owner)
        })?;
        self.each(Table::Channels, 0, |lowest, [source, target, signal]| {
            let labels = [source, target].map(|p| self.label(p));
            words::channel(
                lowest, programs, source, target, signal, labels[0], labels[1],
            )
        })?;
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
        let [domains, images, programs, machines, vcpus, regions, shares, interrupts, channels] =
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
        }
    }
}

/// The words of a table's row.
const fn width(table: Table) -> usize {
    match table {
        Table::Domains => 2,
        Table::Images | Table::Vcpus | Table::Regions => 5,
        Table::Programs => 6,
        Table::Machines | Table::Shares | Table::Interrupts | Table::Channels => 3,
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
