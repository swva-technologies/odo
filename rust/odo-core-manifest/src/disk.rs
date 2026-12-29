// SPDX-License-Identifier: MIT
//! What a manifest says of disks, `Odo.Spec.Manifest` and `Odo.Spec.Extent.ofManifest`.

use crate::{answer, linked, Manifest, Refusal, Table};

/// Which of a machine's two disks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disk {
    /// Its own.
    Own,
    /// The one for its firmware's variables.
    Variables,
}

impl Disk {
    /// What an extent of it says that it is for.
    const fn usage(self) -> u64 {
        match self {
            Self::Own => 0,
            Self::Variables => 1,
        }
    }
}

/// Sectors of a disk that a machine has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    /// The row of the disk.
    pub disk: u64,
    /// The first of them.
    pub first: u64,
    /// How many there are.
    pub count: u64,
    /// What the machine may do there, as `Odo.Spec.Manifest.Extent` says.
    pub access: u64,
    /// Where what it writes goes, if that is elsewhere.
    pub changes: u64,
}

impl Manifest<'_> {
    /// The parts that this disk of the machine is made of, one after another.  They are all of one
    /// disk, and no sector of it is in two parts, whosever they are and whatever for, unless nothing
    /// is written there.
    pub fn parts(&self, machine: u64, disk: Disk) -> impl Iterator<Item = Part> + '_ {
        let rows = (0..self.rows(Table::Extents)).filter_map(|row| self.row(Table::Extents, row));
        rows.filter(move |[owner, _, _, _, usage, ..]: &[u64; 7]| {
            *owner == machine && *usage == disk.usage()
        })
        .map(|[_, disk, first, count, _, access, changes]| Part {
            disk,
            first,
            count,
            access,
            changes,
        })
    }

    /// Checks every disk and whose its sectors are.
    pub(crate) fn disks(&self) -> Result<(), Refusal> {
        let [programs, machines, disks, extents] = [
            Table::Programs,
            Table::Machines,
            Table::Disks,
            Table::Extents,
        ]
        .map(|table| self.rows(table));
        self.each(Table::Disks, 0, |_, [server, sectors]| {
            linked::odo_core_manifest_disk(programs, server, sectors)
        })?;
        self.each(
            Table::Extents,
            0,
            |_, [machine, disk, first, count, usage, access, changes]| {
                // A disk that is not there reads as zeros, and is refused.
                let [server, sectors] = self.row(Table::Disks, disk).unwrap_or_default();
                let label = self.label(self.keeper(1, machine));
                linked::odo_core_manifest_extent(
                    machines,
                    disks,
                    machine,
                    disk,
                    first,
                    count,
                    usage,
                    access,
                    changes,
                    sectors,
                    self.label(server),
                    label,
                )
            },
        )?;
        for a in 0..extents {
            let one: [u64; 7] = self.row(Table::Extents, a).ok_or(Refusal::Layout)?;
            let [machine, disk, first, count, usage, access, changes] = one;
            for b in a.saturating_add(1)..extents {
                let two: [u64; 7] = self.row(Table::Extents, b).ok_or(Refusal::Layout)?;
                let [owner, of, from, length, other, right, elsewhere] = two;
                answer(linked::odo_core_manifest_separate(
                    machine, disk, first, count, usage, access, changes, owner, of, from, length,
                    other, right, elsewhere,
                ))?;
            }
        }
        for machine in 0..machines {
            let [_, _, _, _, flags] = self.row(Table::Machines, machine).ok_or(Refusal::Layout)?;
            let [own, variables] = [Disk::Own, Disk::Variables].map(|disk| {
                self.parts(machine, disk)
                    .fold(0_u64, |n, _| n.saturating_add(1))
            });
            answer(linked::odo_core_manifest_stored(flags, own, variables))?;
        }
        Ok(())
    }
}
