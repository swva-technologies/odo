// SPDX-License-Identifier: MIT
//! What a manifest says of disks, `Odo.Spec.Manifest` and `Odo.Spec.Extent.ofManifest`.

use crate::{answer, linked, Manifest, Refusal, Table};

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
    /// The parts that this machine's disk is made of, one after another.  They are all of one
    /// disk, and no sector of it is in two parts, whosever they are, unless nothing
    /// is written there.
    pub fn parts(&self, machine: u64) -> impl Iterator<Item = Part> + '_ {
        let rows = (0..self.rows(Table::Extents)).filter_map(|row| self.row(Table::Extents, row));
        rows.filter(move |[owner, ..]: &[u64; 6]| *owner == machine)
            .map(|[_, disk, first, count, access, changes]| Part {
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
            |_, [machine, disk, first, count, access, changes]| {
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
                    access,
                    changes,
                    sectors,
                    self.label(server),
                    label,
                )
            },
        )?;
        for a in 0..extents {
            let [machine, disk, first, count, access, changes] =
                self.row(Table::Extents, a).ok_or(Refusal::Layout)?;
            for b in a.saturating_add(1)..extents {
                let [owner, of, from, length, right, elsewhere] =
                    self.row(Table::Extents, b).ok_or(Refusal::Layout)?;
                answer(linked::odo_core_manifest_separate(
                    machine, disk, first, count, access, changes, owner, of, from, length, right,
                    elsewhere,
                ))?;
            }
        }
        for machine in 0..machines {
            let [_, _, _, _, flags] = self.row(Table::Machines, machine).ok_or(Refusal::Layout)?;
            let parts = self.parts(machine).fold(0_u64, |n, _| n.saturating_add(1));
            answer(linked::odo_core_manifest_stored(flags, parts))?;
        }
        Ok(())
    }
}
