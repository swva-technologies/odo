// SPDX-License-Identifier: MIT
//! Rust face of the proved core that finds the sectors of a guest's disk in the real one,
//! `Odo.Core.Extent`.
//!
//! A guest's disk is one or more [`Extents`] of a real disk, one after another, as the manifest
//! gives them.  [`Extents::locate`] is `Odo.Spec.Extent.locate`: `clientSector_in_extent` proves that
//! no request of a guest reaches a sector outside its own, `others_keep` that whatever it
//! writes, every other guest reads what it did before, and `readOnly_keeps` that an extent that is
//! only read, which several guests may have, stays what it is.
//!
//! `Odo.Refinement.Extent.search_eq_spec` states the loop here.  `odo-core-image` replays whole
//! disks through this face.

#![no_std]

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// No extent ends after this sector, and no disk has more than so many.  It is also the core's
/// answer for a sector that is only read and was to be written.
const LIMIT: u64 = 1 << 62;

/// The core's answer for the first sector after an extent.
const LATER: u64 = 1 << 63;

/// The extents that a guest's disk is made of, at most `N`.
#[derive(Clone, Copy, Debug)]
pub struct Extents<const N: usize> {
    /// The first sector of each, how many it has and whether it is only read.
    list: [(u64, u64, bool); N],
    length: usize,
    capacity: u64,
}

impl<const N: usize> Extents<N> {
    /// No sectors yet.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            list: [(0, 0, false); N],
            length: 0,
            capacity: 0,
        }
    }

    /// Puts an extent after those that are there, which may be only read.  `None` if there is no room for it, or if it or
    /// the disk would be longer than any is.
    #[must_use]
    pub fn add(&mut self, first: u64, count: u64, read_only: bool) -> Option<()> {
        let within = |end: &u64| *end <= LIMIT;
        first.checked_add(count).filter(within)?;
        let capacity = self.capacity.checked_add(count).filter(within)?;
        *self.list.get_mut(self.length)? = (first, count, read_only);
        self.length = self.length.checked_add(1)?;
        self.capacity = capacity;
        Some(())
    }

    /// How many sectors the guest's disk has.
    #[must_use]
    pub const fn capacity(&self) -> u64 {
        self.capacity
    }

    /// The sector of the real disk that is this one of the guest's, or `None` if the guest's disk
    /// ends before it.
    #[must_use]
    pub fn locate(&self, sector: u64) -> Option<u64> {
        self.search(sector, 0)
    }

    /// The same for a sector that is to be written, and `None` too if it is only read.
    #[must_use]
    pub fn locate_to_write(&self, sector: u64) -> Option<u64> {
        self.search(sector, 1)
    }

    /// The loop of `Odo.Refinement.Extent.search`.
    fn search(&self, sector: u64, write: u64) -> Option<u64> {
        if sector >= self.capacity {
            return None;
        }
        let mut left = sector;
        for (first, count, read_only) in self.list.iter().take(self.length) {
            let word =
                linked::odo_core_extent_place(left, *first, *count, u64::from(*read_only), write);
            match word.checked_sub(LATER) {
                None => return (word < LIMIT).then_some(word),
                Some(rest) => left = rest,
            }
        }
        None
    }
}

impl<const N: usize> Default for Extents<N> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_disk_is_its_extents_one_after_another() {
        let mut disk = Extents::<2>::new();
        assert_eq!(disk.locate(0), None);
        assert_eq!(disk.add(500, 10, false), Some(()));
        assert_eq!(disk.add(20, 5, true), Some(()));
        assert_eq!(disk.add(0, 1, false), None);
        assert_eq!(disk.capacity(), 15);
        let found = [0, 9, 10, 14, 15, u64::MAX].map(|sector| disk.locate(sector));
        assert_eq!(
            found,
            [Some(500), Some(509), Some(20), Some(24), None, None]
        );
        let to_write = [0, 9, 10, 14, 15].map(|sector| disk.locate_to_write(sector));
        assert_eq!(to_write, [Some(500), Some(509), None, None, None]);
    }

    #[test]
    fn an_extent_past_every_disk_is_not_taken() {
        let mut disk = Extents::<3>::new();
        assert_eq!(disk.add(u64::MAX, 2, false), None);
        assert_eq!(disk.add(LIMIT, 1, false), None);
        assert_eq!(disk.add(0, LIMIT, false), Some(()));
        assert_eq!(disk.add(0, 1, false), None);
        assert_eq!(disk.locate(LIMIT - 1), Some(LIMIT - 1));
    }
}
