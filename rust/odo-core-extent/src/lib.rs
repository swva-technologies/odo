// SPDX-License-Identifier: MIT
//! Rust face of the proved core that finds the sectors of a guest's disk in the real one,
//! `Odo.Core.Extent`.
//!
//! A guest's disk is one or more [`Extents`] of a real disk, one after another, as the manifest
//! gives them.  [`Extents::locate`] is `Odo.Spec.Extent.locate`: `clientSector_in_extent` proves that
//! no request of a guest reaches a sector outside its own, and `others_keep` that whatever it
//! writes, every other guest reads what it did before.
//!
//! `Odo.Refinement.Extent.search_eq_spec` states the loop here.  `odo-core-image` replays whole
//! disks through this face.

#![no_std]

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// Every extent ends before this sector, and a disk has fewer than so many.
const LIMIT: u64 = 1 << 63;

/// The extents that a guest's disk is made of, at most `N`.
#[derive(Clone, Copy, Debug)]
pub struct Extents<const N: usize> {
    /// The first sector of each and how many it has.
    list: [(u64, u64); N],
    length: usize,
    capacity: u64,
}

impl<const N: usize> Extents<N> {
    /// No sectors yet.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            list: [(0, 0); N],
            length: 0,
            capacity: 0,
        }
    }

    /// Puts an extent after those that are there.  `None` if there is no room for it, or if it or
    /// the disk would be longer than any is.
    #[must_use]
    pub fn add(&mut self, first: u64, count: u64) -> Option<()> {
        let within = |end: &u64| *end <= LIMIT;
        first.checked_add(count).filter(within)?;
        let capacity = self.capacity.checked_add(count).filter(within)?;
        *self.list.get_mut(self.length)? = (first, count);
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
        if sector >= self.capacity {
            return None;
        }
        let mut left = sector;
        for (first, count) in self.list.iter().take(self.length) {
            let word = linked::odo_core_extent_place(left, *first, *count);
            match word.checked_sub(LIMIT) {
                None => return Some(word),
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
        assert_eq!(disk.add(500, 10), Some(()));
        assert_eq!(disk.add(20, 5), Some(()));
        assert_eq!(disk.add(0, 1), None);
        assert_eq!(disk.capacity(), 15);
        let found = [0, 9, 10, 14, 15, u64::MAX].map(|sector| disk.locate(sector));
        assert_eq!(
            found,
            [Some(500), Some(509), Some(20), Some(24), None, None]
        );
    }

    #[test]
    fn an_extent_past_every_disk_is_not_taken() {
        let mut disk = Extents::<3>::new();
        assert_eq!(disk.add(u64::MAX, 2), None);
        assert_eq!(disk.add(LIMIT, 1), None);
        assert_eq!(disk.add(0, LIMIT), Some(()));
        assert_eq!(disk.add(0, 1), None);
        assert_eq!(disk.locate(LIMIT - 1), Some(LIMIT - 1));
    }
}
