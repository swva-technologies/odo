// SPDX-License-Identifier: MIT
//! Rust face of the proved core that finds the sectors of a guest's disk in the real one,
//! `Odo.Core.Extent`.
//!
//! A guest's disk is one or more [`Extents`] of a real disk, one after another, as the manifest
//! gives them.  Several guests may start from one extent, a system.  One that is to write there has
//! sectors of its own for what it writes, and [`Changes`] says which those are until it starts
//! again.
//!
//! [`Extents::locate`] is `Odo.Spec.Extent.locate`: `clientSector_in_extent` proves that
//! no request of a guest reaches a sector outside its own, `others_keep` that whatever it
//! does, every other guest reads what it did before, `shared_keeps` that a system stays what it is,
//! and `start_fresh` that every guest that starts finds it as it was.
//!
//! `Odo.Refinement.Extent.search_eq_spec` states the loop here, and `marked_eq_spec` and
//! `mark_eq_spec` what is done with the words of [`Changes`].  `odo-core-image` replays whole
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

/// Sectors of a real disk that follow one another, as a row of the manifest gives them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extent {
    /// The first of them.
    pub first: u64,
    /// How many there are.
    pub count: u64,
    /// What the guest may do there: 0, 1 or 2, as `Odo.Spec.Manifest.Extent` says.
    pub access: u64,
    /// Where what it writes goes, if that is elsewhere.
    pub changes: u64,
}

/// The extents that a guest's disk is made of, at most `N`.
#[derive(Clone, Copy, Debug)]
pub struct Extents<const N: usize> {
    list: [Extent; N],
    length: usize,
    capacity: u64,
    /// One past the last sector of the guest's whose changes go elsewhere.
    changing: u64,
}

impl<const N: usize> Extents<N> {
    /// No sectors yet.
    #[must_use]
    pub const fn new() -> Self {
        const NONE: Extent = Extent {
            first: 0,
            count: 0,
            access: 0,
            changes: 0,
        };
        Self {
            list: [NONE; N],
            length: 0,
            capacity: 0,
            changing: 0,
        }
    }

    /// Puts an extent after those that are there.  `None` if there is no room for it, or if it, its
    /// changes or the disk would be longer than any is.
    #[must_use]
    pub fn add(&mut self, extent: Extent) -> Option<()> {
        let end = |first: u64| first.checked_add(extent.count).filter(|end| *end <= LIMIT);
        end(extent.first)?;
        end(extent.changes)?;
        let capacity = end(self.capacity)?;
        *self.list.get_mut(self.length)? = extent;
        self.length = self.length.checked_add(1)?;
        self.capacity = capacity;
        if extent.access > 1 {
            self.changing = capacity;
        }
        Some(())
    }

    /// How many sectors the guest's disk has.
    #[must_use]
    pub const fn capacity(&self) -> u64 {
        self.capacity
    }

    /// How many words its [`Changes`] need.
    #[must_use]
    pub const fn words(&self) -> u64 {
        self.changing.div_ceil(64)
    }

    /// The sector of the real disk that this one of the guest's is read from after these changes, or
    /// `None` if the guest's disk ends before it.
    #[must_use]
    pub fn locate(&self, sector: u64, changes: &Changes<'_>) -> Option<u64> {
        self.search(sector, 0, changes.marked(sector))
    }

    /// The one that it is written to, or `None` too if it is only read.
    #[must_use]
    pub fn locate_to_write(&self, sector: u64) -> Option<u64> {
        self.search(sector, 1, 0)
    }

    /// The loop of `Odo.Refinement.Extent.search`.
    fn search(&self, sector: u64, write: u64, marked: u64) -> Option<u64> {
        if sector >= self.capacity {
            return None;
        }
        let mut left = sector;
        for extent in self.list.iter().take(self.length) {
            let &Extent {
                first,
                count,
                access,
                changes,
            } = extent;
            let word =
                linked::odo_core_extent_place(left, first, count, access, changes, write, marked);
            match word.checked_sub(LATER) {
                None => return (word < LIMIT).then_some(word),
                Some(rest) => left = rest,
            }
        }
        None
    }
}

/// Which sectors of its disk a guest changed since it started, a bit for each.
///
/// There need be none for a sector whose changes do not go elsewhere: nobody asks about it.
#[derive(Debug)]
pub struct Changes<'a>(&'a mut [u64]);

impl<'a> Changes<'a> {
    /// What these words say.
    #[must_use]
    pub const fn new(words: &'a mut [u64]) -> Self {
        Self(words)
    }

    /// The guest starts, and has changed nothing.
    pub fn forget(&mut self) {
        self.0.fill(0);
    }

    /// Whether there is a bit for each sector of these that needs one.
    #[must_use]
    pub fn suffice<const N: usize>(&self, extents: &Extents<N>) -> bool {
        usize::try_from(extents.words()).is_ok_and(|words| words <= self.0.len())
    }

    /// The sector was written.
    pub fn add(&mut self, sector: u64) {
        let word = usize::try_from(sector / 64).ok();
        if let Some(word) = word.and_then(|word| self.0.get_mut(word)) {
            *word = linked::odo_core_extent_mark(*word, sector);
        }
    }

    /// 1 if the sector was, and otherwise 0.
    fn marked(&self, sector: u64) -> u64 {
        let word = usize::try_from(sector / 64).ok();
        let word = word.and_then(|word| self.0.get(word));
        word.map_or(0, |word| linked::odo_core_extent_marked(*word, sector))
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

    fn extent(first: u64, count: u64, access: u64, changes: u64) -> Extent {
        Extent {
            first,
            count,
            access,
            changes,
        }
    }

    #[test]
    fn a_disk_is_its_extents_one_after_another() {
        let mut disk = Extents::<2>::new();
        let none = Changes::new(&mut []);
        assert_eq!(disk.locate(0, &none), None);
        assert_eq!(disk.add(extent(500, 10, 0, 0)), Some(()));
        assert_eq!(disk.add(extent(20, 5, 1, 0)), Some(()));
        assert_eq!(disk.add(extent(0, 1, 0, 0)), None);
        assert_eq!((disk.capacity(), disk.words()), (15, 0));
        let found = [0, 9, 10, 14, 15, u64::MAX].map(|sector| disk.locate(sector, &none));
        assert_eq!(
            found,
            [Some(500), Some(509), Some(20), Some(24), None, None]
        );
        let to_write = [0, 9, 10, 14, 15].map(|sector| disk.locate_to_write(sector));
        assert_eq!(to_write, [Some(500), Some(509), None, None, None]);
    }

    #[test]
    fn what_was_changed_is_found_elsewhere_until_it_is_forgotten() {
        let mut disk = Extents::<2>::new();
        assert_eq!(disk.add(extent(500, 100, 2, 1000)), Some(()));
        assert_eq!(disk.add(extent(0, 100, 0, 0)), Some(()));
        assert_eq!((disk.capacity(), disk.words()), (200, 2));
        let mut words = [0; 2];
        let mut changes = Changes::new(&mut words);
        assert!(changes.suffice(&disk));
        assert_eq!(disk.locate_to_write(70), Some(1070));
        changes.add(70);
        changes.add(150);
        let found =
            |changes: &Changes<'_>| [69, 70, 71, 150].map(|sector| disk.locate(sector, changes));
        assert_eq!(
            found(&changes),
            [Some(569), Some(1070), Some(571), Some(50)]
        );
        changes.forget();
        assert_eq!(found(&changes), [Some(569), Some(570), Some(571), Some(50)]);
        assert!(!Changes::new(&mut [0]).suffice(&disk));
    }

    #[test]
    fn an_extent_past_every_disk_is_not_taken() {
        let mut disk = Extents::<3>::new();
        assert_eq!(disk.add(extent(u64::MAX, 2, 0, 0)), None);
        assert_eq!(disk.add(extent(LIMIT, 1, 0, 0)), None);
        assert_eq!(disk.add(extent(0, 1, 2, LIMIT)), None);
        assert_eq!(disk.add(extent(0, LIMIT, 0, 0)), Some(()));
        assert_eq!(disk.add(extent(0, 1, 0, 0)), None);
        assert_eq!(disk.locate_to_write(LIMIT - 1), Some(LIMIT - 1));
    }
}
