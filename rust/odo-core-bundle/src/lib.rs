// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core that indexes the boot bundle,
//! `Odo.Core.Bundle`.
//!
//! `Odo.Spec.Bundle` states the layout, which `scripts/make_bundle.py` writes.
//! The core decides, one line of the table at a time; this crate reads the
//! words and runs the loop that `Odo.Refinement.Bundle.scan_eq_spec` is about.
//! By `Odo.Spec.Bundle.scan_sound`, the items of a [`Bundle`] lie inside it
//! and share no byte.

#![no_std]

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's two functions on plain words, for the replay of the
/// specification's vectors.
pub mod words {
    pub use super::linked::{odo_core_bundle_accept as accept, odo_core_bundle_items as items};
}

/// The size of the bundle's header, and of a line of its table.
const LINE: usize = 32;

/// The bundle is truncated or malformed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;

/// What an item is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A program of Odo's own, as an ELF file.
    Component,
    /// A file a guest starts from.
    Guest,
    /// The system's description.
    Manifest,
}

/// An item of a bundle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Item<'a> {
    /// What it is.
    pub kind: Kind,
    /// Its bytes.
    pub contents: &'a [u8],
}

/// A bundle every item of which was accepted.
#[derive(Clone, Copy, Debug)]
pub struct Bundle<'a> {
    memory: &'a [u8],
    total: u64,
    count: u64,
}

impl<'a> Bundle<'a> {
    /// Accepts or refuses the bundle at the start of `memory`, which may be
    /// longer than the bundle.
    ///
    /// # Errors
    ///
    /// [`Refused`] if `Odo.Spec.Bundle` refuses it.
    pub fn new(memory: &'a [u8]) -> Result<Self, Refused> {
        let at = |offset| word(memory, offset).ok_or(Refused);
        let length = u64::try_from(memory.len()).map_err(|_| Refused)?;
        let total = at(16)?;
        let count = words::items(at(0)?, at(8)?, total, at(24)?, length);
        if count == 0 {
            return Err(Refused);
        }
        let bundle = Self {
            memory,
            total,
            count,
        };
        let mut items = bundle.items();
        items.by_ref().for_each(drop);
        if items.left == 0 {
            Ok(bundle)
        } else {
            Err(Refused)
        }
    }

    /// The items, in the order of the table.
    pub fn items(&self) -> Items<'a> {
        Items {
            memory: self.memory,
            total: self.total,
            line: LINE,
            left: self.count,
            // One past the table.  The core has checked that it is at most
            // `total`, so the product and the sum are exact.
            lowest: self.count.saturating_mul(32).saturating_add(32),
        }
    }
}

/// Iterates over a bundle's items.
#[derive(Debug)]
pub struct Items<'a> {
    memory: &'a [u8],
    total: u64,
    line: usize,
    left: u64,
    lowest: u64,
}

impl<'a> Iterator for Items<'a> {
    type Item = Item<'a>;

    /// Stops early, with `left` not 0, at an item that is refused.
    fn next(&mut self) -> Option<Item<'a>> {
        let left = self.left.checked_sub(1)?;
        let at = |offset| word(self.memory, self.line.checked_add(offset)?);
        let [kind, offset, length, reserved] = [at(0)?, at(8)?, at(16)?, at(24)?];
        let next = words::accept(self.lowest, self.total, kind, offset, length, reserved);
        if next == 0 {
            return None;
        }
        // The core accepted `kind`, so it is 1, 2 or 3.
        let kind = match kind {
            1 => Kind::Component,
            2 => Kind::Guest,
            _ => Kind::Manifest,
        };
        let start = usize::try_from(offset).ok()?;
        let contents = self.memory.get(start..usize::try_from(next).ok()?)?;
        self.line = self.line.checked_add(LINE)?;
        self.lowest = next;
        self.left = left;
        Some(Item { kind, contents })
    }
}

/// The little-endian word at `offset`.
fn word(memory: &[u8], offset: usize) -> Option<u64> {
    let bytes = memory.get(offset..)?.first_chunk()?;
    Some(u64::from_le_bytes(*bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAGIC: u64 = u64::from_le_bytes(*b"ODOBNDL1");
    const SIZE: usize = 0x2005;

    /// A bundle of two items, with the word at `change.0` replaced.
    fn bundle(change: Option<(usize, u64)>) -> [u8; SIZE] {
        let mut out = [0; SIZE];
        let table = [MAGIC, 2, 0x2005, 0, 3, 0x1000, 4, 0, 1, 0x2000, 5, 0];
        for (i, word) in table.into_iter().enumerate() {
            let word = change.filter(|c| c.0 == i).map_or(word, |c| c.1);
            out[8 * i..8 * i + 8].copy_from_slice(&word.to_le_bytes());
        }
        out[0x1000..0x1004].copy_from_slice(b"rule");
        out[0x2000..].copy_from_slice(b"first");
        out
    }

    #[test]
    fn an_accepted_bundle_gives_its_items_in_order() {
        let bytes = bundle(None);
        let mut items = Bundle::new(&bytes).unwrap().items();
        let manifest = items.next().unwrap();
        assert_eq!(
            (manifest.kind, manifest.contents),
            (Kind::Manifest, &b"rule"[..])
        );
        let program = items.next().unwrap();
        assert_eq!(
            (program.kind, program.contents),
            (Kind::Component, &b"first"[..])
        );
        assert_eq!(items.next(), None);
    }

    #[test]
    fn a_truncated_bundle_is_refused() {
        let bytes = bundle(None);
        for length in (0..200).chain([0x1000, 0x2000, SIZE - 1]) {
            assert!(Bundle::new(&bytes[..length]).is_err(), "{length}");
        }
    }

    #[test]
    fn a_table_that_overlaps_or_lies_is_refused() {
        for change in [
            (1, 0),         // no items
            (1, 3),         // a third line of zeros
            (2, 0x2004),    // the last item passes the end
            (5, 0),         // an item over the table
            (6, 0x1001),    // an item over the next
            (4, 4),         // an unknown kind
            (7, 1),         // a reserved word in use
            (9, 0x2001),    // not at the start of a page
            (10, u64::MAX), // a length whose end wraps
        ] {
            assert_eq!(
                Bundle::new(&bundle(Some(change))).unwrap_err(),
                Refused,
                "{change:?}"
            );
        }
    }
}
