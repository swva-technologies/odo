// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved SHA-256 core, `Odo.Core.Sha256`.
//!
//! `Odo.Spec.Sha256` states the hash function of FIPS 180-4.  The core computes
//! the padding, the schedule and the rounds; this crate runs the loops of
//! `Odo.Refinement.Sha256.hash` around it, in the same order.  By
//! `sha256_eq_spec`, those loops compute the hash of every message shorter than
//! 2^61 bytes.
//!
//! The message is read once, in order, and nothing is copied, so an image can be
//! hashed where it lies.

#![no_std]

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The core's functions on plain words, for the replay of the specification's
/// vectors.
pub mod words {
    pub use super::linked::{
        odo_core_sha256_add as add, odo_core_sha256_blocks as blocks,
        odo_core_sha256_expand as expand, odo_core_sha256_initial as initial,
        odo_core_sha256_input as input, odo_core_sha256_output as output,
        odo_core_sha256_round as round,
    };
}

/// A hash as the manifest holds it: word `i` is bytes `8 i` to `8 i + 7`, the
/// lowest first.
pub type Digest = [u64; 4];

/// Messages of this many bytes and more have no hash.
const LIMIT: u64 = 1 << 61;

/// The hash of `message`, or `None` if it has 2^61 bytes or more.
#[must_use]
pub fn digest(message: &[u8]) -> Option<Digest> {
    digest_of(u64::try_from(message.len()).ok()?, |i| {
        let rest = usize::try_from(i)
            .ok()
            .and_then(|i| message.get(i.checked_mul(8)?..))
            .unwrap_or_default();
        let bytes = rest.first_chunk().copied().unwrap_or_else(|| {
            let mut last = [0; 8];
            last.iter_mut().zip(rest).for_each(|(to, from)| *to = *from);
            last
        });
        u64::from_be_bytes(bytes)
    })
}

/// The hash of a message of `length` bytes, or `None` if that is 2^61 or more.
///
/// `load(i)` is the message's bytes `8 i` to `8 i + 7`, the first in the highest
/// place.  It is called once for each `i` with `8 i < length`, in order.  In the
/// last word, bytes past the message's end may be anything.
#[must_use]
pub fn digest_of(length: u64, mut load: impl FnMut(u64) -> u64) -> Option<Digest> {
    if length >= LIMIT {
        return None;
    }
    let present = length.div_ceil(8);
    let mut hash = [0, 1, 2, 3].map(|i| words::initial(i));
    for block in 0..words::blocks(length) {
        let window = [0, 1, 2, 3, 4, 5, 6, 7].map(|j| {
            // The length is below 2^61, so this is exact.
            let i = block.wrapping_mul(8).wrapping_add(j);
            let word = if i < present { load(i) } else { 0 };
            words::input(word, i, length)
        });
        let after = rounds(hash, window);
        for (word, more) in hash.iter_mut().zip(after) {
            *word = words::add(more, *word);
        }
    }
    let [ae, bf, cg, dh] = hash;
    Some([
        words::output(ae, bf, 0),
        words::output(cg, dh, 0),
        words::output(ae, bf, 1),
        words::output(cg, dh, 1),
    ])
}

/// The 64 rounds on one block, two for each pair of the schedule.
fn rounds(mut hash: [u64; 4], mut window: [u64; 8]) -> [u64; 4] {
    for step in 0..32 {
        let [p0, p1, p2, p3, p4, p5, p6, p7] = window;
        let [ae, bf, cg, dh] = hash;
        let first = words::round(ae, bf, cg, dh, 2 * step, p0);
        let second = words::round(first, ae, bf, cg, 2 * step + 1, p0);
        hash = [second, first, ae, bf];
        let next = if step < 24 {
            words::expand(p0, p1, p4, p5, p7)
        } else {
            0
        };
        window = [p1, p2, p3, p4, p5, p6, p7, next];
    }
    hash
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A digest's words in the order the standard prints them.
    fn printed(digest: Digest) -> [u64; 4] {
        digest.map(u64::swap_bytes)
    }

    #[test]
    fn a_million_letters_hash_to_the_published_value() {
        // NIST's third example for SHA-256: a message longer than the
        // specification's vectors.
        let letters = digest_of(1_000_000, |_| u64::from_be_bytes([b'a'; 8]));
        assert_eq!(
            letters.map(printed),
            Some([
                0xcdc7_6e5c_9914_fb92,
                0x81a1_c7e2_84d7_3e67,
                0xf180_9a48_a497_200e,
                0x046d_39cc_c711_2cd0
            ])
        );
    }

    #[test]
    fn the_message_is_read_once_in_order_and_no_further() {
        for length in 0..200 {
            let mut next = 0;
            let _ = digest_of(length, |i| {
                assert_eq!(i, next);
                next += 1;
                0
            });
            assert_eq!(next, length.div_ceil(8));
        }
    }

    #[test]
    fn a_message_too_long_for_the_standard_has_no_hash() {
        assert_eq!(digest_of(LIMIT, |_| 0), None);
        assert_eq!(digest_of(u64::MAX, |_| 0), None);
    }
}
