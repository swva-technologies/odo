// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the specification's whole hashes (`tests/WholeSha256Vectors.lean`)
//! against the linked core and the loops around it.

use odo_core_sha256::Digest;

use crate::replay::Failure;

/// The messages and hashes this build's specification printed.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholesha256.vectors"));

/// Fewer messages than this means the generator lost some.
pub(crate) const FEWEST: usize = 257;

/// Compares `digest` with the specification on every message and returns how
/// many there were.
pub(crate) fn replay(digest: impl Fn(&[u8]) -> Option<Digest>) -> Result<usize, Failure> {
    let mut count = 0;
    for line in VECTORS.lines() {
        let malformed = Failure::Malformed(count);
        let mut buffer = [0; 256];
        let (expected, length) = parse(line, &mut buffer).ok_or(malformed)?;
        let message = buffer.get(..length).ok_or(malformed)?;
        if digest(message) != Some(expected) {
            return Err(Failure::DiffersAt(count));
        }
        count += 1;
    }
    if count < FEWEST {
        return Err(Failure::Malformed(count));
    }
    Ok(count)
}

/// Reads a hash, and a message into `buffer`; returns the message's length.
fn parse(line: &str, buffer: &mut [u8]) -> Option<(Digest, usize)> {
    let mut columns = line.split(' ');
    let mut hash = [0; 4];
    for word in &mut hash {
        *word = columns.next()?.parse().ok()?;
    }
    let mut length = 0;
    for column in columns {
        *buffer.get_mut(length)? = column.parse().ok()?;
        length = length.checked_add(1)?;
    }
    Some((hash, length))
}
