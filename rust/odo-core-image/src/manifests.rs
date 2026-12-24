// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the specification's whole manifests (`tests/WholeManifestVectors.lean`)
//! against the validator: the linked core and the loops around it.

use odo_core_manifest::{Manifest, Refusal};

use crate::replay::Failure;

/// The manifests this build's specification printed.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholemanifest.vectors"));

/// Fewer manifests than this means the generator lost some.
pub(crate) const FEWEST: usize = 4205;

/// A manifest's words, as bytes, and how many bytes it has.
struct Bytes([u8; 8 * 256], usize);

impl Bytes {
    fn set(&mut self, i: usize, word: u64) -> Option<()> {
        let bytes = self.0.get_mut(i.checked_mul(8)?..)?.first_chunk_mut()?;
        *bytes = word.to_le_bytes();
        Some(())
    }

    fn all(&self) -> Option<&[u8]> {
        self.0.get(..self.1)
    }
}

/// The validator's answer.
pub(crate) fn validate(manifest: &[u8]) -> Option<Refusal> {
    Manifest::new(manifest).err()
}

/// Compares `validate` with the specification on every manifest and returns how
/// many there were.  `named` is told the name of each refusal that has one.
pub(crate) fn replay(
    validate: impl Fn(&[u8]) -> Option<Refusal>,
    named: impl Fn(&str, Option<Refusal>),
) -> Result<usize, Failure> {
    let mut count = 0;
    let mut first = None;
    let mut lines = VECTORS.lines();
    let mut check = |code: &str, bytes: &Bytes| {
        let malformed = Failure::Malformed(count);
        let expected: u64 = code.parse().map_err(|_| malformed)?;
        let answer = validate(bytes.all().ok_or(malformed)?);
        if answer.map_or(0, Refusal::code) != expected {
            return Err(Failure::DiffersAt(count));
        }
        count += 1;
        Ok(answer)
    };
    for line in lines.by_ref().take_while(|line| *line != "changes") {
        let (bytes, name, code) = whole(line).ok_or(Failure::Malformed(0))?;
        named(name, check(code, &bytes)?);
        first.get_or_insert(bytes);
    }
    let first = first.ok_or(Failure::Malformed(0))?;
    for line in lines {
        let (bytes, code) = changed(&first, line).ok_or(Failure::Malformed(0))?;
        check(code, &bytes)?;
    }
    if count < FEWEST {
        return Err(Failure::Malformed(count));
    }
    Ok(count)
}

/// Reads a manifest: a refusal's name and code, and every word.
fn whole(line: &str) -> Option<(Bytes, &str, &str)> {
    let mut columns = line.split(' ');
    let (name, code) = (columns.next()?, columns.next()?);
    let mut bytes = Bytes([0; 8 * 256], 0);
    for (i, word) in columns.enumerate() {
        bytes.set(i, word.parse().ok()?)?;
        bytes.1 = i.checked_add(1)?.checked_mul(8)?;
    }
    Some((bytes, name, code))
}

/// Changes the first manifest: a code, how many words are left, a word's
/// position and its value.
fn changed<'a>(first: &Bytes, line: &'a str) -> Option<(Bytes, &'a str)> {
    let mut columns = line.split(' ');
    let code = columns.next()?;
    let mut number = || columns.next()?.parse::<u64>().ok();
    let length = usize::try_from(number()?).ok()?;
    let mut bytes = Bytes(first.0, length.checked_mul(8)?);
    let i = usize::try_from(number()?).ok()?;
    bytes.set(i, number()?)?;
    Some((bytes, code))
}
