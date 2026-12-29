// SPDX-License-Identifier: MIT
//! Replays the specification's whole manifests (`tests/WholeManifestVectors.lean`)
//! against the validator: the linked core and the loops around it.

use odo_core_manifest::{Disk, Image, Manifest, Plan, Refusal};

use crate::replay::Failure;

/// The manifests this build's specification printed.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholemanifest.vectors"));

/// Fewer manifests than this means the generator lost some.
pub(crate) const FEWEST: usize = 9741;

/// And fewer machines' plans.
const PLANS: usize = 10;

/// A manifest's words, as bytes, and how many bytes it has.
struct Bytes([u8; LONGEST], usize);

/// The longest manifest.
const LONGEST: usize = 8 * 344;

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
    let mut planned = [const { None }; 5];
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
    for line in lines.by_ref().take_while(|line| *line != "plans") {
        let (bytes, name, code) = whole(line).ok_or(Failure::Malformed(0))?;
        named(name, check(code, &bytes)?);
        if let Some(place) = planned.iter_mut().find(|place| place.is_none()) {
            *place = Some(bytes);
        }
    }
    let mut plans = 0;
    for line in lines.by_ref().take_while(|line| *line != "changes") {
        let malformed = Failure::Malformed(plans);
        let (number, machine, expected) = plan(line).ok_or(malformed)?;
        let bytes = planned.get(number).and_then(Option::as_ref);
        let bytes = bytes.and_then(Bytes::all).ok_or(malformed)?;
        let manifest = Manifest::new(bytes).map_err(|_| malformed)?;
        if words(&manifest, machine) != Some(expected) {
            return Err(Failure::DiffersAt(plans));
        }
        plans += 1;
    }
    let [Some(first), ..] = planned else {
        return Err(Failure::Malformed(0));
    };
    for line in lines {
        let (bytes, code) = changed(&first, line).ok_or(Failure::Malformed(0))?;
        check(code, &bytes)?;
    }
    if count < FEWEST || plans < PLANS {
        return Err(Failure::Malformed(count));
    }
    Ok(count)
}

/// The words that say what a manifest has for a machine: three images, fourteen more of its plan,
/// where its frames may go and whom its sockets reach, and what its two disks are made of.
type Planned = [u64; 54];

/// Reads a machine's plan: the number of its manifest, its own, and the rest.
fn plan(line: &str) -> Option<(usize, u64, Planned)> {
    let mut numbers = line.split(' ').map(|word| word.parse::<u64>().ok());
    let number = usize::try_from(numbers.next()??).ok()?;
    let machine = numbers.next()??;
    let mut words = [0; 54];
    for word in &mut words {
        *word = numbers.next()??;
    }
    numbers.next().is_none().then_some((number, machine, words))
}

/// The same words from the face.
fn words(manifest: &Manifest<'_>, machine: u64) -> Option<Planned> {
    let Plan {
        kernel,
        initramfs,
        command_line,
        processors,
        ram,
        console,
        ends,
        disk,
        terminal,
        entropy,
        sockets,
        restarts,
        address,
        window,
        hears,
        common,
        variables,
    } = manifest.plan(machine)?;
    let mut words = [0; 54];
    let (images, rest) = words.split_at_mut(18);
    let (rest, disks) = rest.split_at_mut(16);
    let named = [Some(kernel), initramfs, command_line];
    for (words, image) in images.as_chunks_mut().0.iter_mut().zip(named) {
        if let Some(Image { item, hash }) = image {
            let [a, b, c, d] = hash;
            *words = [1, item, a, b, c, d];
        }
    }
    rest.copy_from_slice(&[
        processors,
        ram,
        console.into(),
        ends.into(),
        disk.into(),
        terminal.into(),
        entropy.into(),
        sockets.into(),
        restarts.into(),
        address,
        window,
        hears.into(),
        common,
        variables.into(),
        manifest.flows(machine),
        manifest.peers(machine),
    ]);
    for (words, disk) in disks
        .as_chunks_mut::<10>()
        .0
        .iter_mut()
        .zip([Disk::Own, Disk::Variables])
    {
        let ([parts, of], places) = words.split_first_chunk_mut()?;
        let mut places = places.as_chunks_mut().0.iter_mut();
        for part in manifest.parts(machine, disk) {
            *places.next()? = [part.first, part.count, part.access, part.changes];
            *of = part.disk;
            *parts = parts.checked_add(1)?;
        }
    }
    Some(words)
}

/// Reads a manifest: a refusal's name and code, and every word.
fn whole(line: &str) -> Option<(Bytes, &str, &str)> {
    let mut columns = line.split(' ');
    let (name, code) = (columns.next()?, columns.next()?);
    let mut bytes = Bytes([0; LONGEST], 0);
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
