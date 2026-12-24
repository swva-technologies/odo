// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the specification's address maps (`tests/WholeMemoryMapVectors.lean`)
//! against the linked core and the table and the search around it.

use odo_core_decode::Width;
use odo_core_memory_map::{Buffer, MemoryMap, Place, Refusal, Use};
use odo_types::{Ipa, OdoError, Untrusted};

use crate::replay::Failure;

/// The maps this build's specification printed.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/wholememorymap.vectors"));

/// Fewer lines than this means the generator lost some.
pub(crate) const FEWEST: usize = 5813;

/// A map large enough for every one of the vectors'.
pub(crate) type Map = MemoryMap<16>;

/// The linked core's answer about an access.
pub(crate) fn access(map: &Map, address: u64, width: Width, write: bool) -> Result<Place, Refusal> {
    map.access(Untrusted::new(Ipa::new(address)), width, write)
}

/// Builds each map and compares every answer with the specification's; returns
/// how many lines there were.  `named` is told the name and code of each error.
pub(crate) fn replay(
    access: impl Fn(&Map, u64, Width, bool) -> Result<Place, Refusal>,
    named: impl Fn(&str, u64),
) -> Result<usize, Failure> {
    let mut count = 0;
    let mut map = Map::new();
    for line in VECTORS.lines() {
        let agrees = step(&mut map, line, &access, &named).ok_or(Failure::Malformed(count))?;
        if !agrees {
            return Err(Failure::DiffersAt(count));
        }
        count += 1;
    }
    if count < FEWEST {
        return Err(Failure::Malformed(count));
    }
    Ok(count)
}

/// Follows one line; true if the answer is the specification's.
fn step(
    map: &mut Map,
    line: &str,
    access: impl Fn(&Map, u64, Width, bool) -> Result<Place, Refusal>,
    named: impl Fn(&str, u64),
) -> Option<bool> {
    let mut columns = line.split(' ');
    let what = columns.next()?;
    let mut next = || columns.next()?.parse::<u64>().ok();
    let agrees = match what {
        "error" => {
            let code = next()?;
            named(columns.next()?, code);
            true
        }
        "map" => {
            *map = Map::new();
            true
        }
        "add" => {
            let used_for = match next()? {
                0 => Use::Ram,
                1 => Use::Rom,
                word => Use::Device(u32::try_from(word.checked_sub(2)?).ok()?),
            };
            let added = map.add(used_for, Ipa::new(next()?), next()?);
            added.map_or_else(|e| OdoError::code(e).into(), |()| 0) == next()?
        }
        "access" => {
            let address = next()?;
            let width = match next()? {
                0 => Width::Byte,
                1 => Width::Half,
                2 => Width::Word,
                _ => Width::Double,
            };
            let answer = access(map, address, width, next()? == 1);
            place(answer.map(|p| (p.index(), p.offset())))? == [next()?, next()?, next()?]
        }
        "buffer" => {
            let address = Untrusted::new(Ipa::new(next()?));
            let length = next()?;
            let answer = map.buffer(address, Untrusted::new(length));
            let whole = answer.as_ref().map_or(length, Buffer::length) == length;
            let answer = answer.map(|b| (b.index(), b.offset()));
            whole && place(answer)? == [next()?, next()?, next()?]
        }
        _ => return None,
    };
    columns.next().is_none().then_some(agrees)
}

/// An answer in the vectors' columns.
fn place(answer: Result<(usize, u64), Refusal>) -> Option<[u64; 3]> {
    Some(match answer {
        Ok((index, offset)) => [1, u64::try_from(index).ok()?, offset],
        Err(Refusal::Unmapped) => [0, 0, 0],
        Err(Refusal::Straddles) => [0, 1, 0],
        Err(Refusal::NotAllowed) => [0, 2, 0],
        Err(Refusal::Misaligned) => [0, 3, 0],
    })
}
