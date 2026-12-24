// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the specification's vectors (`tests/DecodeVectors.lean`).

use odo_core_decode::{DataAbort, Status, Width};

/// The vectors this build's specification printed.
pub(crate) const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/decode.vectors"));

/// Fewer vectors than this means the generator lost some of its inputs.
pub(crate) const FEWEST: usize = 4672;

/// The columns of a vector after the syndrome.
type Answer = [u64; 12];

/// Why a replay stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    /// A line is not a vector; the count of good ones before it.
    Malformed(usize),
    /// The decoder and the specification differ on this syndrome.
    Differs(u64),
    /// The core and the specification differ on the vector after this many.
    DiffersAt(usize),
}

/// Compares `decode` with the specification on every vector and returns how
/// many there were.
pub(crate) fn replay(decode: impl Fn(u64) -> Option<DataAbort>) -> Result<usize, Failure> {
    let mut count = 0;
    for line in VECTORS.lines() {
        let (esr, expected) = parse(line).ok_or(Failure::Malformed(count))?;
        if columns(decode(esr)) != expected {
            return Err(Failure::Differs(esr));
        }
        count += 1;
    }
    Ok(count)
}

/// Reads one line, refusing one with too few or too many columns.
fn parse(line: &str) -> Option<(u64, Answer)> {
    let mut numbers = line.split(' ').map(str::parse);
    let esr = numbers.next()?.ok()?;
    let mut answer = [0; 12];
    for column in &mut answer {
        *column = numbers.next()?.ok()?;
    }
    numbers.next().is_none().then_some((esr, answer))
}

/// A decoded abort in the vectors' columns.
fn columns(decoded: Option<DataAbort>) -> Answer {
    let Some(d) = decoded else { return [0; 12] };
    let (status, level) = match d.status {
        Status::AddressSize(l) => (0, l),
        Status::Translation(l) => (1, l),
        Status::AccessFlag(l) => (2, l),
        Status::Permission(l) => (3, l),
        Status::ExternalAbort => (4, 0),
        Status::ExternalAbortOnWalk(l) => (5, l),
        Status::Alignment => (6, 0),
        Status::Other => (7, 0),
    };
    let access = d.access.map_or([0; 6], |a| {
        let bytes = match a.width {
            Width::Byte => 1,
            Width::Half => 2,
            Width::Word => 4,
            Width::Double => 8,
        };
        [
            1,
            bytes,
            a.sign_extend.into(),
            a.register.into(),
            a.wide.into(),
            a.ordered.into(),
        ]
    });
    let [described, bytes, sign_extend, register, wide, ordered] = access;
    [
        1,
        d.write.into(),
        d.on_guest_walk.into(),
        d.cache_maintenance.into(),
        status,
        level.into(),
        described,
        bytes,
        sign_extend,
        register,
        wide,
        ordered,
    ]
}
