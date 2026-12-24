// SPDX-License-Identifier: GPL-3.0-or-later
//! Replays the specification's exits (`tests/ExitVectors.lean`) against the
//! linked core.

use odo_core_decode::{Exit, Handler, Kind};

use crate::replay::Failure;

/// The exits this build's specification printed.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/exit.vectors"));

/// Fewer exits than this means the generator lost some.
pub(crate) const FEWEST: usize = 1024;

/// Compares `exit` with the specification on every syndrome and returns how
/// many there were.
pub(crate) fn replay(exit: impl Fn(u64, bool) -> Exit) -> Result<usize, Failure> {
    let mut count = 0;
    for line in VECTORS.lines() {
        let (esr, debugged, expected) = parse(line).ok_or(Failure::Malformed(count))?;
        if columns(exit(esr, debugged)) != expected {
            return Err(Failure::DiffersAt(count));
        }
        count += 1;
    }
    if count < FEWEST {
        return Err(Failure::Malformed(count));
    }
    Ok(count)
}

/// Reads one line, refusing one with too few or too many columns.
fn parse(line: &str) -> Option<(u64, bool, [u64; 3])> {
    let mut numbers = line.split(' ').map(str::parse);
    let mut next = || numbers.next()?.ok();
    let vector = (next()?, next()? == 1, [next()?, next()?, next()?]);
    next().is_none().then_some(vector)
}

/// An exit in the vectors' columns.
fn columns(exit: Exit) -> [u64; 3] {
    let kind = match exit.kind {
        Kind::Wait => 0,
        Kind::FpAccess => 1,
        Kind::LegacyRegister => 2,
        Kind::HypervisorCall => 3,
        Kind::SecureMonitorCall => 4,
        Kind::SystemRegister => 5,
        Kind::InstructionAbort => 6,
        Kind::DataAbort(_) => 7,
        Kind::SystemError => 8,
        Kind::Debug => 9,
        Kind::Unknown => 10,
    };
    let monitor = u64::from(exit.handler == Handler::Monitor);
    [kind, monitor, exit.advance.into()]
}
