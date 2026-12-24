// SPDX-License-Identifier: GPL-3.0-or-later
//! Test program for the linked cores.
//!
//! It replays each specification's vectors against the core that was compiled
//! from Lean, on the host and as a bare-metal program.  The bare-metal form
//! also counts the instructions one call costs and fails if that exceeds the
//! budget; `scripts/run_core_image.sh` runs it under QEMU.  It is never part
//! of a component.

#![cfg_attr(target_os = "none", no_std, no_main)]

mod direct;
mod replay;

#[cfg(target_os = "none")]
mod bare_metal;

use odo_types::Untrusted;
use replay::{replay, Failure, FEWEST};

/// The linked core, taking the plain word the vectors hold.
fn linked(esr: u64) -> Option<odo_core_decode::DataAbort> {
    odo_core_decode::decode(Untrusted::new(esr))
}

/// Replays the vectors against the linked core and the direct decoder, so the
/// measurement compares two decoders that give the same answers.
fn replay_all() -> Result<usize, Failure> {
    let count = replay(linked)?;
    if count < FEWEST {
        return Err(Failure::Malformed(count));
    }
    replay(direct::decode)
}

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), Failure> {
    let count = replay_all()?;
    println!("decode: {count} vectors agree with the specification");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn linked_core_agrees_with_the_specification() {
        assert_eq!(replay_all(), Ok(FEWEST));
    }

    #[test]
    fn a_wrong_decoder_is_caught() {
        let wrong = |esr| {
            linked(esr).map(|d| odo_core_decode::DataAbort {
                write: !d.write,
                ..d
            })
        };
        assert!(matches!(replay(wrong), Err(Failure::Differs(_))));
    }
}
