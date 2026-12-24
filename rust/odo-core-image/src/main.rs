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
mod hashes;
mod manifests;
mod replay;
mod words;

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
    for core in &words::CORES {
        let count = core.replay(core.call)?;
        println!(
            "{}: {count} vectors agree with the specification",
            core.name
        );
    }
    let count = manifests::replay(manifests::validate, |_, _| {})?;
    println!("whole manifests: {count} vectors agree with the specification");
    let count = hashes::replay(odo_core_sha256::digest)?;
    println!("whole hashes: {count} vectors agree with the specification");
    Ok(())
}

#[cfg(test)]
mod tests {
    use odo_core_manifest::Refusal;

    use super::*;

    #[test]
    fn linked_core_agrees_with_the_specification() {
        assert_eq!(replay_all(), Ok(FEWEST));
    }

    #[test]
    fn linked_cores_on_words_agree_with_their_specifications() {
        for core in &words::CORES {
            let count = core.replay(core.call);
            assert!(count.is_ok(), "{}: {count:?}", core.name);
        }
    }

    #[test]
    fn the_validator_agrees_with_the_specification() {
        // The two languages give every refusal the same name as well as code.
        let named = |name: &str, refusal: Option<Refusal>| {
            let ours = refusal.map_or("Ok".into(), |r| format!("{r:?}"));
            let (first, rest) = name.split_at(1);
            assert_eq!(ours, first.to_uppercase() + rest);
        };
        assert_eq!(
            manifests::replay(manifests::validate, named),
            Ok(manifests::FEWEST)
        );
    }

    #[test]
    fn a_wrong_validator_is_caught() {
        for wrong in [Refusal::ChannelAgainstFlow, Refusal::ShareAgainstFlow] {
            let lenient = |bytes: &[u8]| manifests::validate(bytes).filter(|r| *r != wrong);
            assert!(matches!(
                manifests::replay(lenient, |_, _| {}),
                Err(Failure::DiffersAt(_))
            ));
        }
    }

    #[test]
    fn hashes_agree_with_the_specification() {
        assert_eq!(hashes::replay(odo_core_sha256::digest), Ok(hashes::FEWEST));
    }

    #[test]
    fn a_wrong_hash_is_caught() {
        let wrong =
            |message: &[u8]| odo_core_sha256::digest(message).map(|[a, b, c, d]| [a, b, d, c]);
        assert!(matches!(hashes::replay(wrong), Err(Failure::DiffersAt(0))));
    }

    #[test]
    fn a_wrong_answer_is_caught() {
        for core in &words::CORES {
            // Wrong only where the core accepts.
            let wrong = |function, inputs| {
                (core.call)(function, inputs).map(|w| if w == 0 { 0 } else { w ^ 1 })
            };
            assert!(matches!(core.replay(wrong), Err(Failure::DiffersAt(_))));
        }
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
