// SPDX-License-Identifier: MIT
//! Rust face of the proved core that starts and stops a guest's processors,
//! `Odo.Core.Power`.
//!
//! A guest asks for it with the calls of PSCI 1.1, which SMCCC 1.1 carries.
//! [`Processors`] holds the power state of each of a guest's processors, and
//! [`Processors::call`] says what one call does.
//! `Odo.Refinement.Power.step_eq_spec` proves that the outcome and the states
//! after it are those of `Odo.Spec.Power.step`, for every call in every state.

#![no_std]

use odo_core_memory_map::MemoryMap;
use odo_types::{Ipa, OdoError, VcpuId};
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// A call: the four registers it arrives in.
pub struct Call {
    /// The function identifier, in the low half.
    pub x0: Untrusted<u64>,
    /// The first argument.
    pub x1: Untrusted<u64>,
    /// The second argument.
    pub x2: Untrusted<u64>,
    /// The third argument.
    pub x3: Untrusted<u64>,
}

/// What the monitor does about a call.
pub enum Outcome {
    /// Return this value in `X0`.
    Answer(u64),
    /// Start a processor, and return 0 to the caller.
    Start {
        /// The processor, which was off.
        target: VcpuId,
        /// Its program counter: an aligned instruction in the guest's RAM.
        entry: Ipa,
        /// Its `X0`.
        context: Untrusted<u64>,
    },
    /// Hold the caller until an interrupt, then return 0 to it and report it
    /// with [`Processors::woken`].
    Suspend,
    /// Stop the caller; the call does not return.
    Stop,
    /// Stop the whole guest.
    Shutdown,
    /// Stop the whole guest and start it again.
    Reset,
}

/// The power states of a guest's processors.
#[derive(Clone, Debug)]
pub struct Processors {
    states: u64,
    count: u64,
}

impl Processors {
    /// The most a guest may have.
    pub const MOST: u32 = 32;

    /// A guest about to start with `count` processors: the first is on, the
    /// others are off.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] unless there are 1 to [`Self::MOST`].
    pub fn new(count: u32) -> Result<Self, OdoError> {
        if (1..=Self::MOST).contains(&count) {
            Ok(Self {
                states: 1,
                count: count.into(),
            })
        } else {
            Err(OdoError::InvalidRange)
        }
    }

    /// Processor `caller` makes a call.
    pub fn call<const N: usize>(
        &mut self,
        map: &MemoryMap<N>,
        caller: VcpuId,
        call: Call,
    ) -> Outcome {
        let [x0, x1, x2, x3] = [call.x0, call.x1, call.x2, call.x3].map(open);
        let target = linked::odo_core_power_argument(x0, x1);
        let entry = Ipa::new(linked::odo_core_power_argument(x0, x2));
        let in_ram = linked::odo_core_power_starts(x0) == 1
            && map.buffer(Untrusted::new(entry), Untrusted::new(4)).is_ok();
        let answer =
            linked::odo_core_power_outcome(x0, x1, x2, self.states, self.count, in_ram.into());
        self.states = linked::odo_core_power_next(
            answer,
            self.states,
            self.count,
            caller.raw().into(),
            target,
        );
        match answer {
            0x1_0000_0000 => Outcome::Start {
                target: processor(target),
                entry,
                context: Untrusted::new(linked::odo_core_power_argument(x0, x3)),
            },
            0x1_0000_0001 => Outcome::Suspend,
            0x1_0000_0002 => Outcome::Stop,
            0x1_0000_0003 => Outcome::Shutdown,
            0x1_0000_0004 => Outcome::Reset,
            value => Outcome::Answer(value),
        }
    }

    /// Whether every processor is off, so that no call can start one again.
    #[must_use]
    pub const fn all_off(&self) -> bool {
        self.states == 0
    }

    /// A processor that was started has run its first instruction.
    #[inline]
    pub fn arrived(&mut self, processor: VcpuId) {
        self.resumed(processor, 3);
    }

    /// An interrupt ended a processor's suspension.
    #[inline]
    pub fn woken(&mut self, processor: VcpuId) {
        self.resumed(processor, 2);
    }

    /// Turns a processor on if it is in the state `from`.
    #[inline]
    fn resumed(&mut self, processor: VcpuId, from: u64) {
        self.states =
            linked::odo_core_power_resumed(self.states, self.count, processor.raw().into(), from);
    }
}

/// The processor a start names, which is below [`Processors::MOST`].
#[inline]
fn processor(target: u64) -> VcpuId {
    let [low, ..] = target.to_le_bytes();
    VcpuId::new(low.into())
}

#[cfg(test)]
mod tests {
    use odo_core_memory_map::Use;

    use super::*;

    const ON: u64 = 0xc400_0003;

    fn call(registers: [u64; 4]) -> Call {
        let [x0, x1, x2, x3] = registers.map(Untrusted::new);
        Call { x0, x1, x2, x3 }
    }

    fn map() -> MemoryMap<1> {
        let mut map = MemoryMap::new();
        map.add(Use::Ram, Ipa::new(0x4000_0000), 0x1_0000).unwrap();
        map
    }

    #[test]
    fn a_processor_starts_runs_waits_and_stops() {
        let map = map();
        let mut guest = Processors::new(2).unwrap();
        let [first, second] = [0, 1].map(VcpuId::new);
        let mut make = |caller, registers| guest.call(&map, caller, call(registers));

        let started = make(first, [ON, 1, 0x4000_0100, 7]);
        let Outcome::Start {
            target,
            entry,
            context,
        } = started
        else {
            panic!("not started");
        };
        assert_eq!((target, entry), (second, Ipa::new(0x4000_0100)));
        assert_eq!(open(context), 7);

        // Starting, then on, then suspended: `AFFINITY_INFO` follows.
        let asked = [0xc400_0004, 1, 0, 0];
        let answer = |outcome| match outcome {
            Outcome::Answer(value) => value,
            _ => panic!("not an answer"),
        };
        assert_eq!(answer(make(first, asked)), 2);
        guest.arrived(second);
        let mut make = |caller, registers| guest.call(&map, caller, call(registers));
        assert_eq!(answer(make(first, asked)), 0);
        assert!(matches!(
            make(second, [0x8400_0001, 0, 0, 0]),
            Outcome::Suspend
        ));
        assert_eq!(
            answer(make(first, [ON, 1, 0x4000_0100, 7])),
            4_u64.wrapping_neg()
        );
        guest.woken(second);
        let mut make = |caller, registers| guest.call(&map, caller, call(registers));
        assert!(matches!(
            make(second, [0x8400_0002, 0, 0, 0]),
            Outcome::Stop
        ));
        assert_eq!(answer(make(first, asked)), 1);
        assert!(!guest.all_off());
        let mut make = |caller, registers| guest.call(&map, caller, call(registers));
        assert!(matches!(
            make(first, [0x8400_0008, 0, 0, 0]),
            Outcome::Shutdown
        ));
        assert!(matches!(
            make(first, [0x8400_0009, 0, 0, 0]),
            Outcome::Reset
        ));
        assert!(guest.all_off());
    }

    #[test]
    fn an_entry_point_outside_ram_is_refused() {
        let mut guest = Processors::new(2).unwrap();
        for entry in [0x4001_0000, 0x4000_0002, 0] {
            let outcome = guest.call(&map(), VcpuId::new(0), call([ON, 1, entry, 0]));
            assert!(matches!(outcome, Outcome::Answer(v) if v == 9_u64.wrapping_neg()));
        }
        assert!(Processors::new(0).is_err() && Processors::new(33).is_err());
    }
}
