// SPDX-License-Identifier: MIT
//! Rust face of the proved core that says where a frame between machines goes,
//! `Odo.Core.Switch`.
//!
//! A [`Switch`] has a [`Port`] for each machine, and all of it is fixed when it is made: it
//! learns no addresses.  [`Switch::receivers`] asks the core about each port in turn.
//! `Odo.Refinement.Switch.delivers_correct` proves that the core answers as
//! `Odo.Spec.Switch` does, and `forward_respects_flows` that a frame goes only where frames
//! may flow from the port it came in at.  `source_is_the_senders` says that no machine
//! speaks under another's address.

#![no_std]

use odo_types::{LinkAddress, Untrusted};
use odo_untrusted::open;

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// The most ports a switch can have.
pub const MOST_PORTS: usize = 64;

/// What is fixed about a machine's port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Port {
    /// The machine's address.
    pub address: LinkAddress,
    /// Where frames may flow from here: bit `j` is for port `j`.
    pub flows: u64,
}

/// Some ports, as the bits of a word.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ports(u64);

impl Ports {
    /// Whether this port is one of them.
    #[must_use]
    pub fn has(self, port: usize) -> bool {
        bit(port).is_some_and(|bit| self.0 & bit != 0)
    }

    /// Whether there are none.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// The ports as a word, whose bit `j` is for port `j`.
    #[must_use]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// A port's bit.
fn bit(port: usize) -> Option<u64> {
    1_u64.checked_shl(u32::try_from(port).ok()?)
}

/// A switch with `P` ports.
#[derive(Clone, Debug)]
pub struct Switch<const P: usize> {
    ports: [Port; P],
}

impl<const P: usize> Switch<P> {
    /// A switch with these ports, or `None` if one's address is a group's, or two have the same
    /// (`Odo.Spec.Switch.Switch.Valid`).
    #[must_use]
    pub const fn new(ports: [Port; P]) -> Option<Self> {
        const { assert!(P <= MOST_PORTS) }
        let mut rest: &[Port] = &ports;
        while let Some((port, others)) = rest.split_first() {
            let address = port.address.raw();
            if address & 1 == 1 {
                return None;
            }
            rest = others;
            let mut others = others;
            while let Some((other, after)) = others.split_first() {
                if other.address.raw() == address {
                    return None;
                }
                others = after;
            }
        }
        Some(Self { ports })
    }

    /// The ports that a frame goes out at which came in at port `from`.  `addresses` is
    /// where it goes and where it says it comes from, in the order of the wire.
    #[must_use]
    pub fn receivers(&self, from: usize, addresses: Untrusted<[[u8; 6]; 2]>) -> Ports {
        let [destination, source] = open(addresses).map(LinkAddress::new);
        let Some((own, i)) = self.ports.get(from).zip(u64::try_from(from).ok()) else {
            return Ports::default();
        };
        let mut receivers = Ports::default();
        for ((j, n), port) in (0..).zip(0..).zip(&self.ports) {
            let goes = linked::odo_core_switch_delivers(
                own.flows,
                i,
                j,
                own.address.raw(),
                port.address.raw(),
                destination.raw(),
                source.raw(),
            );
            if goes == 1 {
                receivers.0 |= bit(n).unwrap_or(0);
            }
        }
        receivers
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const fn port(last: u8, flows: u64) -> Port {
        Port {
            address: LinkAddress::new([2, 0x64, 0x6f, 0, 0, last]),
            flows,
        }
    }

    #[test]
    fn ports_have_addresses_of_their_own() {
        assert!(Switch::new([port(1, 0), port(2, 0), port(3, 0)]).is_some());
        assert!(Switch::new([port(1, 0), port(2, 0), port(1, 0)]).is_none());
        let group = Port {
            address: LinkAddress::new([0xff; 6]),
            flows: 0,
        };
        assert!(Switch::new([port(1, 0), group]).is_none());
    }

    #[test]
    fn a_port_that_is_not_there_sends_nothing() {
        let switch = Switch::new([port(1, 3), port(2, 3)]).unwrap();
        let frame = [[0xff; 6], [2, 0x64, 0x6f, 0, 0, 1]];
        let reached = [0, 1, 2, usize::MAX].map(|from| {
            let ports = switch.receivers(from, Untrusted::new(frame));
            [0, 1, 2, 64].map(|port| ports.has(port))
        });
        let mut expected = [[false; 4]; 4];
        expected[0][1] = true;
        assert_eq!(reached, expected);
    }
}
