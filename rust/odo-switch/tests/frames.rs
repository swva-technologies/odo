// SPDX-License-Identifier: MIT
//! Many frames between a few machines, beside a switch that is written as plainly as can be.

#![allow(clippy::indexing_slicing, clippy::unwrap_used)]

use std::collections::VecDeque;

use odo_switch::{Port, Switch};
use odo_types::LinkAddress;

const PORTS: usize = 4;
const PLACES: usize = 3;
const LONGEST: usize = 40;

/// Where frames may flow: 0 and 1 both ways, 0 to 2 one way, and 3 nowhere.
const FLOWS: [[bool; PORTS]; PORTS] = [
    [false, true, true, false],
    [true, false, false, false],
    [false; PORTS],
    [false; PORTS],
];

fn address(port: u8) -> [u8; 6] {
    [2, 0x64, 0x6f, 0, 1, port]
}

fn switch() -> Switch<PORTS, PLACES, LONGEST> {
    let mut numbers = 0..;
    Switch::new(FLOWS.map(|flows| Port {
        address: LinkAddress::new(address(numbers.next().unwrap())),
        flows: (0..).zip(flows).map(|(j, flow)| u64::from(flow) << j).sum(),
    }))
    .unwrap()
}

fn frame(destination: [u8; 6], source: [u8; 6], rest: &[u8]) -> Vec<u8> {
    [&destination[..], &source, rest].concat()
}

/// Everything that waits at a port.
fn take_all(switch: &mut Switch<PORTS, PLACES, LONGEST>, port: usize) -> Vec<Vec<u8>> {
    let inbox = switch.inbox(port).unwrap();
    let mut taken = Vec::new();
    while let Some(frame) = inbox.first() {
        taken.push(frame.to_vec());
        inbox.pass();
    }
    taken
}

/// Numbers that look random and are the same each time.
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, bound: u8) -> u8 {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        self.0.to_be_bytes()[0] % bound
    }
}

#[test]
fn the_plain_switch_agrees() {
    let mut numbers = Numbers(7);
    let mut switch = switch();
    let mut plain = [const { VecDeque::<Vec<u8>>::new() }; PORTS];
    let (mut kept, mut lost) = (0, 0);
    for _ in 0..20_000 {
        let port = numbers.below(4);
        let at = usize::from(port);
        if numbers.below(3) == 0 {
            let inbox = switch.inbox(at).unwrap();
            assert_eq!(inbox.first(), plain[at].front().map(Vec::as_slice));
            inbox.pass();
            plain[at].pop_front();
            continue;
        }
        // Mostly an address that a machine has, and mostly the sender's own as the source.
        let group = [1, 0, 0x5e, 0, 0, 1];
        let destination = match numbers.below(7) {
            0 => [0xff; 6],
            1 => group,
            to => address(to % 5),
        };
        let source = address(match numbers.below(4) {
            0 => numbers.below(5),
            _ => port,
        });
        let rest: Vec<u8> = (0..numbers.below(28)).map(|_| numbers.below(255)).collect();
        let sent = frame(destination, source, &rest);
        let reached = switch.send(at, &sent);
        for to in 0..PORTS {
            let addressed =
                destination[0] & 1 == 1 || destination == address(to.try_into().unwrap());
            let goes = FLOWS[at][to] && source == address(port) && addressed;
            assert_eq!(reached.has(to), goes);
            if goes && plain[to].len() < PLACES {
                plain[to].push_back(sent.clone());
                kept += 1;
            } else if goes {
                lost += 1;
            }
        }
    }
    assert!(kept > 1000 && lost > 100, "{kept} {lost}");
    for (port, plain) in plain.into_iter().enumerate() {
        assert_eq!(take_all(&mut switch, port), Vec::from(plain));
    }
}

#[test]
fn a_full_inbox_loses_what_comes_and_the_sender_learns_nothing() {
    let mut switch = switch();
    let sent = |n: u8| frame(address(1), address(0), &[n]);
    let answers: Vec<_> = (0..5).map(|n| switch.send(0, &sent(n)).raw()).collect();
    assert_eq!(answers, [2; 5]);
    assert_eq!(take_all(&mut switch, 1), [0, 1, 2].map(sent));
}

#[test]
fn a_frame_that_is_too_short_or_too_long_reaches_nobody() {
    let mut switch = switch();
    let whole = frame(address(1), address(0), &[7; 28]);
    let long = frame(address(1), address(0), &[7; 29]);
    for sent in [&[], &whole[..11], &long[..]] {
        switch.send(0, sent);
        assert_eq!(switch.inbox(1).unwrap().first(), None);
    }
    switch.send(0, &whole[..12]);
    switch.send(0, &whole);
    assert_eq!(take_all(&mut switch, 1), [&whole[..12], &whole]);
}

#[test]
fn what_is_cleared_is_gone() {
    let mut switch = switch();
    let sent = |n: u8| frame(address(1), address(0), &[n]);
    for n in 0..3 {
        switch.send(0, &sent(n));
    }
    switch.inbox(1).unwrap().clear();
    assert_eq!(switch.inbox(1).unwrap().first(), None);
    switch.send(0, &sent(9));
    assert_eq!(take_all(&mut switch, 1), [sent(9)]);
    assert!(switch.inbox(PORTS).is_none());
}
