// SPDX-License-Identifier: MIT
//! The board that a manifest's plan gives.

use odo_core_manifest::{Image, Plan};
use odo_monitor::{Board, Devices, Unclaimed};
use odo_types::LinkAddress;

#[test]
fn a_board_has_what_the_plan_says_and_no_more() {
    let mut plan = Plan {
        kernel: Image {
            item: 1,
            hash: [0; 4],
        },
        initramfs: None,
        command_line: None,
        processors: 3,
        ram: 0x1000_0000,
        console: false,
        ends: true,
        disk: false,
        terminal: false,
        entropy: false,
        sockets: false,
        restarts: true,
        address: 0,
        window: 0,
        hears: false,
        common: 0,
        variables: false,
    };
    let mut board = Board {
        ram: 0x1000_0000,
        processors: 3,
        console: false,
        devices: Devices::default(),
        address: LinkAddress::default(),
        number: 5,
        unclaimed: Unclaimed::Stop,
        restarts: true,
    };
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.console = true;
    plan.disk = true;
    board.console = true;
    board.devices.disk = true;
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.terminal = true;
    board.devices.terminal = true;
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.terminal = false;
    plan.entropy = true;
    board.devices.terminal = false;
    board.devices.entropy = true;
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.entropy = false;
    plan.sockets = true;
    board.devices.entropy = false;
    board.devices.socket = true;
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.entropy = true;
    plan.ends = false;
    plan.address = 0x0605_0403_0202;
    plan.window = 0x40_0000;
    plan.hears = true;
    board.unclaimed = Unclaimed::Abort;
    board.address = LinkAddress::new([2, 2, 3, 4, 5, 6]);
    board.devices = Devices {
        disk: true,
        network: true,
        terminal: false,
        entropy: true,
        socket: true,
        window: 0x40_0000,
        hears: true,
        common: 0,
        variables: false,
    };
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.common = 0x230_0000;
    board.devices.common = 0x230_0000;
    assert_eq!(Board::of(5, &plan), Ok(board));
    plan.variables = true;
    board.devices.variables = true;
    assert_eq!(Board::of(5, &plan), Ok(board));
}
