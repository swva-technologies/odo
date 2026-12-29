// SPDX-License-Identifier: MIT
//! Runs a guest under Odo's monitor on an emulated board, before seLe4n can.
//!
//! seLe4n does not run guests yet.  This program stands in for it: alone at EL2 on QEMU's
//! `virt` machine, it gives one guest or two their memory and their processors, takes their
//! exits, hands them to `odo-monitor` and does what the monitor replies.  It is a test
//! program and never part of Odo, nothing it does is proved, and it isolates nothing.
//!
//! `scripts/run_test_bench.sh` builds and runs it with the guest `odo-bench-guest`, and
//! `scripts/run_linux_guest.py` with Linux.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
#[cfg(target_os = "none")]
mod described;
#[cfg(target_os = "none")]
mod desktop;
#[cfg(target_os = "none")]
mod disk;
#[cfg(target_os = "none")]
mod entropy;
#[cfg(target_os = "none")]
mod hardware;
#[cfg(target_os = "none")]
mod interrupts;
#[cfg(target_os = "none")]
mod network;
#[cfg(target_os = "none")]
mod queue;
#[cfg(target_os = "none")]
mod shown;
#[cfg(target_os = "none")]
mod sockets;
#[cfg(target_os = "none")]
mod terminal;
#[cfg(target_os = "none")]
mod trace;
#[cfg(target_os = "none")]
mod workplace;

#[cfg(not(target_os = "none"))]
fn main() {
    println!("run scripts/run_test_bench.sh: this program needs the real target");
}
