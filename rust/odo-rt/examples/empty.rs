// SPDX-License-Identifier: GPL-3.0-or-later
//! The smallest component: it starts, does nothing and stops.

#![cfg_attr(target_os = "none", no_std, no_main)]

odo_rt::entry!(component, stack = 0x1000);

fn component(_argument: u64) {}

#[cfg(not(target_os = "none"))]
fn main() {}
