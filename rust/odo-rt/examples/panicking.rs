// SPDX-License-Identifier: GPL-3.0-or-later
//! A component that panics, to show that a panic stops it and is reported.

#![cfg_attr(target_os = "none", no_std, no_main)]

odo_rt::entry!(component, stack = 0x1000);

fn component(_argument: u64) {
    #[allow(clippy::panic)]
    {
        panic!("on purpose");
    }
}

#[cfg(not(target_os = "none"))]
fn main() {}
