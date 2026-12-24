// SPDX-License-Identifier: GPL-3.0-or-later
//! A component that overruns its stack, to show that it faults below its image
//! and overwrites nothing.

#![cfg_attr(target_os = "none", no_std, no_main)]

use core::hint::black_box;

odo_rt::entry!(component, stack = 0x1000);

fn component(argument: u64) {
    black_box(deeper(argument));
}

/// Each call uses at least 256 bytes of stack and none returns before the
/// stack is gone.
fn deeper(depth: u64) -> u64 {
    let used = black_box([depth; 32]);
    if depth == u64::MAX {
        return 0;
    }
    let below = deeper(depth.wrapping_add(1));
    below ^ used.iter().fold(0, |all, word| all ^ word)
}

#[cfg(not(target_os = "none"))]
fn main() {}
