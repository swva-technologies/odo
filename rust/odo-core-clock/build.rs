// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Clock`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Clock/Impl",
        &[
            Function {
                symbol: "odo_core_clock_read",
                parameters: &["offset", "now", "ahead"],
            },
            Function {
                symbol: "odo_core_clock_write",
                parameters: &["offset", "value", "now", "ahead"],
            },
        ],
    );
}
