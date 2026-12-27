// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Console`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Console/Impl",
        &[
            Function {
                symbol: "odo_core_console_read",
                parameters: &["offset"],
            },
            Function {
                symbol: "odo_core_console_write",
                parameters: &["offset", "value"],
            },
        ],
    );
}
