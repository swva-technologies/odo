// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Multiplexer`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Multiplexer/Impl",
        &[
            Function {
                symbol: "odo_core_multiplexer_clean",
                parameters: &["escape", "byte"],
            },
            Function {
                symbol: "odo_core_multiplexer_place",
                parameters: &["focus", "stream"],
            },
            Function {
                symbol: "odo_core_multiplexer_hear",
                parameters: &["focus", "machines", "byte"],
            },
        ],
    );
}
