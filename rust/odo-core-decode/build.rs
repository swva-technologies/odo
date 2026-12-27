// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Decode`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Decode/Impl",
        &[
            Function {
                symbol: "odo_core_decode",
                parameters: &["esr"],
            },
            Function {
                symbol: "odo_core_exit",
                parameters: &["esr", "debugged"],
            },
            Function {
                symbol: "odo_core_loaded",
                parameters: &["size", "signed", "wide", "value"],
            },
        ],
    );
}
