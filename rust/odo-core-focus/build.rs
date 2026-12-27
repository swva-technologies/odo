// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Focus`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Focus/Impl",
        &[
            Function {
                symbol: "odo_core_focus_key",
                parameters: &["code", "down", "held", "told", "first", "second"],
            },
            Function {
                symbol: "odo_core_focus_mark",
                parameters: &["code", "down", "word"],
            },
            Function {
                symbol: "odo_core_focus_differs",
                parameters: &["before", "now"],
            },
        ],
    );
}
