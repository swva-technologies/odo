// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.VirtioInput`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/VirtioInput/Impl",
        &[
            Function {
                symbol: "odo_core_input_configuration",
                parameters: &["device", "question", "n"],
            },
            Function {
                symbol: "odo_core_input_question",
                parameters: &["question", "offset", "size", "value"],
            },
            Function {
                symbol: "odo_core_input_event",
                parameters: &["device", "kind", "code", "value"],
            },
        ],
    );
}
