// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Message`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Message/Impl",
        &[
            Function {
                symbol: "odo_core_message_pack",
                parameters: &["kind", "detail"],
            },
            Function {
                symbol: "odo_core_message_kind",
                parameters: &["info", "first", "second", "third", "fourth"],
            },
            Function {
                symbol: "odo_core_message_detail",
                parameters: &["first"],
            },
        ],
    );
}
