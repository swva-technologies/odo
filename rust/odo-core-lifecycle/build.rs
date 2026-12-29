// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Lifecycle`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Lifecycle/Impl",
        &[
            Function {
                symbol: "odo_core_lifecycle_asks",
                parameters: &["phase", "event", "restarted"],
            },
            Function {
                symbol: "odo_core_lifecycle_next",
                parameters: &["phase", "event", "restarted", "granted"],
            },
            Function {
                symbol: "odo_core_lifecycle_origin",
                parameters: &["phase", "answer", "from", "since", "now"],
            },
            Function {
                symbol: "odo_core_lifecycle_since",
                parameters: &["answer", "before", "now"],
            },
            Function {
                symbol: "odo_core_lifecycle_starts",
                parameters: &["answer", "before"],
            },
        ],
    );
}
