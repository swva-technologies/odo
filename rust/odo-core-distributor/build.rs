// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Distributor`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Distributor",
        &[
            Function {
                symbol: "odo_core_distributor_register",
                parameters: &["offset", "bytes"],
            },
            Function {
                symbol: "odo_core_distributor_type",
                parameters: &["blocks", "processors"],
            },
            Function {
                symbol: "odo_core_distributor_read",
                parameters: &["code", "word", "cpu", "processors"],
            },
            Function {
                symbol: "odo_core_distributor_pending",
                parameters: &["block", "latch", "line", "edge", "senders0", "senders1"],
            },
            Function {
                symbol: "odo_core_distributor_write",
                parameters: &["code", "word", "value", "processors"],
            },
            Function {
                symbol: "odo_core_distributor_recipients",
                parameters: &["value", "cpu", "processors"],
            },
            Function {
                symbol: "odo_core_distributor_put",
                parameters: &["word", "i", "value"],
            },
            Function {
                symbol: "odo_core_distributor_risen",
                parameters: &["latch", "line", "edge", "i", "level"],
            },
        ],
    );
}
