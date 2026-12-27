// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Distributor`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Distributor/Impl",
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
                symbol: "odo_core_distributor_received",
                parameters: &["senders", "sent"],
            },
            Function {
                symbol: "odo_core_distributor_risen",
                parameters: &["latch", "line", "edge", "i", "level"],
            },
            Function {
                symbol: "odo_core_distributor_forwarded",
                parameters: &[
                    "block",
                    "pending",
                    "enabled",
                    "active",
                    "targets0",
                    "targets1",
                    "targets2",
                    "targets3",
                    "cpu",
                    "processors",
                ],
            },
            Function {
                symbol: "odo_core_distributor_urgent",
                parameters: &["forwarded", "held", "priorities", "first", "best"],
            },
            Function {
                symbol: "odo_core_distributor_sender",
                parameters: &["senders", "n", "processors"],
            },
            Function {
                symbol: "odo_core_distributor_stale",
                parameters: &[
                    "n",
                    "source",
                    "priority",
                    "forwarded",
                    "priorities",
                    "senders",
                ],
            },
        ],
    );
}
