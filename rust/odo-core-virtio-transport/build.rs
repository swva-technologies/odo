// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.VirtioTransport`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/VirtioTransport",
        &[
            Function {
                symbol: "odo_core_transport_place",
                parameters: &["offset", "width"],
            },
            Function {
                symbol: "odo_core_transport_read",
                parameters: &[
                    "offset", "width", "status", "halves", "turn", "identity", "offered", "limit",
                    "shape",
                ],
            },
            Function {
                symbol: "odo_core_transport_write",
                parameters: &["offset", "value", "old", "status", "halves", "shape"],
            },
            Function {
                symbol: "odo_core_transport_status",
                parameters: &["status", "value", "offered", "required", "taken"],
            },
            Function {
                symbol: "odo_core_transport_area",
                parameters: &["which", "address", "shape", "limit"],
            },
            Function {
                symbol: "odo_core_transport_enable",
                parameters: &["status", "value", "shape", "usable"],
            },
            Function {
                symbol: "odo_core_transport_stops",
                parameters: &["status", "value", "shape"],
            },
            Function {
                symbol: "odo_core_transport_stopped",
                parameters: &["status", "shape"],
            },
            Function {
                symbol: "odo_core_transport_hears",
                parameters: &["status", "shape"],
            },
            Function {
                symbol: "odo_core_transport_signal",
                parameters: &["status", "cause"],
            },
            Function {
                symbol: "odo_core_transport_renew",
                parameters: &["turn"],
            },
            Function {
                symbol: "odo_core_transport_reset",
                parameters: &["turn"],
            },
            Function {
                symbol: "odo_core_transport_line",
                parameters: &["status"],
            },
        ],
    );
}
