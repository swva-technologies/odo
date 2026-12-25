// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Virtqueue`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Virtqueue",
        &[
            Function {
                symbol: "odo_core_virtqueue_waiting",
                parameters: &["size", "published", "taken"],
            },
            Function {
                symbol: "odo_core_virtqueue_admit",
                parameters: &["entry", "size", "seen"],
            },
            Function {
                symbol: "odo_core_virtqueue_check",
                parameters: &["detail", "walk"],
            },
            Function {
                symbol: "odo_core_virtqueue_mark",
                parameters: &["entry", "seen"],
            },
            Function {
                symbol: "odo_core_virtqueue_next",
                parameters: &["detail"],
            },
            Function {
                symbol: "odo_core_virtqueue_slot",
                parameters: &["size", "index"],
            },
            Function {
                symbol: "odo_core_virtqueue_advance",
                parameters: &["index"],
            },
            Function {
                symbol: "odo_core_virtqueue_element",
                parameters: &["head", "written"],
            },
            Function {
                symbol: "odo_core_virtqueue_owe",
                parameters: &["owed"],
            },
            Function {
                symbol: "odo_core_virtqueue_signal",
                parameters: &["named", "asked", "returned", "owed"],
            },
        ],
    );
}
