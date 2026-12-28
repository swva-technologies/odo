// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.DeviceTree`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/DeviceTree/Impl",
        &[
            Function {
                symbol: "odo_core_device_tree_length",
                parameters: &[
                    "processors",
                    "text",
                    "console",
                    "disk",
                    "network",
                    "window",
                    "hears",
                    "common",
                ],
            },
            Function {
                symbol: "odo_core_device_tree_fits",
                parameters: &[
                    "ram", "start", "stop", "disk", "network", "window", "hears", "common",
                ],
            },
            Function {
                symbol: "odo_core_device_tree_word",
                parameters: &[
                    "n",
                    "processors",
                    "text",
                    "ram",
                    "start",
                    "stop",
                    "console",
                    "disk",
                    "network",
                    "window",
                    "hears",
                    "common",
                ],
            },
        ],
    );
}
