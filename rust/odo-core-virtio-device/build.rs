// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.VirtioDevice`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/VirtioDevice/Impl",
        &[
            Function {
                symbol: "odo_core_device_configuration",
                parameters: &["offset", "size", "word"],
            },
            Function {
                symbol: "odo_core_device_block",
                parameters: &["capacity", "kind", "sector", "readable", "writable"],
            },
        ],
    );
}
