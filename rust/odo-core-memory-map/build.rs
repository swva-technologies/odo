// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.MemoryMap`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/MemoryMap",
        &[
            Function {
                symbol: "odo_core_map_append",
                parameters: &["limit", "base", "size"],
            },
            Function {
                symbol: "odo_core_map_search",
                parameters: &["count"],
            },
            Function {
                symbol: "odo_core_map_narrow",
                parameters: &["search", "base", "address"],
            },
            Function {
                symbol: "odo_core_map_access",
                parameters: &["address", "base", "size", "used_for", "access"],
            },
            Function {
                symbol: "odo_core_map_buffer",
                parameters: &["address", "base", "size", "used_for", "length"],
            },
        ],
    );
}
