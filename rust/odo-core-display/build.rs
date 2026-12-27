// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Display`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Display/Impl",
        &[
            Function {
                symbol: "odo_core_display_command",
                parameters: &["queue", "length", "kind", "a", "b", "c", "d"],
            },
            Function {
                symbol: "odo_core_display_fenced",
                parameters: &["length", "kind"],
            },
            Function {
                symbol: "odo_core_display_fits",
                parameters: &["room", "size"],
            },
            Function {
                symbol: "odo_core_display_has",
                parameters: &["size", "corner", "extent"],
            },
            Function {
                symbol: "odo_core_display_target",
                parameters: &["size", "corner"],
            },
            Function {
                symbol: "odo_core_display_last",
                parameters: &["size", "extent", "offset", "total"],
            },
            Function {
                symbol: "odo_core_display_stretch",
                parameters: &["size", "extent"],
            },
            Function {
                symbol: "odo_core_display_run",
                parameters: &["position", "stretch_end", "piece_end"],
            },
        ],
    );
}
