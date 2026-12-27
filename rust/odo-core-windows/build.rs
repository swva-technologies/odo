// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Windows`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Windows/Impl",
        &[
            Function {
                symbol: "odo_core_windows_screen",
                parameters: &["width", "height"],
            },
            Function {
                symbol: "odo_core_windows_place",
                parameters: &["screen_width", "screen_height", "x", "y", "width", "height"],
            },
            Function {
                symbol: "odo_core_windows_start",
                parameters: &["screen_width", "y"],
            },
            Function {
                symbol: "odo_core_windows_look",
                parameters: &["x", "y", "limit", "place"],
            },
        ],
    );
}
