// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Power`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Power",
        &[
            Function {
                symbol: "odo_core_power_argument",
                parameters: &["x0", "x"],
            },
            Function {
                symbol: "odo_core_power_starts",
                parameters: &["x0"],
            },
            Function {
                symbol: "odo_core_power_outcome",
                parameters: &["x0", "x1", "x2", "states", "count", "in_ram"],
            },
            Function {
                symbol: "odo_core_power_next",
                parameters: &["answer", "states", "count", "caller", "target"],
            },
            Function {
                symbol: "odo_core_power_resumed",
                parameters: &["states", "count", "i", "from"],
            },
        ],
    );
}
