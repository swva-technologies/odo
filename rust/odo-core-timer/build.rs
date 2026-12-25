// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Timer`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Timer",
        &[
            Function {
                symbol: "odo_core_timer_count",
                parameters: &["system", "offset"],
            },
            Function {
                symbol: "odo_core_timer_read",
                parameters: &["register", "control", "compare", "count"],
            },
            Function {
                symbol: "odo_core_timer_control",
                parameters: &["value"],
            },
            Function {
                symbol: "odo_core_timer_remaining",
                parameters: &["count", "value"],
            },
            Function {
                symbol: "odo_core_timer_line",
                parameters: &["control", "compare", "count"],
            },
            Function {
                symbol: "odo_core_timer_armed",
                parameters: &["control"],
            },
            Function {
                symbol: "odo_core_timer_delay",
                parameters: &["compare", "count"],
            },
        ],
    );
}
