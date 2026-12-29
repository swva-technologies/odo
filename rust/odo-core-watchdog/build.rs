// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Watchdog`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Watchdog/Impl",
        &[
            Function {
                symbol: "odo_core_watchdog_pass_last",
                parameters: &["status", "ticks", "last", "now"],
            },
            Function {
                symbol: "odo_core_watchdog_pass_status",
                parameters: &["status", "ticks", "last", "now"],
            },
            Function {
                symbol: "odo_core_watchdog_write_status",
                parameters: &["register", "value", "status"],
            },
            Function {
                symbol: "odo_core_watchdog_write_ticks",
                parameters: &["register", "value", "ticks"],
            },
            Function {
                symbol: "odo_core_watchdog_write_last",
                parameters: &["register", "value", "status", "ticks", "last", "now"],
            },
            Function {
                symbol: "odo_core_watchdog_read",
                parameters: &["register", "status", "ticks", "last"],
            },
            Function {
                symbol: "odo_core_watchdog_quiet",
                parameters: &["status", "last", "now"],
            },
        ],
    );
}
