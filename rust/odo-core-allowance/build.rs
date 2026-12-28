// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Allowance`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Allowance/Impl",
        &[
            Function {
                symbol: "odo_core_allowance_grant",
                parameters: &["now", "whole", "wanted", "cost", "burst"],
            },
            Function {
                symbol: "odo_core_allowance_after",
                parameters: &["now", "whole", "granted", "cost"],
            },
            Function {
                symbol: "odo_core_allowance_delay",
                parameters: &["now", "whole", "cost", "burst"],
            },
        ],
    );
}
