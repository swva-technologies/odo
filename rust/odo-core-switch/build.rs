// SPDX-License-Identifier: MIT
//! Links the proved core `Odo.Core.Switch`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Switch/Impl",
        &[Function {
            symbol: "odo_core_switch_delivers",
            parameters: &["flows", "i", "j", "own", "address", "destination", "source"],
        }],
    );
}
