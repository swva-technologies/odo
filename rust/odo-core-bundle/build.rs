// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Bundle`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Bundle",
        &[
            Function {
                symbol: "odo_core_bundle_items",
                parameters: &["magic", "count", "total", "reserved", "length"],
            },
            Function {
                symbol: "odo_core_bundle_accept",
                parameters: &["lowest", "total", "kind", "offset", "length", "reserved"],
            },
        ],
    );
}
