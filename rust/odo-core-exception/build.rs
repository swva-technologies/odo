// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Exception`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/Exception",
        &[
            Function {
                symbol: "odo_core_exception_vector",
                parameters: &["status", "table"],
            },
            Function {
                symbol: "odo_core_exception_status",
                parameters: &["old", "control"],
            },
            Function {
                symbol: "odo_core_exception_syndrome",
                parameters: &["reason", "esr", "status"],
            },
        ],
    );
}
