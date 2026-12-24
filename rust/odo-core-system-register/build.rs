// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.SystemRegister`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

fn main() {
    link(
        "Odo/Core/SystemRegister",
        &[
            Function {
                symbol: "odo_core_sysreg_classify",
                parameters: &["esr"],
            },
            Function {
                symbol: "odo_core_sysreg_view",
                parameters: &["number", "hardware"],
            },
        ],
    );
}
