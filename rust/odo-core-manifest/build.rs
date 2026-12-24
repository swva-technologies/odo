// SPDX-License-Identifier: GPL-3.0-or-later
//! Links the proved core `Odo.Core.Manifest`.

#[path = "../core-build/link.rs"]
mod link;

use link::{link, Function};

/// The core's functions and their parameters.
const FUNCTIONS: [(&str, &[&str]); 12] = [
    ("odo_core_manifest_begin", &["magic", "length"]),
    (
        "odo_core_manifest_table",
        &["table", "start", "count", "length"],
    ),
    ("odo_core_manifest_domain", &["domains", "label", "reach"]),
    (
        "odo_core_manifest_flow",
        &["label", "reach", "other", "other_label"],
    ),
    ("odo_core_manifest_image", &["lowest", "item"]),
    (
        "odo_core_manifest_program",
        &[
            "used", "domains", "images", "domain", "image", "core", "priority", "budget", "period",
        ],
    ),
    (
        "odo_core_manifest_machine",
        &["lowest", "programs", "images", "monitor", "image", "flags"],
    ),
    (
        "odo_core_manifest_vcpu",
        &[
            "used", "machines", "machine", "core", "priority", "budget", "period",
        ],
    ),
    (
        "odo_core_manifest_region",
        &[
            "lowest", "programs", "machines", "base", "length", "usage", "guest", "owner",
        ],
    ),
    (
        "odo_core_manifest_share",
        &[
            "lowest",
            "programs",
            "regions",
            "region",
            "program",
            "write",
            "usage",
            "guest",
            "flags",
            "owner_label",
            "label",
        ],
    ),
    (
        "odo_core_manifest_interrupt",
        &["lowest", "programs", "machines", "number", "guest", "owner"],
    ),
    (
        "odo_core_manifest_channel",
        &[
            "lowest",
            "programs",
            "source",
            "target",
            "signal",
            "source_label",
            "target_label",
        ],
    ),
];

fn main() {
    link(
        "Odo/Core/Manifest",
        &FUNCTIONS.map(|(symbol, parameters)| Function { symbol, parameters }),
    );
}
