// SPDX-License-Identifier: GPL-3.0-or-later
//! The Odo VMM binary.
//!
//! On `aarch64-unknown-none-softfloat` this is a `no_std`, `no_main` seLe4n
//! userspace component entered through `odo-rt`.  On a hosted target it
//! builds as an ordinary program, so the workspace checks, lints and tests
//! on any development machine.

#![cfg_attr(target_os = "none", no_std, no_main)]

use odo_core_guestmem::{GuestMemMap, Region};
use odo_types::{Ipa, OdoError};

/// Upper bound on guest RAM regions per VM.
const MAX_REGIONS: usize = 8;

/// The guest's RAM layout: one 1 GiB bank at the conventional `virt`
/// guest RAM base.  Replaced by the system manifest (`odo-manifest`).
const GUEST_RAM: [(u64, u64); 1] = [(0x4000_0000, 0x4000_0000)];

/// Validates the configured layout into a guest memory map.
fn build_memory_map() -> Result<GuestMemMap<MAX_REGIONS>, OdoError> {
    let mut map = GuestMemMap::new();
    for (base, len) in GUEST_RAM {
        map.insert(Region::new(Ipa::new(base), len)?)?;
    }
    Ok(map)
}

#[cfg(target_os = "none")]
fn vmm_main() -> ! {
    // A layout that fails validation is a configuration error: stop here
    // rather than run a guest on a map nobody checked.
    let _map = build_memory_map();
    loop {
        core::hint::spin_loop();
    }
}

odo_rt::entry!(vmm_main);

#[cfg(not(target_os = "none"))]
fn main() {
    match build_memory_map() {
        Ok(map) => println!(
            "odo-vmm: host build, {} guest RAM region(s) validated",
            map.len()
        ),
        Err(e) => {
            eprintln!("odo-vmm: invalid guest memory layout: {e:?}");
            std::process::exit(1);
        }
    }
}
