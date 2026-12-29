// SPDX-License-Identifier: MIT
//! Passes each program its linker script, for the bare-metal target.

use core::error::Error;
use std::env;
use std::path::PathBuf;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    for (program, script) in [
        ("odo-bench", "bench.ld"),
        ("odo-bench-guest", "guest.ld"),
        ("odo-bench-hostile", "guest.ld"),
        ("odo-bench-init", "init.ld"),
    ] {
        let script = here.join(script);
        println!("cargo::rerun-if-changed={}", script.display());
        if env::var("CARGO_CFG_TARGET_OS")? == "none" {
            println!("cargo::rustc-link-arg-bin={program}=-T{}", script.display());
        }
    }
    // Where RAM goes on after the pools of all devices there are.
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bin=odo-bench-hostile=--defsym=__begins=0x42200000");
    }
    Ok(())
}
