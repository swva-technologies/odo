// SPDX-License-Identifier: GPL-3.0-or-later
//! Runs the specification's vector generator and, for the bare-metal target,
//! passes the linker script.  The vectors are made in every build and never
//! committed, so they cannot be older than the specification.

use core::error::Error;
use std::env;
use std::fs;
use std::path::PathBuf;

#[path = "../core-build/lake.rs"]
mod lake;

use lake::lake;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    for input in ["Odo", "tests", "lean-toolchain", "rust/core-build"] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }
    for core in [
        "Decode",
        "Elf",
        "WholeElf",
        "Bundle",
        "WholeBundle",
        "Message",
        "Manifest",
        "WholeManifest",
        "Sha256",
        "WholeSha256",
        "Exit",
        "MemoryMap",
        "WholeMemoryMap",
        "Exception",
        "SystemRegister",
        "Power",
        "WholePower",
        "KernelImage",
        "WholeKernelImage",
        "DeviceTree",
        "WholeDeviceTree",
        "Distributor",
        "WholeDistributor",
    ] {
        // Builds what the generator imports as well.
        lake(&root, &["build", &format!("tests.{core}Vectors")])?;
        let generator = format!("tests/{core}Vectors.lean");
        let vectors = lake(&root, &["env", "lean", "--run", &generator])?;
        fs::write(
            out.join(format!("{}.vectors", core.to_lowercase())),
            vectors,
        )?;
    }

    // Where each core's build script wrote the declaration of its functions.
    for core in [
        "ODO_CORE_BUNDLE",
        "ODO_CORE_DEVICE_TREE",
        "ODO_CORE_DISTRIBUTOR",
        "ODO_CORE_ELF",
        "ODO_CORE_EXCEPTION",
        "ODO_CORE_KERNEL_IMAGE",
        "ODO_CORE_MANIFEST",
        "ODO_CORE_MEMORY_MAP",
        "ODO_CORE_MESSAGE",
        "ODO_CORE_POWER",
        "ODO_CORE_SHA256",
        "ODO_CORE_SYSTEM_REGISTER",
    ] {
        let declaration = env::var(format!("DEP_{core}_EXTERN"))?;
        println!("cargo::rustc-env={core}_EXTERN={declaration}");
    }

    let script = here.join("image.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
    }
    Ok(())
}
