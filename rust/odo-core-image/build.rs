// SPDX-License-Identifier: MIT
//! Runs the specification's vector generator and, for the bare-metal target,
//! passes the linker script.  The vectors are never committed, and are made again
//! whenever Lake would build their generator again, so they cannot be older than the
//! specification.

use core::error::Error;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

#[path = "../core-build/lake.rs"]
mod lake;

use lake::lake;

/// The generators of vectors, `tests/<name>Vectors.lean`.
const GENERATORS: &[&str] = &[
    "Console",
    "Decode",
    "Load",
    "Elf",
    "WholeElf",
    "Bundle",
    "WholeBundle",
    "Message",
    "Manifest",
    "WholeManifest",
    "Exit",
    "MemoryMap",
    "WholeMemoryMap",
    "Exception",
    "SystemRegister",
    "Power",
    "WholePower",
    "KernelImage",
    "WholeKernelImage",
    "WholeKernelLoad",
    "DeviceTree",
    "WholeDeviceTree",
    "Display",
    "WholeDisplay",
    "Extent",
    "WholeExtent",
    "Socket",
    "WholeSocket",
    "Focus",
    "WholeFocus",
    "Multiplexer",
    "WholeMultiplexer",
    "Switch",
    "WholeSwitch",
    "Distributor",
    "WholeDistributor",
    "Clock",
    "Allowance",
    "WholeAllowance",
    "Lifecycle",
    "WholeLifecycle",
    "Timer",
    "WholeTimer",
    "VirtioDevice",
    "VirtioInput",
    "WholeVirtioInput",
    "Watchdog",
    "WholeWatchdog",
    "VirtioTransport",
    "WholeVirtioTransport",
    "Virtqueue",
    "WholeVirtqueue",
    "Windows",
    "WholeWindows",
];

/// The cores whose functions are declared in this program too.
const DECLARED: &[&str] = &[
    "ODO_CORE_ALLOWANCE",
    "ODO_CORE_BUNDLE",
    "ODO_CORE_CLOCK",
    "ODO_CORE_DEVICE_TREE",
    "ODO_CORE_DISPLAY",
    "ODO_CORE_DISTRIBUTOR",
    "ODO_CORE_ELF",
    "ODO_CORE_EXCEPTION",
    "ODO_CORE_EXTENT",
    "ODO_CORE_FOCUS",
    "ODO_CORE_KERNEL_IMAGE",
    "ODO_CORE_LIFECYCLE",
    "ODO_CORE_MANIFEST",
    "ODO_CORE_MEMORY_MAP",
    "ODO_CORE_MESSAGE",
    "ODO_CORE_MULTIPLEXER",
    "ODO_CORE_POWER",
    "ODO_CORE_SOCKET",
    "ODO_CORE_SWITCH",
    "ODO_CORE_SYSTEM_REGISTER",
    "ODO_CORE_TIMER",
    "ODO_CORE_VIRTIO_INPUT",
    "ODO_CORE_VIRTIO_TRANSPORT",
    "ODO_CORE_VIRTQUEUE",
    "ODO_CORE_WATCHDOG",
    "ODO_CORE_WINDOWS",
];

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    for input in ["Odo", "tests", "lean-toolchain", "rust/core-build"] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }
    // Builds what the generators import as well.
    let targets: Vec<_> = GENERATORS
        .iter()
        .map(|core| format!("tests.{core}Vectors"))
        .collect();
    let mut build = vec!["build"];
    build.extend(targets.iter().map(String::as_str));
    lake(&root, &build)?;
    for core in GENERATORS {
        fs::write(
            out.join(format!("{}.vectors", core.to_lowercase())),
            vectors(&root, core)?,
        )?;
    }

    // Where each core's build script wrote the declaration of its functions.
    for core in DECLARED {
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

/// What the generator of `core` prints.  Its output is kept in Lake's build
/// directory after Lake's own record of all that went into building the generator,
/// down to the toolchain, and is used again only where that record is the same.
fn vectors(root: &Path, core: &str) -> Result<String, Box<dyn Error>> {
    let build = root.join(".lake/build");
    let record = build.join(format!("lib/lean/tests/{core}Vectors.trace"));
    let record = fs::read_to_string(record)? + "\n";
    let kept = build.join("vectors").join(core);
    if let Ok(kept) = fs::read_to_string(&kept) {
        if let Some(vectors) = kept.strip_prefix(&record) {
            return Ok(vectors.to_owned());
        }
    }
    let generator = format!("tests/{core}Vectors.lean");
    let vectors = lake(root, &["env", "lean", "--run", &generator])?;
    // Moved into place whole, because several builds may run at once.
    fs::create_dir_all(build.join("vectors"))?;
    let new = kept.with_extension(process::id().to_string());
    fs::write(&new, record + &vectors)?;
    fs::rename(new, kept)?;
    Ok(vectors)
}
