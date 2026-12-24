// SPDX-License-Identifier: GPL-3.0-or-later
//! Compiles a proved core and links it into the crate whose build script this
//! is.  Every `odo-core-*` crate uses it:
//!
//! ```ignore
//! #[path = "../core-build/link.rs"]
//! mod link;
//! ```
//!
//! 1. Lake compiles the Lean module to C.
//! 2. The C compiler that ships in Lean's own toolchain compiles that C for
//!    the Rust target, so no other compiler is involved.
//! 3. The same toolchain's linker links the core alone, by `alone.ld`.  That
//!    fails if the core refers to anything outside itself: Lean's runtime, and
//!    with it Lean's allocator, is not there to be found.
//!
//! A core's functions take and return 64-bit words.  [`Function`] produces both
//! the Rust declaration and a C assertion on the function Lean generated, so
//! the two sides of the call cannot disagree.  Only the core's Rust face and
//! `odo-core-image`, which replays the specification against the functions
//! themselves, include it.

use core::error::Error;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "lake.rs"]
mod lake;

use lake::{lake, run};

/// A function a core exports.
pub(crate) struct Function {
    /// The symbol its `@[export]` names.
    pub(crate) symbol: &'static str,
    /// Its parameters' names, each a 64-bit word.
    pub(crate) parameters: &'static [&'static str],
}

impl Function {
    /// Its declaration in Rust.
    fn declaration(&self) -> String {
        format!(
            "    /// The core's function.\n    pub(crate) safe fn {}({}: u64) -> u64;\n",
            self.symbol,
            self.parameters.join(": u64, ")
        )
    }

    /// A C assertion that the generated function has the declared type.
    fn assertion(&self) -> String {
        let symbol = self.symbol;
        let c_type = format!(
            "uint64_t({})",
            vec!["uint64_t"; self.parameters.len()].join(", ")
        );
        format!(
            "_Static_assert(__builtin_types_compatible_p(__typeof__({symbol}), {c_type}), \
             \"{symbol} is not {c_type}\");\n"
        )
    }
}

/// Links the core in the Lean module at `module`, a path under the repository
/// root, and stops the build if that fails.
pub(crate) fn link(module: &str, functions: &[Function]) {
    if let Err(e) = build(module, functions) {
        eprintln!("{e}");
        std::process::exit(1);
    }
}

fn build(module: &str, functions: &[Function]) -> Result<(), Box<dyn Error>> {
    let root = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?)
        .join("../..")
        .canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    let script = root.join("rust/core-build/alone.ld");
    for input in [
        "rust/core-build",
        "Odo",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    ] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }

    let facet = format!("{}:c", module.replace('/', "."));
    lake(&root, &["build", &facet])?;
    let prefix = lake(&root, &["env", "lean", "--print-prefix"])?;
    let toolchain = Path::new(prefix.trim());

    let declarations: String = functions.iter().map(Function::declaration).collect();
    let declaration = out.join("extern.rs");
    println!("cargo::metadata=extern={}", declaration.display());
    fs::write(
        &declaration,
        format!(
            "// SAFETY: a C assertion made from the same signature holds each function to\n\
             // it.  The functions are pure: they take and return machine words, have no\n\
             // precondition and link against nothing, so they can reach no state.\n\
             unsafe extern \"C\" {{\n{declarations}}}\n"
        ),
    )?;
    let source = out.join("core.c");
    let generated = root.join(".lake/build/ir").join(module).with_extension("c");
    let assertions: String = functions.iter().map(Function::assertion).collect();
    fs::write(
        &source,
        format!("#include \"{}\"\n{assertions}", generated.display()),
    )?;

    let object = out.join("core.o");
    run(Command::new(toolchain.join("bin/clang"))
        .args(target_flags(&env::var("TARGET")?)?)
        .args([
            "-std=c11",
            "-O2",
            "-ffreestanding",
            "-nostdinc",
            "-ffunction-sections",
        ])
        .arg("-isystem")
        .arg(toolchain.join("include/clang"))
        .arg("-isystem")
        .arg(toolchain.join("include"))
        .arg("-c")
        .arg(&source)
        .arg("-o")
        .arg(&object))?;
    run(Command::new(toolchain.join("bin/ld.lld"))
        .arg("--gc-sections")
        .args(
            functions
                .iter()
                .map(|f| format!("--undefined={}", f.symbol)),
        )
        .arg("-T")
        .arg(&script)
        .arg("-o")
        .arg(out.join("alone.elf"))
        .arg(&object))
    .map_err(|e| format!("the core {module} does not stand alone: {e}"))?;

    let library = format!("{}_lean", module.replace('/', "_").to_lowercase());
    let archive = out.join(format!("lib{library}.a"));
    if archive.exists() {
        fs::remove_file(&archive)?;
    }
    run(Command::new(toolchain.join("bin/llvm-ar"))
        .arg("rcs")
        .arg(&archive)
        .arg(&object))?;
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static={library}");
    Ok(())
}

/// The compiler flags that match a Rust target's code generation.
fn target_flags(target: &str) -> Result<&'static [&'static str], String> {
    match target {
        "aarch64-unknown-none-softfloat" => Ok(&[
            "--target=aarch64-unknown-none",
            "-mgeneral-regs-only",
            "-mstrict-align",
        ]),
        "aarch64-unknown-linux-gnu" => Ok(&["--target=aarch64-unknown-linux-gnu", "-fPIC"]),
        "x86_64-unknown-linux-gnu" => Ok(&["--target=x86_64-unknown-linux-gnu", "-fPIC"]),
        other => Err(format!("no compiler flags are recorded for {other}")),
    }
}
