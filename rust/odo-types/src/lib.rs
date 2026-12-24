// SPDX-License-Identifier: GPL-3.0-or-later
//! Typed identifiers and errors shared by every Odo crate.
//!
//! Each type here mirrors a definition in `Odo/Prelude.lean` field for field:
//! identifiers are wrapper structures, never bare integers, so a vCPU index
//! cannot be passed where a VM index is expected and a guest address cannot
//! be confused with a host one.
//!
//! # Safety
//!
//! This crate contains no `unsafe` code (`#![forbid(unsafe_code)]`).

#![no_std]
#![forbid(unsafe_code)]

mod addr;
mod error;
mod ids;

pub use addr::{Ipa, PAGE_SIZE};
pub use error::OdoError;
pub use ids::{VcpuId, VmId};
pub use odo_untrusted::Untrusted;
