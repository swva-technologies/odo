// SPDX-License-Identifier: GPL-3.0-or-later
//! Values that a guest, or another protection domain, chose.
//!
//! Shell code may move an [`Untrusted`] value and hand it to a proved core.
//! It cannot decide anything from one: the type implements no comparison, no
//! arithmetic, no conversion and no formatting, and its content is private.
//!
//! [`open`] takes the content out.  Only the cores' Rust faces may call it.
//! `odo-types` re-exports the type and not the function, so code that depends
//! on `odo-types` alone cannot name it, and
//! `scripts/check_dependency_policy.py` refuses a dependency on this crate
//! from anything but `odo-types` and the `odo-core-*` faces.
//!
//! # Safety
//!
//! This crate contains no `unsafe` code (`#![forbid(unsafe_code)]`).

#![no_std]
#![forbid(unsafe_code)]

/// A value this protection domain did not choose and has not validated.
///
/// It is deliberately not `Clone`, `Copy`, `Debug`, `Default` or comparable.
#[must_use = "an untrusted value is only useful to a core"]
pub struct Untrusted<T>(T);

impl<T> Untrusted<T> {
    /// Marks a value as untrusted.
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(value)
    }
}

/// Takes the content out, for a core to validate.
#[inline]
pub fn open<T>(value: Untrusted<T>) -> T {
    value.0
}
