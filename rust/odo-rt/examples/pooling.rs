// SPDX-License-Identifier: GPL-3.0-or-later
//! A component that hands out capability slots, takes them back and refuses a
//! stale ticket.  It returns if every answer was right and panics if one was not.

#![cfg_attr(target_os = "none", no_std, no_main)]

use odo_pool::{words, Life, Pool};
use odo_rt::slots::SlotTable;
use odo_types::{OdoError, Untrusted};
use sele4n_sys::cap::Endpoint;
use sele4n_types::CPtr;

odo_rt::entry!(component, stack = 0x2000);

/// More than the core keeps in one word.
const SLOTS: u32 = 100;

fn component(argument: u64) {
    // No more than the 48 bits that a life's number has.
    assert!(pooling(argument >> 16).is_ok());
}

fn pooling(life: u64) -> Result<(), OdoError> {
    let mut life = Life::new(life)?;
    let mut memory = [u64::MAX; words(100)];
    let mut table = SlotTable::<Endpoint>::new(&mut life, &mut memory, CPtr::from(16), SLOTS)?;
    for address in 16..116 {
        let slot = table.take()?;
        assert!(slot.address().raw() == address);
    }
    assert!(table.take().is_err());

    let mut memory = [u64::MAX; words(2)];
    let mut pool = Pool::<()>::start(&mut life, &mut memory, 2)?;
    let slot = pool.take()?;
    let ticket = slot.ticket().to_words();
    assert!(pool.resolve(Untrusted::new(ticket)) == Ok(0));
    assert!(pool.release(slot).is_ok());
    assert!(pool.take()?.index() == 0);
    assert!(pool.resolve(Untrusted::new(ticket)).is_err());
    Ok(())
}

#[cfg(not(target_os = "none"))]
fn main() {
    component(1 << 16);
}
