// SPDX-License-Identifier: GPL-3.0-or-later
//! Empty capability slots, for the capabilities a component receives or makes
//! while it runs.
//!
//! A [`SlotTable`] starts with a run of empty slots in the component's own
//! capability space and hands them out one at a time.  The kind of object a
//! table's slots may hold is part of its type, so a capability to one kind
//! cannot be used, or its slot returned, as another.  The capacity is fixed,
//! and running out is an error the caller sees.
//!
//! A slot is a value that cannot be copied: it is handed out once and given
//! back once.  What the kernel holds in the slot is the caller's to say, by
//! [`Slot::filled`] and [`Held::emptied`].  Saying it wrongly loses no
//! protection: the kernel checks every capability it is given.

#![forbid(unsafe_code)]

use core::fmt;
use core::marker::PhantomData;

use odo_types::OdoError;
use sele4n_sys::cap::{Cap, CapObject, CapRights};
use sele4n_types::CPtr;

/// An empty slot, reserved for a capability to an `Obj`.
#[must_use = "a slot that is dropped is lost to its table"]
pub struct Slot<Obj: CapObject> {
    address: u64,
    object: PhantomData<fn() -> Obj>,
}

impl<Obj: CapObject> Slot<Obj> {
    /// Where the slot is, for the system call that fills it.
    #[inline]
    pub fn address(&self) -> CPtr {
        CPtr::from(self.address)
    }

    /// Records that the kernel put a capability to an `Obj`, with rights
    /// `Rts`, in the slot.
    #[inline]
    pub fn filled<Rts: CapRights>(self) -> Held<Obj, Rts> {
        Held {
            slot: self,
            rights: PhantomData,
        }
    }
}

impl<Obj: CapObject> fmt::Debug for Slot<Obj> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Slot<{}>({:#x})", Obj::NAME, self.address)
    }
}

/// A slot that holds a capability to an `Obj` with rights `Rts`.
#[must_use = "a slot that is dropped is lost to its table"]
pub struct Held<Obj: CapObject, Rts: CapRights> {
    slot: Slot<Obj>,
    rights: PhantomData<fn() -> Rts>,
}

impl<Obj: CapObject, Rts: CapRights> Held<Obj, Rts> {
    /// The capability, for a system call.
    #[inline]
    pub fn cap(&self) -> Cap<Obj, Rts> {
        Cap::from_cptr(self.slot.address())
    }

    /// Records that the capability was deleted or moved out.
    #[inline]
    pub fn emptied(self) -> Slot<Obj> {
        self.slot
    }
}

impl<Obj: CapObject, Rts: CapRights> fmt::Debug for Held<Obj, Rts> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Held({:?})", self.slot)
    }
}

/// `N` slots for capabilities to objects of kind `Obj`.
pub struct SlotTable<Obj: CapObject, const N: usize> {
    first: u64,
    /// The first `count` entries are the addresses of the free slots.
    free: [u64; N],
    count: usize,
    object: PhantomData<fn() -> Obj>,
}

impl<Obj: CapObject, const N: usize> SlotTable<Obj, N> {
    /// A table over the `N` consecutive empty slots that start at `first`.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if the run is empty, starts at the null
    /// address or passes the last one.
    pub fn new(first: CPtr) -> Result<Self, OdoError> {
        let first = first.raw();
        let last = u64::try_from(N)
            .ok()
            .and_then(|n| n.checked_sub(1))
            .and_then(|n| first.checked_add(n))
            .ok_or(OdoError::InvalidRange)?;
        if first == 0 {
            return Err(OdoError::InvalidRange);
        }
        // The lowest address is last, so it is taken first.
        let mut free = [0; N];
        for (entry, address) in free.iter_mut().rev().zip(first..=last) {
            *entry = address;
        }
        Ok(Self {
            first,
            free,
            count: N,
            object: PhantomData,
        })
    }

    /// How many slots are free.
    #[inline]
    pub fn available(&self) -> usize {
        self.count
    }

    /// Takes a free slot.
    ///
    /// # Errors
    ///
    /// [`OdoError::CapacityExhausted`] if every slot is taken.
    pub fn take(&mut self) -> Result<Slot<Obj>, OdoError> {
        let top = self
            .count
            .checked_sub(1)
            .ok_or(OdoError::CapacityExhausted)?;
        let address = *self.free.get(top).ok_or(OdoError::CapacityExhausted)?;
        self.count = top;
        Ok(Slot {
            address,
            object: PhantomData,
        })
    }

    /// Gives a slot back.
    ///
    /// # Errors
    ///
    /// The slot itself, if it is not one of this table's.
    pub fn give_back(&mut self, slot: Slot<Obj>) -> Result<(), Slot<Obj>> {
        let ours = slot
            .address
            .checked_sub(self.first)
            .and_then(|offset| usize::try_from(offset).ok())
            .is_some_and(|offset| offset < N);
        match self.free.get_mut(self.count) {
            Some(entry) if ours => {
                *entry = slot.address;
                self.count += 1;
                Ok(())
            }
            _ => Err(slot),
        }
    }
}

impl<Obj: CapObject, const N: usize> fmt::Debug for SlotTable<Obj, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SlotTable<{}>({} of {N} free)", Obj::NAME, self.count)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sele4n_sys::cap::{Endpoint, FullRights, Notification};

    fn table<const N: usize>(first: u64) -> SlotTable<Endpoint, N> {
        SlotTable::new(CPtr::from(first)).unwrap()
    }

    #[test]
    fn every_slot_is_handed_out_once_and_then_the_table_is_exhausted() {
        let mut t = table::<3>(16);
        let taken = [(); 3].map(|()| t.take().unwrap().address().raw());
        assert_eq!(taken, [16, 17, 18]);
        assert_eq!(t.take().unwrap_err(), OdoError::CapacityExhausted);
        assert_eq!(t.available(), 0);
    }

    #[test]
    fn a_slot_given_back_is_handed_out_again() {
        let mut t = table::<2>(16);
        let first = t.take().unwrap();
        let second = t.take().unwrap();
        t.give_back(first).unwrap();
        assert_eq!(t.take().unwrap().address().raw(), 16);
        t.give_back(second).unwrap();
        assert_eq!(t.available(), 1);
    }

    #[test]
    fn a_slot_of_another_table_is_refused_and_returned() {
        let mut t = table::<2>(16);
        let mut other = table::<2>(18);
        let _taken = t.take().unwrap();
        let stray = other.take().unwrap();
        let stray = t.give_back(stray).unwrap_err();
        assert_eq!(t.available(), 1);
        other.give_back(stray).unwrap();
        assert_eq!(other.available(), 2);
    }

    #[test]
    fn a_full_table_takes_nothing_back() {
        // Two tables over the same slots: a mistake in the component's setup.
        let mut t = table::<1>(16);
        let slot = table::<1>(16).take().unwrap();
        assert!(t.give_back(slot).is_err());
        assert_eq!(t.available(), 1);
    }

    #[test]
    fn a_run_that_is_empty_null_or_past_the_end_is_refused() {
        let refused = |r: Result<(), OdoError>| assert_eq!(r, Err(OdoError::InvalidRange));
        refused(SlotTable::<Notification, 0>::new(CPtr::from(16_u64)).map(drop));
        refused(SlotTable::<Notification, 1>::new(CPtr::from(0_u64)).map(drop));
        refused(SlotTable::<Notification, 2>::new(CPtr::from(u64::MAX)).map(drop));
        assert!(SlotTable::<Notification, 1>::new(CPtr::from(u64::MAX)).is_ok());
    }

    #[test]
    fn a_held_capability_names_its_slot() {
        let mut t = table::<1>(16);
        let held = t.take().unwrap().filled::<FullRights>();
        assert_eq!(held.cap().cptr().raw(), 16);
        t.give_back(held.emptied()).unwrap();
        assert_eq!(t.available(), 1);
    }
}
