// SPDX-License-Identifier: MIT
//! Empty capability slots, for the capabilities a component receives or makes
//! while it runs.
//!
//! A [`SlotTable`] starts with a run of empty slots in the component's own
//! capability space and hands them out one at a time, or several side by side for
//! a system call that makes several objects.  The kind of object a
//! table's slots may hold is part of its type, so a capability to one kind
//! cannot be used, or its slot returned, as another.  The capacity is fixed,
//! and running out is an error the caller sees.  Which slots are free is
//! [`odo_pool`]'s to say.
//!
//! A slot is a value that cannot be copied: it is handed out once and given
//! back once.  What the kernel holds in the slot is the caller's to say, by
//! [`Slot::filled`] and [`Held::emptied`].  Saying it wrongly loses no
//! protection: the kernel checks every capability it is given.

#![forbid(unsafe_code)]

use core::fmt;
use core::marker::PhantomData;

use odo_pool::{Life, Pool};
use odo_types::OdoError;
use sele4n_sys::cap::{Cap, CapObject, CapRights};
use sele4n_types::CPtr;

/// An empty slot, reserved for a capability to an `Obj`.
#[must_use = "a slot that is dropped is lost to its table"]
pub struct Slot<Obj: CapObject> {
    slot: odo_pool::Slot<Obj>,
    address: u64,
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

/// Slots for capabilities to objects of kind `Obj`.
pub struct SlotTable<'a, Obj: CapObject> {
    first: u64,
    pool: Pool<'a, Obj>,
}

impl<'a, Obj: CapObject> SlotTable<'a, Obj> {
    /// A table over the `capacity` consecutive empty slots that start at `first`.
    /// It keeps its state in [`odo_pool::words`]`(capacity)` words of `memory`.
    ///
    /// # Errors
    ///
    /// - [`OdoError::InvalidRange`] if the run is empty, starts at the null
    ///   address, passes the last one or is longer than a pool can be.
    /// - What [`Pool::start`] refuses.
    pub fn new(
        life: &mut Life,
        memory: &'a mut [u64],
        first: CPtr,
        capacity: u32,
    ) -> Result<Self, OdoError> {
        Self::with_runs(life, memory, first, capacity, 1)
    }

    /// A table that can also hand out runs of up to `longest` slots.  It needs
    /// [`odo_pool::words_with_runs`]`(capacity, longest)` words of `memory`.
    ///
    /// Slots taken one at a time can leave no run free, so a table that must
    /// always have a run is kept for runs of one length.
    ///
    /// # Errors
    ///
    /// Those of [`new`](Self::new), and what [`Pool::start_with_runs`] refuses.
    pub fn with_runs(
        life: &mut Life,
        memory: &'a mut [u64],
        first: CPtr,
        capacity: u32,
        longest: u32,
    ) -> Result<Self, OdoError> {
        let first = first.raw();
        let last = u64::from(capacity)
            .checked_sub(1)
            .and_then(|n| first.checked_add(n));
        if first == 0 || last.is_none() {
            return Err(OdoError::InvalidRange);
        }
        let pool = Pool::start_with_runs(life, memory, capacity, longest)?;
        Ok(Self { first, pool })
    }

    /// Takes the free slot with the lowest address.
    ///
    /// # Errors
    ///
    /// [`OdoError::CapacityExhausted`] if every slot is taken.
    pub fn take(&mut self) -> Result<Slot<Obj>, OdoError> {
        let slot = self.pool.take()?;
        Ok(Self::at(self.first, slot))
    }

    /// The slot of the pool, with its address.
    fn at(first: u64, slot: odo_pool::Slot<Obj>) -> Slot<Obj> {
        // `with_runs` checked the last address, so this cannot pass it.
        let address = first.wrapping_add(slot.index().into());
        Slot { slot, address }
    }

    /// Takes `length` free slots with consecutive addresses, for a system call
    /// that fills them in one go, and passes them to `give`, the lowest address
    /// first.  Each is given back by itself.
    ///
    /// # Errors
    ///
    /// What [`Pool::take_run`] refuses.  No slot is taken then.
    pub fn take_run(
        &mut self,
        length: u32,
        mut give: impl FnMut(Slot<Obj>),
    ) -> Result<(), OdoError> {
        let first = self.first;
        self.pool
            .take_run(length, |slot| give(Self::at(first, slot)))
    }

    /// Gives a slot back.
    ///
    /// # Errors
    ///
    /// The slot itself, if it is another table's.
    pub fn give_back(&mut self, slot: Slot<Obj>) -> Result<(), Slot<Obj>> {
        let Slot { slot, address } = slot;
        self.pool
            .release(slot)
            .map_err(|slot| Slot { slot, address })
    }
}

impl<Obj: CapObject> fmt::Debug for SlotTable<'_, Obj> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "SlotTable<{}>({:#x}, {:?})",
            Obj::NAME,
            self.first,
            self.pool
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use odo_pool::{words, words_with_runs};
    use sele4n_sys::cap::{Endpoint, FullRights};

    fn table<'a>(
        life: &mut Life,
        memory: &'a mut [u64],
        first: u64,
        capacity: u32,
    ) -> SlotTable<'a, Endpoint> {
        SlotTable::new(life, memory, CPtr::from(first), capacity).unwrap()
    }

    #[test]
    fn every_slot_is_handed_out_once_and_then_the_table_is_exhausted() {
        let mut memory = [0; words(3).unwrap()];
        let mut t = table(&mut Life::new(0).unwrap(), &mut memory, 16, 3);
        let taken = [(); 3].map(|()| t.take().unwrap().address().raw());
        assert_eq!(taken, [16, 17, 18]);
        assert_eq!(t.take().unwrap_err(), OdoError::CapacityExhausted);
    }

    #[test]
    fn a_slot_given_back_is_handed_out_again() {
        let mut memory = [0; words(2).unwrap()];
        let mut t = table(&mut Life::new(0).unwrap(), &mut memory, 16, 2);
        let first = t.take().unwrap();
        let _second = t.take().unwrap();
        t.give_back(first).unwrap();
        assert_eq!(t.take().unwrap().address().raw(), 16);
        assert!(t.take().is_err());
    }

    #[test]
    fn a_slot_of_another_table_is_refused_and_returned() {
        let mut life = Life::new(0).unwrap();
        let (mut m, mut n) = ([0; words(2).unwrap()], [0; words(2).unwrap()]);
        let mut t = table(&mut life, &mut m, 16, 2);
        let mut other = table(&mut life, &mut n, 18, 2);
        let _taken = t.take().unwrap();
        let stray = other.take().unwrap();
        let stray = t.give_back(stray).unwrap_err();
        assert_eq!(stray.address().raw(), 18);
        assert_eq!(t.take().unwrap().address().raw(), 17);
        other.give_back(stray).unwrap();
        assert_eq!(other.take().unwrap().address().raw(), 18);
    }

    #[test]
    fn a_run_that_is_empty_null_or_past_the_end_is_refused() {
        let mut life = Life::new(0).unwrap();
        let mut memory = [0; words(2).unwrap()];
        let mut new = |first: u64, capacity| {
            SlotTable::<Endpoint>::new(&mut life, &mut memory, CPtr::from(first), capacity)
                .map(drop)
        };
        for (first, capacity) in [(16, 0), (0, 1), (u64::MAX, 2), (16, (1 << 16) + 1)] {
            assert_eq!(new(first, capacity), Err(OdoError::InvalidRange));
        }
        assert_eq!(new(16, 65), Err(OdoError::CapacityExhausted));
        assert_eq!(new(u64::MAX, 1), Ok(()));
    }

    #[test]
    fn a_run_has_consecutive_addresses_or_takes_nothing() {
        let mut memory = [0; words_with_runs(5, 2).unwrap()];
        let life = &mut Life::new(0).unwrap();
        let first = CPtr::from(16);
        let mut t = SlotTable::<Endpoint>::with_runs(life, &mut memory, first, 5, 2).unwrap();
        let _single = t.take().unwrap();
        for expected in [[17, 18], [19, 20]] {
            let mut free = expected.iter();
            t.take_run(2, |slot| {
                assert_eq!(Some(&slot.address().raw()), free.next());
            })
            .unwrap();
            assert_eq!(free.next(), None);
        }
        let refused = |r: Result<(), OdoError>| r.unwrap_err();
        let none = |_| panic!("a slot of a refused run");
        assert_eq!(refused(t.take_run(2, none)), OdoError::CapacityExhausted);
        assert_eq!(refused(t.take_run(3, none)), OdoError::InvalidRange);
    }

    #[test]
    fn a_held_capability_names_its_slot() {
        let mut memory = [0; words(1).unwrap()];
        let mut t = table(&mut Life::new(0).unwrap(), &mut memory, 16, 1);
        let held = t.take().unwrap().filled::<FullRights>();
        assert_eq!(held.cap().cptr().raw(), 16);
        t.give_back(held.emptied()).unwrap();
        assert!(t.take().is_ok());
    }
}
