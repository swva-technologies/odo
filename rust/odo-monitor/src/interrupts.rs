// SPDX-License-Identifier: MIT
//! The interrupts of a guest's one processor.

use odo_core_distributor::{Distributor, Offer};
use odo_types::{OdoError, VcpuId};

use crate::machine::FIRST;

/// The interrupts a guest has: 32 that belong to its processor, and 32 more.
pub(crate) const INTERRUPTS: u32 = 64;
/// One bank for the processor's own, and one for the rest.
const BANKS: usize = 2;

/// The most offers the processor holds at once: a GIC-400 has four list registers.
const MOST: usize = 4;

/// The guest's half of its interrupt controller, as the kernel keeps it for the processor.
///
/// It holds each interrupt once at most, so an interrupt's number names an offer.
pub trait Interface {
    /// How far the guest has got with an interrupt it was offered.
    fn progress(&self, interrupt: u32) -> Progress;
    /// Offers an interrupt.  The monitor is to have its turn as soon as the guest is done
    /// with it.
    fn offer(&mut self, offer: Offer);
    /// Takes back an offer that the guest has not acknowledged.
    fn take_back(&mut self, interrupt: u32);
    /// Whether the virtual timer, which is hardware, holds its interrupt line up.
    ///
    /// Unless this said so, the timer must still end the guest's turn, or its wait, when it
    /// fires: also if it fired just after this was asked.
    fn virtual_timer(&self) -> bool;
}

/// How far a guest has got with an offer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Progress {
    /// It has not acknowledged it.
    Offered,
    /// It has acknowledged it, and not deactivated it.
    Active,
    /// It has deactivated it.
    Done,
}

/// The distributor, and what the processor holds of it.
#[derive(Clone, Debug)]
pub(crate) struct Interrupts {
    pub(crate) distributor: Distributor<BANKS>,
    /// The first `count` are held, in no order.
    offers: [Offer; MOST],
    /// Which of them the guest has acknowledged.
    active: [bool; MOST],
    count: usize,
}

impl Interrupts {
    /// The controller after reset.
    pub(crate) fn new() -> Result<Self, OdoError> {
        const NOTHING: Offer = Offer {
            interrupt: 0,
            source: VcpuId::new(0),
            priority: 0,
        };
        Ok(Self {
            distributor: Distributor::new(1, INTERRUPTS)?,
            offers: [NOTHING; MOST],
            active: [false; MOST],
            count: 0,
        })
    }

    /// Records what the guest has done with its offers since the last time.
    pub(crate) fn observe(&mut self, interface: &impl Interface) -> Result<(), OdoError> {
        // From the last, because the last takes the place of one that goes.
        for i in (0..self.count).rev() {
            let (Some(offer), Some(active)) = (self.offers.get(i), self.active.get_mut(i)) else {
                continue;
            };
            let progress = interface.progress(offer.interrupt);
            if progress != Progress::Offered && !*active {
                self.distributor
                    .acknowledged(FIRST, offer.interrupt, offer.source)?;
                *active = true;
            }
            if progress == Progress::Done {
                self.distributor.deactivated(FIRST, offer.interrupt)?;
                self.forget(i);
            }
        }
        Ok(())
    }

    /// Makes the processor's offers what the distributor says they are to be: takes back
    /// those that no longer stand, then offers what is most urgent.
    pub(crate) fn offer(&mut self, interface: &mut impl Interface) -> Result<(), OdoError> {
        for i in (0..self.count).rev() {
            if let (Some(offer), Some(false)) = (self.offers.get(i), self.active.get(i)) {
                if self.distributor.takes_back(FIRST, offer)? {
                    interface.take_back(offer.interrupt);
                    self.forget(i);
                }
            }
        }
        // What comes next is never more urgent than what came before, so each place is given
        // away once at most.
        for _ in 0..2 * MOST {
            let held = self.offers.get(..self.count).unwrap_or(&[]);
            let Some(next) = self.distributor.next_offer(FIRST, held)? else {
                break;
            };
            if self.count == MOST {
                let Some(i) = self.less_urgent_than(next) else {
                    break;
                };
                if let Some(offer) = self.offers.get(i) {
                    interface.take_back(offer.interrupt);
                }
                self.forget(i);
            }
            interface.offer(next);
            if let (Some(offer), Some(active)) = (
                self.offers.get_mut(self.count),
                self.active.get_mut(self.count),
            ) {
                (*offer, *active) = (next, false);
                self.count += 1;
            }
        }
        Ok(())
    }

    /// Where the least urgent offer is that the guest has not acknowledged, if it is less
    /// urgent than this one.
    fn less_urgent_than(&self, next: Offer) -> Option<usize> {
        (0..)
            .zip(self.offers.iter().zip(&self.active))
            .filter(|(_, (offer, active))| !**active && offer.priority > next.priority)
            .max_by_key(|(_, (offer, _))| offer.priority)
            .map(|(i, _)| i)
    }

    /// Forgets the offer at place `i`.
    fn forget(&mut self, i: usize) {
        if let Some(last) = self.count.checked_sub(1) {
            self.offers.swap(i, last);
            self.active.swap(i, last);
            self.count = last;
        }
    }
}
