// SPDX-License-Identifier: GPL-3.0-or-later
//! Rust face of the proved core of the interrupt distributor,
//! `Odo.Core.Distributor`.
//!
//! A guest's interrupt controller is a `GICv2`.  [`Distributor`] is the half of it
//! that every processor shares: which interrupts are enabled, pending and active,
//! how urgent each is and where it goes.  Interrupts are kept 32 to a bank of
//! words, in an array whose size the caller fixes, so an access changes one word.
//!
//! `Odo.Refinement.Distributor` states the calls each function here makes, as
//! `readAt`, `writeAt`, `lineTo`, `acknowledge` and `deactivate`, and proves that
//! they do what `Odo.Spec.Distributor` says.  `odo-core-image` replays whole runs
//! of accesses and events through this face.

#![no_std]

use odo_core_decode::Width;
use odo_types::{OdoError, VcpuId};
use odo_untrusted::{open, Untrusted};

/// The linked core, declared by the build script.
#[allow(unsafe_code)]
mod linked {
    include!(concat!(env!("OUT_DIR"), "/extern.rs"));
}

/// How many interrupts a bank holds.
const TO_A_BANK: u32 = 32;

/// What `GICD_IIDR` reads: revision 0 of variant 0, by Arm.
const IMPLEMENTER: u64 = 0x43b;

/// The words of a bank.  The core's own description says what each holds.
type Bank = [u64; 13];

/// Where a bank keeps who is latched pending, whose line is up, who is active,
/// who is edge-triggered and the first of who sent what.
const LATCH: usize = 1;
const LINE: usize = 2;
const ACTIVE: usize = 3;
const EDGE: usize = 4;
const SENDERS: usize = 9;

/// The interrupt distributor of one guest, in `BANKS` banks of 32 interrupts: one
/// for each processor's own 32, and one for each 32 that they share.
#[derive(Clone, Debug)]
pub struct Distributor<const BANKS: usize> {
    banks: [Bank; BANKS],
    enabled: bool,
    processors: u64,
    blocks: u64,
}

impl<const BANKS: usize> Distributor<BANKS> {
    /// The most processors a `GICv2` serves.
    pub const MOST_PROCESSORS: u32 = 8;

    /// The most interrupts it has.
    pub const MOST_INTERRUPTS: u32 = 1024;

    /// The distributor after reset.  `interrupts` counts the 32 that each
    /// processor has to itself.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] unless there are 1 to [`Self::MOST_PROCESSORS`]
    /// processors, `interrupts` is a multiple of 32 from 32 to
    /// [`Self::MOST_INTERRUPTS`], and `BANKS` has room for them.
    pub fn new(processors: u32, interrupts: u32) -> Result<Self, OdoError> {
        let blocks = interrupts / TO_A_BANK;
        if !(1..=Self::MOST_PROCESSORS).contains(&processors)
            || !(TO_A_BANK..=Self::MOST_INTERRUPTS).contains(&interrupts)
            || !interrupts.is_multiple_of(TO_A_BANK)
        {
            return Err(OdoError::InvalidRange);
        }
        let mut banks = [[0; 13]; BANKS];
        let needed =
            usize::try_from(processors + blocks - 1).map_err(|_| OdoError::InvalidRange)?;
        let own = usize::try_from(processors).map_err(|_| OdoError::InvalidRange)?;
        // The interrupts one processor sends another are always enabled, and
        // edge-triggered.
        for [enabled, _, _, _, edge, ..] in banks
            .get_mut(..needed)
            .and_then(|banks| banks.get_mut(..own))
            .ok_or(OdoError::InvalidRange)?
        {
            *enabled = 0xffff;
            *edge = 0xffff;
        }
        Ok(Self {
            banks,
            enabled: false,
            processors: processors.into(),
            blocks: blocks.into(),
        })
    }

    /// What processor `cpu` reads.  A reserved access reads 0.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn read(&self, cpu: VcpuId, offset: Untrusted<u64>, width: Width) -> Result<u64, OdoError> {
        let cpu = self.processor(cpu)?;
        let code = linked::odo_core_distributor_register(open(offset), bytes(width));
        let [kind, _, block, word, ..] = code.to_le_bytes();
        Ok(match kind {
            1 => self.enabled.into(),
            2 => linked::odo_core_distributor_type(self.blocks, self.processors),
            3 => IMPLEMENTER,
            _ => match self.bank(cpu, block.into()) {
                None => 0,
                Some([_, latch, line, _, edge, _, _, _, _, first, second, ..]) if kind == 5 => {
                    linked::odo_core_distributor_pending(
                        block.into(),
                        *latch,
                        *line,
                        *edge,
                        *first,
                        *second,
                    )
                }
                Some(bank) => {
                    let word = bank.get(usize::from(word)).copied().unwrap_or(0);
                    linked::odo_core_distributor_read(code, word, cpu, self.processors)
                }
            },
        })
    }

    /// Processor `cpu` writes.  A reserved access changes nothing.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor.
    pub fn write(
        &mut self,
        cpu: VcpuId,
        offset: Untrusted<u64>,
        width: Width,
        value: Untrusted<u64>,
    ) -> Result<(), OdoError> {
        let cpu = self.processor(cpu)?;
        let value = open(value);
        let code = linked::odo_core_distributor_register(open(offset), bytes(width));
        let [kind, _, block, word, ..] = code.to_le_bytes();
        match kind {
            0 => {}
            1 => self.enabled = value % 2 == 1,
            10 => self.send(cpu, value),
            _ => {
                let processors = self.processors;
                if let Some(word) = self
                    .bank_mut(cpu, block.into())
                    .and_then(|bank| bank.get_mut(usize::from(word)))
                {
                    *word = linked::odo_core_distributor_write(code, *word, value, processors);
                }
            }
        }
        Ok(())
    }

    /// Processor `cpu` writes `value` to the register that interrupts other
    /// processors.
    fn send(&mut self, cpu: u64, value: u64) {
        let interrupt = value % 16;
        let recipients = linked::odo_core_distributor_recipients(value, cpu, self.processors);
        for recipient in 0..self.processors {
            if recipients >> recipient & 1 == 1 {
                self.put_sender(recipient, interrupt, cpu, 1);
            }
        }
    }

    /// Records in processor `cpu`'s bank whether `sender` sent it `interrupt`,
    /// which is below 16.
    fn put_sender(&mut self, cpu: u64, interrupt: u64, sender: u64, sent: u64) {
        let word = if interrupt < 8 { SENDERS } else { SENDERS + 1 };
        if let Some(word) = self.bank_mut(cpu, 0).and_then(|bank| bank.get_mut(word)) {
            *word = linked::odo_core_distributor_put(*word, 8 * (interrupt % 8) + sender, sent);
        }
    }

    /// A device moves the line of an interrupt; `cpu` says whose, if it is one of
    /// the 32 that each processor has to itself.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor or interrupt.
    pub fn set_line(&mut self, cpu: VcpuId, interrupt: u32, level: bool) -> Result<(), OdoError> {
        let (_, bank, i) = self.interrupt(cpu, interrupt)?;
        bank[LATCH] = linked::odo_core_distributor_risen(
            bank[LATCH],
            bank[LINE],
            bank[EDGE],
            i,
            level.into(),
        );
        bank[LINE] = linked::odo_core_distributor_put(bank[LINE], i, level.into());
        Ok(())
    }

    /// Processor `cpu` acknowledged an interrupt, which `source` sent if it is
    /// below 16: it is active, and no longer latched.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor or interrupt.
    pub fn acknowledged(
        &mut self,
        cpu: VcpuId,
        interrupt: u32,
        source: VcpuId,
    ) -> Result<(), OdoError> {
        let (cpu, bank, i) = self.interrupt(cpu, interrupt)?;
        bank[ACTIVE] = linked::odo_core_distributor_put(bank[ACTIVE], i, 1);
        bank[LATCH] = linked::odo_core_distributor_put(bank[LATCH], i, 0);
        if interrupt < 16 && source.raw() < Self::MOST_PROCESSORS {
            self.put_sender(cpu, i, source.raw().into(), 0);
        }
        Ok(())
    }

    /// Processor `cpu` deactivated an interrupt.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if there is no such processor or interrupt.
    pub fn deactivated(&mut self, cpu: VcpuId, interrupt: u32) -> Result<(), OdoError> {
        let (_, bank, i) = self.interrupt(cpu, interrupt)?;
        bank[ACTIVE] = linked::odo_core_distributor_put(bank[ACTIVE], i, 0);
        Ok(())
    }

    /// A processor that exists.
    fn processor(&self, cpu: VcpuId) -> Result<u64, OdoError> {
        let cpu = u64::from(cpu.raw());
        if cpu < self.processors {
            Ok(cpu)
        } else {
            Err(OdoError::InvalidRange)
        }
    }

    /// Where the bank is that holds `cpu`'s copy of a block of 32 interrupts, if
    /// there is such a block.  The processors' own come first.
    fn place(&self, cpu: u64, block: u64) -> Option<usize> {
        if block >= self.blocks {
            return None;
        }
        usize::try_from(match block {
            0 => cpu,
            _ => self.processors + block - 1,
        })
        .ok()
    }

    /// The bank there.
    fn bank(&self, cpu: u64, block: u64) -> Option<&Bank> {
        self.banks.get(self.place(cpu, block)?)
    }

    /// The bank there, to change.
    fn bank_mut(&mut self, cpu: u64, block: u64) -> Option<&mut Bank> {
        let place = self.place(cpu, block)?;
        self.banks.get_mut(place)
    }

    /// The processor, the bank of an interrupt and its place there.
    fn interrupt(
        &mut self,
        cpu: VcpuId,
        interrupt: u32,
    ) -> Result<(u64, &mut Bank, u64), OdoError> {
        let cpu = self.processor(cpu)?;
        let bank = self
            .bank_mut(cpu, u64::from(interrupt / TO_A_BANK))
            .ok_or(OdoError::InvalidRange)?;
        Ok((cpu, bank, u64::from(interrupt % TO_A_BANK)))
    }
}

/// How many bytes an access moves.
#[inline]
fn bytes(width: Width) -> u64 {
    match width {
        Width::Byte => 1,
        Width::Half => 2,
        Width::Word => 4,
        Width::Double => 8,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIRST: VcpuId = VcpuId::new(0);
    const SECOND: VcpuId = VcpuId::new(1);

    /// Two processors and 64 interrupts.
    fn two() -> Distributor<3> {
        Distributor::new(2, 64).unwrap()
    }

    fn read<const N: usize>(d: &Distributor<N>, cpu: VcpuId, offset: u64) -> u64 {
        d.read(cpu, Untrusted::new(offset), Width::Word).unwrap()
    }

    fn write<const N: usize>(d: &mut Distributor<N>, cpu: VcpuId, offset: u64, value: u64) {
        d.write(
            cpu,
            Untrusted::new(offset),
            Width::Word,
            Untrusted::new(value),
        )
        .unwrap();
    }

    #[test]
    fn sizes_that_do_not_fit_are_refused() {
        assert!(Distributor::<3>::new(2, 96).is_err());
        assert!(Distributor::<1>::new(2, 32).is_err());
        assert!(Distributor::<0>::new(1, 32).is_err());
        assert!(Distributor::<64>::new(0, 64).is_err());
        assert!(Distributor::<64>::new(9, 64).is_err());
        assert!(Distributor::<64>::new(1, 0).is_err());
        assert!(Distributor::<64>::new(1, 33).is_err());
        assert!(Distributor::<64>::new(1, 1056).is_err());
        assert!(Distributor::<39>::new(8, 1024).is_ok());
    }

    #[test]
    fn a_device_interrupt_is_pending_until_acknowledged() {
        let mut d = two();
        write(&mut d, FIRST, 0x104, 1 << 8);
        assert_eq!(read(&d, SECOND, 0x184), 1 << 8);
        // Level-sensitive: pending while its line is up.
        d.set_line(FIRST, 40, true).unwrap();
        assert_eq!(read(&d, SECOND, 0x204), 1 << 8);
        d.acknowledged(FIRST, 40, FIRST).unwrap();
        assert_eq!(
            (read(&d, FIRST, 0x204), read(&d, FIRST, 0x304)),
            (1 << 8, 1 << 8)
        );
        d.set_line(FIRST, 40, false).unwrap();
        d.deactivated(FIRST, 40).unwrap();
        assert_eq!((read(&d, FIRST, 0x204), read(&d, FIRST, 0x304)), (0, 0));
        // Edge-triggered: pending until it is acknowledged.
        write(&mut d, FIRST, 0xc08, 2 << 16);
        d.set_line(FIRST, 40, true).unwrap();
        d.set_line(FIRST, 40, false).unwrap();
        assert_eq!(read(&d, FIRST, 0x204), 1 << 8);
        d.acknowledged(SECOND, 40, FIRST).unwrap();
        assert_eq!(read(&d, FIRST, 0x204), 0);
    }

    #[test]
    fn a_processor_interrupts_another() {
        let mut d = two();
        // Interrupt 3, to everyone but the sender.
        write(&mut d, FIRST, 0xf00, 1 << 24 | 3);
        assert_eq!(
            (read(&d, FIRST, 0x200), read(&d, SECOND, 0x200)),
            (0, 1 << 3)
        );
        assert_eq!(read(&d, SECOND, 0xf20), 1 << 24);
        d.acknowledged(SECOND, 3, FIRST).unwrap();
        assert_eq!(read(&d, SECOND, 0x200), 0);
    }

    #[test]
    fn who_and_what_is_not_there_is_refused() {
        let mut d = two();
        let other = VcpuId::new(2);
        assert!(d.read(other, Untrusted::new(0), Width::Word).is_err());
        assert!(d
            .write(other, Untrusted::new(0), Width::Word, Untrusted::new(1))
            .is_err());
        assert!(d.set_line(FIRST, 64, true).is_err());
        assert!(d.acknowledged(other, 40, FIRST).is_err());
        assert!(d.deactivated(FIRST, u32::MAX).is_err());
    }
}
