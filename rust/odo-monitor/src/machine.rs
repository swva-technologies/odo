// SPDX-License-Identifier: MIT
//! One guest's machine, and the answer to each of its exits.

use odo_core_decode::{exit, DataAbort, Kind};
use odo_core_device_tree::RAM_BASE;
use odo_core_exception::{deliver, Entry, Interrupted, Reason};
use odo_core_memory_map::{MemoryMap, Use};
use odo_core_power::{Call, Outcome, Processors};
use odo_core_system_register::{classify, Answer, IdRegister};
use odo_core_timer::Timer;
use odo_types::{Ipa, OdoError, Untrusted, VcpuId};

use crate::disk::{self, Disk};
use crate::interrupts::{place, Interface, Interrupts};

/// Where the distributor of the guest's interrupt controller is.
pub const DISTRIBUTOR_BASE: Ipa = Ipa::new(0x0800_0000);

/// Where the guest finds its own half of the interrupt controller.  That half is hardware,
/// so the kernel maps the registers of the processor's virtual interface here.
pub const INTERFACE_BASE: Ipa = Ipa::new(0x0801_0000);

/// Where the development console is, if the guest has one.
pub const CONSOLE_BASE: Ipa = Ipa::new(0x0900_0000);

/// Where the registers of the guest's disk are, if it has one.
pub const DISK_BASE: Ipa = Ipa::new(0x0a00_0000);

/// The size of the distributor.
const DISTRIBUTOR_SIZE: u64 = 0x1000;

/// The slots of the devices on the bus.
const CONSOLE: u32 = 0;
const DISTRIBUTOR: u32 = 1;
const DISK: u32 = 2;

/// The regions a guest's address space can have: its RAM and the three devices.
const REGIONS: usize = 4;

/// The interrupts of the virtual and the physical timer, which belong to the processor.
const VIRTUAL_TIMER: u32 = 27;
const PHYSICAL_TIMER: u32 = 30;

/// The disk's interrupt, the second of those that no processor owns.
const DISK_INTERRUPT: u32 = 33;

/// The most processors a guest can have.
pub const MOST_PROCESSORS: usize = 4;

/// The processor that exited, as the kernel shows it.
///
/// It does not run until the monitor has replied, so every value stays what it is.
pub trait Exited: Interface {
    /// The exit's syndrome (`ESR_EL2`).
    fn syndrome(&self) -> Untrusted<u64>;
    /// For an abort, the guest physical address that was accessed.
    fn accessed(&self) -> Untrusted<Ipa>;
    /// The general-purpose register that the syndrome names, or 0 if that is the zero
    /// register.
    fn operand(&self) -> Untrusted<u64>;
    /// The registers that a call to the hypervisor passes its arguments in.
    fn call(&self) -> Call;
    /// What the guest is given an exception from.
    fn interrupted(&self) -> Interrupted;
    /// The hardware's identification register.
    fn identification(&self, register: IdRegister) -> u64;
    /// The system's count now.
    fn count(&self) -> u64;
}

/// Where what the guest prints goes.
pub trait Console {
    /// Takes one byte, which the guest chose.
    fn print(&mut self, byte: u8);
}

/// How the guest goes on.
pub enum Reply {
    /// The monitor has done what the instruction asked for.
    Resume {
        /// What to put in the register that the syndrome names, for a load or a read.
        /// Nothing is written if that is the zero register.
        value: Option<u64>,
        /// How many bytes to move the program counter.
        advance: u8,
    },
    /// A call to the hypervisor returns this in `X0`.
    Return(u64),
    /// Hold the processor until an interrupt is pending for it, report that with
    /// [`Machine::woken`], and let its call return 0 in `X0`.
    Hold,
    /// Start another processor, and return 0 in `X0` to this one.  The other is off: it holds
    /// the interrupts it held when it stopped, and everything else in it is as after a reset.
    Start {
        /// The processor.  Its first [`Machine::settle`] comes after [`Machine::arrived`].
        processor: VcpuId,
        /// Its program counter.  It begins at EL1 with its MMU and caches off and every
        /// interrupt masked.
        entry: Ipa,
        /// Its `X0`.
        context: Untrusted<u64>,
    },
    /// The processor stops until another starts it.  It still has its turn whenever
    /// [`Machine::is_due`] says so.
    Stop,
    /// The guest takes an exception.
    Enter(Entry),
    /// The guest does not go on.
    End(End),
}

/// Why a guest does not go on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// It asked to be switched off, or its last processor switched itself off.
    Shutdown,
    /// It asked to be started again.
    Reset,
    /// It accessed an address where nothing is, and [`Unclaimed::Stop`] says to stop it.
    Unclaimed,
    /// The kernel gave the monitor an exit that is the kernel's to answer, or one that
    /// this machine cannot have.
    Unexpected,
}

/// What an access to an address where nothing is does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unclaimed {
    /// The guest takes an external abort, as on hardware.
    Abort,
    /// The guest stops.
    Stop,
}

/// The machine of one guest, as its monitor keeps it.
#[derive(Clone, Debug)]
pub struct Machine {
    map: MemoryMap<REGIONS>,
    processors: Processors,
    /// The system's count when the guest began.
    start: u64,
    timers: [Timer; MOST_PROCESSORS],
    interrupts: Interrupts,
    disk: Option<disk::Registers>,
    unclaimed: Unclaimed,
}

impl Machine {
    /// A machine with `ram` bytes of RAM and so many processors, of which the first is on,
    /// before its first instruction.  `disk` is the size of its disk in sectors of 512 bytes, if
    /// it has one.  `start` is the system's count, from which the guest counts.
    ///
    /// # Errors
    ///
    /// Why there is no such RAM, or [`OdoError::InvalidRange`] unless it has 1 to
    /// [`MOST_PROCESSORS`] processors.
    pub fn new(
        ram: u64,
        processors: u32,
        console: bool,
        disk: Option<u64>,
        unclaimed: Unclaimed,
        start: u64,
    ) -> Result<Self, OdoError> {
        if usize::try_from(processors).is_ok_and(|count| count > MOST_PROCESSORS) {
            return Err(OdoError::InvalidRange);
        }
        let mut map = MemoryMap::new();
        map.add(Use::Device(DISTRIBUTOR), DISTRIBUTOR_BASE, DISTRIBUTOR_SIZE)?;
        if console {
            map.add(Use::Device(CONSOLE), CONSOLE_BASE, odo_core_console::SIZE)?;
        }
        if disk.is_some() {
            map.add(Use::Device(DISK), DISK_BASE, disk::SIZE)?;
        }
        map.add(Use::Ram, RAM_BASE, ram)?;
        Ok(Self {
            map,
            processors: Processors::new(processors)?,
            start,
            timers: [Timer::new(start); MOST_PROCESSORS],
            interrupts: Interrupts::new(processors)?,
            disk: disk.map(disk::Registers::new).transpose()?,
            unclaimed,
        })
    }

    /// Answers an exit of processor `cpu`.  [`Machine::settle`] comes before that processor
    /// goes on.
    pub fn answer(
        &mut self,
        cpu: VcpuId,
        from: &impl Exited,
        console: &mut impl Console,
        disk: &mut impl Disk,
    ) -> Reply {
        // The guest may ask what became of its interrupts, or change what is to become of them.
        if self.interrupts.observe(cpu, from).is_err() {
            return Reply::End(End::Unexpected);
        }
        // No VM is debugged from outside yet.
        let exit = exit(from.syndrome(), false);
        match exit.kind {
            Kind::DataAbort(abort) => {
                self.data_abort(cpu, abort, exit.advance, from, console, disk)
            }
            Kind::InstructionAbort => self.refuse(from),
            Kind::HypervisorCall => self.power_call(cpu, from.call()),
            Kind::SystemRegister => self.system_register(cpu, exit.advance, from),
            // The guest is told of no firmware beneath it, and an AArch32 program's
            // coprocessor registers are its kernel's to emulate.
            Kind::SecureMonitorCall | Kind::LegacyRegister | Kind::Unknown => undefined(from),
            Kind::Wait | Kind::FpAccess | Kind::SystemError | Kind::Debug => {
                Reply::End(End::Unexpected)
            }
        }
    }

    /// Offers processor `cpu` the interrupts it is to have now.  The kernel calls this whenever
    /// that processor is about to run or to wait, and with its own interface.
    ///
    /// Gives in how many ticks the kernel is to call it again if nothing else happens
    /// before, for the emulated timer; `None` if nothing will change by itself.
    ///
    /// # Errors
    ///
    /// [`OdoError::InvalidRange`] if the guest has no such processor.
    pub fn settle(
        &mut self,
        cpu: VcpuId,
        count: u64,
        interface: &mut impl Interface,
    ) -> Result<Option<u64>, OdoError> {
        self.interrupts.observe(cpu, interface)?;
        let timer = self.timers.get(place(cpu)).ok_or(OdoError::InvalidRange)?;
        let physical = timer.line(count);
        for (interrupt, level) in [
            (VIRTUAL_TIMER, interface.virtual_timer()),
            (PHYSICAL_TIMER, physical),
        ] {
            self.interrupts
                .distributor
                .set_line(cpu, interrupt, level)?;
        }
        if let Some(disk) = &self.disk {
            self.interrupts
                .distributor
                .set_line(cpu, DISK_INTERRUPT, disk.line())?;
        }
        self.interrupts.offer(cpu, interface)?;
        Ok(if physical { None } else { timer.delay(count) })
    }

    /// Whether processor `cpu` is to have its turn: [`Machine::settle`] would change what it is
    /// offered.  The kernel asks this of every other processor after a turn of one, and makes
    /// those that are due leave the guest.
    #[must_use]
    pub fn is_due(&self, cpu: VcpuId) -> bool {
        // A processor that is not there is never due.
        self.interrupts.is_due(cpu).unwrap_or(false)
    }

    /// Processor `cpu` begins, after [`Reply::Start`] named it.
    pub fn arrived(&mut self, cpu: VcpuId) {
        self.processors.arrived(cpu);
    }

    /// Processor `cpu` has an interrupt to take after [`Reply::Hold`].
    pub fn woken(&mut self, cpu: VcpuId) {
        self.processors.woken(cpu);
    }

    /// The disk gave requests back, and the guest's driver is to be told.
    pub fn disk_answered(&mut self) {
        if let Some(disk) = &mut self.disk {
            disk.answered();
        }
    }

    /// The guest's driver broke the rules of the disk's queue.  The disk does nothing more
    /// until the driver resets it.
    pub fn disk_broken(&mut self) {
        if let Some(disk) = &mut self.disk {
            disk.broken();
        }
    }

    /// An access to an address that the guest's address space does not map.
    fn data_abort(
        &mut self,
        cpu: VcpuId,
        abort: DataAbort,
        advance: u8,
        from: &impl Exited,
        console: &mut impl Console,
        disk: &mut impl Disk,
    ) -> Reply {
        // A walk of the guest's own tables, an instruction for the caches, or one that moves
        // more than a register: no device takes these.
        let (false, false, Some(access)) =
            (abort.on_guest_walk, abort.cache_maintenance, abort.access)
        else {
            return self.refuse(from);
        };
        match self.map.access(from.accessed(), access.width, abort.write) {
            Ok(place) if place.used_for() == Use::Device(CONSOLE) => {
                let value = if abort.write {
                    if let Some(byte) = odo_core_console::write(place.offset(), from.operand()) {
                        console.print(byte);
                    }
                    None
                } else {
                    Some(access.loaded(odo_core_console::read(place.offset())))
                };
                Reply::Resume { value, advance }
            }
            Ok(place) if place.used_for() == Use::Device(DISTRIBUTOR) => {
                let offset = Untrusted::new(place.offset());
                let distributor = &mut self.interrupts.distributor;
                let value = if abort.write {
                    distributor
                        .write(cpu, offset, access.width, from.operand())
                        .map(|()| None)
                } else {
                    distributor
                        .read(cpu, offset, access.width)
                        .map(|value| Some(access.loaded(value)))
                };
                match value {
                    Ok(value) => Reply::Resume { value, advance },
                    Err(_) => Reply::End(End::Unexpected),
                }
            }
            Ok(place) if place.used_for() == Use::Device(DISK) => {
                let Some(registers) = &mut self.disk else {
                    return Reply::End(End::Unexpected);
                };
                let value = if abort.write {
                    let (offset, value) = (place.offset(), from.operand());
                    registers.write(&self.map, offset, access.width, value, disk);
                    None
                } else {
                    Some(access.loaded(registers.read(place.offset(), access.width)))
                };
                Reply::Resume { value, advance }
            }
            Ok(_) | Err(_) => self.refuse(from),
        }
    }

    /// An access that nothing answers.
    fn refuse(&self, from: &impl Exited) -> Reply {
        match self.unclaimed {
            Unclaimed::Abort => Reply::Enter(deliver(Reason::Abort, from.interrupted())),
            Unclaimed::Stop => Reply::End(End::Unclaimed),
        }
    }

    /// A call to the hypervisor.
    fn power_call(&mut self, cpu: VcpuId, call: Call) -> Reply {
        match self.processors.call(&self.map, cpu, call) {
            Outcome::Answer(value) => Reply::Return(value),
            Outcome::Suspend => Reply::Hold,
            Outcome::Stop => {
                if let Some(timer) = self.timers.get_mut(place(cpu)) {
                    *timer = Timer::new(self.start);
                }
                if self.processors.all_off() {
                    Reply::End(End::Shutdown)
                } else {
                    Reply::Stop
                }
            }
            Outcome::Shutdown => Reply::End(End::Shutdown),
            Outcome::Reset => Reply::End(End::Reset),
            Outcome::Start {
                target,
                entry,
                context,
            } => Reply::Start {
                processor: target,
                entry,
                context,
            },
        }
    }

    /// A trapped system register.
    fn system_register(&mut self, cpu: VcpuId, advance: u8, from: &impl Exited) -> Reply {
        let Some(timer) = self.timers.get_mut(place(cpu)) else {
            return Reply::End(End::Unexpected);
        };
        let access = classify(from.syndrome());
        let value = match access.answer {
            Answer::Undefined => return undefined(from),
            Answer::Zero => 0,
            Answer::Identification(register) => register.view(from.identification(register)),
            Answer::Timer(register) if access.read => timer.read(register, from.count()),
            Answer::Timer(register) => {
                timer.write(register, from.operand(), from.count());
                0
            }
        };
        Reply::Resume {
            value: access.read.then_some(value),
            advance,
        }
    }
}

/// The guest executed what is undefined to it.
fn undefined(from: &impl Exited) -> Reply {
    Reply::Enter(deliver(Reason::Undefined, from.interrupted()))
}
