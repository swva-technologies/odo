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

/// Where the development console is, if the guest has one.
pub const CONSOLE_BASE: Ipa = Ipa::new(0x0900_0000);

/// The console's slot on the bus.
const CONSOLE: u32 = 0;

/// The regions a guest's address space can have: its RAM and the console.
const REGIONS: usize = 2;

/// The one processor.
const FIRST: VcpuId = VcpuId::new(0);

/// The processor that exited, as the kernel shows it.
///
/// It does not run until the monitor has replied, so every value stays what it is.
pub trait Exited {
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
    timer: Timer,
    unclaimed: Unclaimed,
}

impl Machine {
    /// A machine with `ram` bytes of RAM, before its first instruction.  `start` is the
    /// system's count, from which the guest counts.
    ///
    /// # Errors
    ///
    /// Why there is no such RAM.
    pub fn new(
        ram: u64,
        console: bool,
        unclaimed: Unclaimed,
        start: u64,
    ) -> Result<Self, OdoError> {
        let mut map = MemoryMap::new();
        if console {
            map.add(Use::Device(CONSOLE), CONSOLE_BASE, odo_core_console::SIZE)?;
        }
        map.add(Use::Ram, RAM_BASE, ram)?;
        Ok(Self {
            map,
            processors: Processors::new(1)?,
            timer: Timer::new(start),
            unclaimed,
        })
    }

    /// Answers an exit of the guest's processor.
    pub fn answer(&mut self, from: &impl Exited, console: &mut impl Console) -> Reply {
        // No VM is debugged from outside yet.
        let exit = exit(from.syndrome(), false);
        match exit.kind {
            Kind::DataAbort(abort) => self.data_abort(abort, exit.advance, from, console),
            Kind::InstructionAbort => self.refuse(from),
            Kind::HypervisorCall => self.power_call(from.call()),
            Kind::SystemRegister => self.system_register(exit.advance, from),
            // The guest is told of no firmware beneath it, and an AArch32 program's
            // coprocessor registers are its kernel's to emulate.
            Kind::SecureMonitorCall | Kind::LegacyRegister | Kind::Unknown => undefined(from),
            Kind::Wait | Kind::FpAccess | Kind::SystemError | Kind::Debug => {
                Reply::End(End::Unexpected)
            }
        }
    }

    /// The processor has an interrupt to take after [`Reply::Hold`].
    pub fn woken(&mut self) {
        self.processors.woken(FIRST);
    }

    /// An access to an address that the guest's address space does not map.
    fn data_abort(
        &self,
        abort: DataAbort,
        advance: u8,
        from: &impl Exited,
        console: &mut impl Console,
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
    fn power_call(&mut self, call: Call) -> Reply {
        match self.processors.call(&self.map, FIRST, call) {
            Outcome::Answer(value) => Reply::Return(value),
            Outcome::Suspend => Reply::Hold,
            Outcome::Stop | Outcome::Shutdown => Reply::End(End::Shutdown),
            Outcome::Reset => Reply::End(End::Reset),
            // There is no other processor to start.
            Outcome::Start { .. } => Reply::End(End::Unexpected),
        }
    }

    /// A trapped system register.
    fn system_register(&mut self, advance: u8, from: &impl Exited) -> Reply {
        let access = classify(from.syndrome());
        let value = match access.answer {
            Answer::Undefined => return undefined(from),
            Answer::Zero => 0,
            Answer::Identification(register) => register.view(from.identification(register)),
            Answer::Timer(register) if access.read => self.timer.read(register, from.count()),
            Answer::Timer(register) => {
                self.timer.write(register, from.operand(), from.count());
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
