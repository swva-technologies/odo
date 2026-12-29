// SPDX-License-Identifier: MIT
//! Why a manifest is refused.

/// Why a manifest is refused, `Odo.Spec.Manifest.Refusal`.  The replay of the
/// specification's manifests compares every name and code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The words are not a manifest, or are not all there.
    Layout,
    /// A label the kernel does not have.
    Label,
    /// A domain declares a flow its label forbids.
    ForbiddenFlow,
    /// A domain's label permits a flow it does not declare.
    UndeclaredFlow,
    /// An image is not an item of a bundle, or is listed out of order.
    ImageItem,
    /// A row names a domain that is not there.
    NoSuchDomain,
    /// A row names an image that is not there.
    NoSuchImage,
    /// A row names a program that is not there.
    NoSuchProgram,
    /// A row names a machine that is not there.
    NoSuchMachine,
    /// A row names a region that is not there.
    NoSuchRegion,
    /// A core or a priority the kernel does not have.
    Placement,
    /// A budget that is empty, exceeds its period, or has too long a period.
    Budget,
    /// The budgets of one core exceed it.
    Overcommitted,
    /// Two machines have one monitor, or machines are out of order.
    MonitorShared,
    /// A field holds a value that has no meaning.
    Field,
    /// A region is empty, not made of whole pages, or outside physical memory.
    RegionShape,
    /// Regions overlap or are out of order.
    RegionOverlap,
    /// A device that masters the bus is given to a machine.
    BusMaster,
    /// A share, a channel or a machine's window is repeated or out of order.
    Repeated,
    /// A region that is not shareable is shared.
    NotShareable,
    /// A share carries information where no flow is declared.
    ShareAgainstFlow,
    /// An interrupt that is not a peripheral's.
    InterruptNumber,
    /// An interrupt has two owners, or interrupts are out of order.
    InterruptShared,
    /// A channel from a program to itself.
    ChannelToItself,
    /// A channel carries information where no flow is declared.
    ChannelAgainstFlow,
    /// One program is to draw the screen and to hear the keyboard.
    OneService,
    /// A window, and no desktop.
    NoDesktop,
    /// A window's name is empty, or has a character that is no letter, digit
    /// or hyphen.
    WindowName,
    /// A window's pictures would reach the screen, or keys a machine, where no
    /// flow is declared.
    WindowAgainstFlow,
    /// A window's pictures are not in a shareable region that a program of the
    /// machine's domain holds.
    PictureRegion,
    /// A window's width, height or number of slots is 0 or too large.
    WindowSize,
    /// A window's slots do not fit in the region for its pictures.
    PictureRoom,
    /// Two windows have one name and color, or one region for their pictures.
    WindowsAlike,
    /// A machine's network address is a group's, or has more than 48 bits.
    Address,
    /// Two machines have one network address.
    AddressShared,
    /// A machine has no virtual CPU, or more than its monitor can keep.
    Processors,
    /// Memory of a machine that may be shared is not the pool of a device it
    /// has.
    Pool,
    /// Memory of a machine that may not be shared is where the pool of a device
    /// it has is to be.
    PoolMissing,
    /// A machine has no RAM, too little for the devices it has, or more than a
    /// guest's addresses reach.
    RamSize,
    /// A row names a disk that is not there.
    NoSuchDisk,
    /// A disk has no sectors, or more than any has.
    DiskSize,
    /// An extent is empty or goes past the end of its disk.
    ExtentRange,
    /// A disk's server sees what a machine writes, or the machine what the
    /// server does, where no flow is declared.
    DiskAgainstFlow,
    /// One disk of a machine has extents of two.
    TwoDisks,
    /// A sector is in two extents or in one and its changes, and can be
    /// written.
    SectorsShared,
    /// A machine that has a disk has no extent, or one that has none has an
    /// extent.
    DiskMissing,
    /// An extent of a disk for variables has less than 1 MiB.
    VariablesSize,
}

impl Refusal {
    /// Every refusal, in the order of their codes.
    pub const ALL: [Self; 47] = [
        Self::Layout,
        Self::Label,
        Self::ForbiddenFlow,
        Self::UndeclaredFlow,
        Self::ImageItem,
        Self::NoSuchDomain,
        Self::NoSuchImage,
        Self::NoSuchProgram,
        Self::NoSuchMachine,
        Self::NoSuchRegion,
        Self::Placement,
        Self::Budget,
        Self::Overcommitted,
        Self::MonitorShared,
        Self::Field,
        Self::RegionShape,
        Self::RegionOverlap,
        Self::BusMaster,
        Self::Repeated,
        Self::NotShareable,
        Self::ShareAgainstFlow,
        Self::InterruptNumber,
        Self::InterruptShared,
        Self::ChannelToItself,
        Self::ChannelAgainstFlow,
        Self::OneService,
        Self::NoDesktop,
        Self::WindowName,
        Self::WindowAgainstFlow,
        Self::PictureRegion,
        Self::WindowSize,
        Self::PictureRoom,
        Self::WindowsAlike,
        Self::Address,
        Self::AddressShared,
        Self::Processors,
        Self::Pool,
        Self::PoolMissing,
        Self::RamSize,
        Self::NoSuchDisk,
        Self::DiskSize,
        Self::ExtentRange,
        Self::DiskAgainstFlow,
        Self::TwoDisks,
        Self::SectorsShared,
        Self::DiskMissing,
        Self::VariablesSize,
    ];

    /// The number the specification gives it.
    #[must_use]
    pub fn code(self) -> u64 {
        (1..)
            .zip(Self::ALL)
            .find(|(_, refusal)| *refusal == self)
            .map_or(1, |(code, _)| code)
    }

    /// The refusal with this code.  The core gives no other.
    pub(crate) fn from_code(code: u64) -> Self {
        Self::ALL
            .into_iter()
            .find(|refusal| refusal.code() == code)
            .unwrap_or(Self::Layout)
    }
}
