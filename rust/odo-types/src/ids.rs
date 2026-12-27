// SPDX-License-Identifier: MIT
//! Identifier newtypes (mirror `Odo.VmId` and `Odo.VcpuId`).

/// Identifies one guest virtual machine managed by an Odo instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VmId(u32);

/// Identifies one virtual CPU within a guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VcpuId(u32);

macro_rules! id_impl {
    ($t:ident) => {
        impl $t {
            /// Wraps a raw index.
            #[inline]
            pub const fn new(raw: u32) -> Self {
                Self(raw)
            }

            /// The raw index.
            #[inline]
            pub const fn raw(self) -> u32 {
                self.0
            }
        }

        impl From<u32> for $t {
            #[inline]
            fn from(raw: u32) -> Self {
                Self(raw)
            }
        }
    };
}

id_impl!(VmId);
id_impl!(VcpuId);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        assert_eq!(VmId::new(7).raw(), 7);
        assert_eq!(VcpuId::from(3).raw(), 3);
    }
}

/// A machine's address on a network: 48 bits, the first byte on the wire the lowest.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct LinkAddress(u64);

impl LinkAddress {
    /// The address with these bytes, in the order of the wire.
    #[must_use]
    pub const fn new(bytes: [u8; 6]) -> Self {
        let mut word = [0; 8];
        let (address, _) = word.split_at_mut(6);
        address.copy_from_slice(&bytes);
        Self(u64::from_le_bytes(word))
    }

    /// The address as a number.
    #[must_use]
    pub const fn raw(self) -> u64 {
        self.0
    }
}
