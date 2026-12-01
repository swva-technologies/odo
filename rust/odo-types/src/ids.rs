// SPDX-License-Identifier: GPL-3.0-or-later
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
