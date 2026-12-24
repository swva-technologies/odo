// SPDX-License-Identifier: GPL-3.0-or-later
//! Trace records: how a component says what it is doing.
//!
//! A record is a number for what happened and three words about it.  The
//! component sends the words and the console's component writes them out, so a
//! component that traces has no text and no formatting code in it.
//!
//! [`Console::trace`] waits until the console has taken the record.  It is for
//! setup, failures and development builds, not for a guest exit or an I/O path.
//!
//! The console must have the component's security label: seLe4n drops a message
//! to an endpoint of another label, and does not say so.

#![forbid(unsafe_code)]

use odo_core_message::{trace_line, Frame, Message, Record};
use odo_types::{OdoError, Untrusted};
use sele4n_sys::cap::{Cap, CapRights, Endpoint};
use sele4n_types::KernelResult;

use crate::events::{self, Client, Handler, Signals};

/// A capability to send the console records.  Its badge says whose they are.
pub struct Console<R: CapRights>(Cap<Endpoint, R>);

impl<R: CapRights> Console<R> {
    /// The console behind that endpoint.
    pub const fn new(endpoint: Cap<Endpoint, R>) -> Self {
        Self(endpoint)
    }

    /// Sends a record.
    ///
    /// # Errors
    ///
    /// As for [`events::send`].
    #[inline]
    pub fn trace(&self, event: u32, words: [u64; 3]) -> KernelResult<()> {
        let record = Message::Trace(Record {
            event: Untrusted::new(event),
            words: words.map(Untrusted::new),
        });
        events::send(&self.0, &record.encode())
    }
}

/// The console's side: writes each record as a line, by the function given.
pub struct Printer<W: FnMut(&[u8])>(W);

impl<W: FnMut(&[u8])> Printer<W> {
    /// Writes lines with `write`.
    pub const fn new(write: W) -> Self {
        Self(write)
    }
}

impl<W: FnMut(&[u8])> Handler for Printer<W> {
    fn called(&mut self, client: Client, message: Untrusted<Frame>) -> Frame {
        match Message::decode(message) {
            Some(Message::Trace(record)) => {
                (self.0)(&trace_line(client.number(), record));
                Message::Done(Untrusted::new(0))
            }
            _ => Message::Refused(OdoError::NotFound),
        }
        .encode()
    }

    fn signalled(&mut self, _: Signals) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::tests::play;

    #[test]
    fn the_console_writes_records_and_refuses_the_rest() {
        let record = Message::Trace(Record {
            event: Untrusted::new(0x21),
            words: [1, 0, u64::MAX].map(Untrusted::new),
        })
        .encode();
        let call = Message::Done(Untrusted::new(1)).encode();
        let mut lines = 0;
        let mut printer = Printer::new(|line: &[u8]| {
            lines += 1;
            assert_eq!(
                line,
                b"0000000000000003 0000000000000021 0000000000000001 \
                  0000000000000000 ffffffffffffffff\r\n"
            );
        });
        let arrivals = [(3, Some(record)), (3, Some(call))];
        let (_, script) = play(&arrivals, &mut printer);
        let done = Message::Done(Untrusted::new(0)).encode();
        let refused = Message::Refused(OdoError::NotFound).encode();
        assert_eq!(script.answers[..3], [Some(done), Some(refused), None]);
        assert_eq!(lines, 1);
    }
}
