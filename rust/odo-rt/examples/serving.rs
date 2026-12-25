// SPDX-License-Identifier: GPL-3.0-or-later
//! A component that traces its start and then serves an endpoint, answering
//! each power call with the call's own first argument.
//!
//! Its capabilities are where this example says; the manifest will say so.

#![cfg_attr(target_os = "none", no_std, no_main)]

use odo_core_message::{Frame, Message};
use odo_rt::events::{serve, Client, Handler, ReplyObject, Signals};
use odo_rt::trace::Console;
use odo_types::{OdoError, Untrusted};
use sele4n_sys::cap::{Cap, ReadWrite};
use sele4n_types::CPtr;

odo_rt::entry!(component, stack = 0x1000);

/// Traces with this event when it starts.
const STARTED: u32 = 1;

struct Echo;

impl Handler for Echo {
    fn called(&mut self, _client: Client, message: Untrusted<Frame>) -> Frame {
        match Message::decode(message) {
            Some(Message::Power {
                arguments: [first, ..],
                ..
            }) => Message::Done(first),
            _ => Message::Refused(OdoError::NotFound),
        }
        .encode()
    }

    fn signalled(&mut self, _signals: Signals) {}
}

fn component(argument: u64) {
    let console = Console::new(Cap::<_, ReadWrite>::from_cptr(CPtr::from(1)));
    if console.trace(STARTED, [argument, 0, 0]).is_ok() {
        let endpoint = Cap::<_, ReadWrite>::from_cptr(CPtr::from(2));
        serve(&endpoint, ReplyObject::new(CPtr::from(3)), &mut Echo);
    }
}

#[cfg(not(target_os = "none"))]
fn main() {
    let _ = component;
}
