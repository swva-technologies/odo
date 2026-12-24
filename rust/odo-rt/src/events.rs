// SPDX-License-Identifier: GPL-3.0-or-later
//! The event loop: waits for calls and signals, and answers the calls.
//!
//! A server waits on one endpoint, with a notification bound to its thread, so
//! one system call waits for both.  The badge alone says which arrived: only a
//! [`Signals`] badge has its top bit set.  The message cannot say, because the
//! kernel leaves its registers alone when a signal ends the wait.  Whoever
//! mints a server's capabilities chooses every badge, by [`Client::badge`] and
//! [`Signals::badge`], and no client can change its own.
//!
//! seLe4n lets a thread use an endpoint only if both have the same security
//! label, so a server and its clients share one.  Programs with different
//! labels signal each other and share memory instead.
//!
//! # A passive server
//!
//! A server with no scheduling context of its own runs on its caller's (the
//! plan's decision D9).  It needs one only to reach its first wait, and its
//! parent takes that one back as follows.
//!
//! 1. Start the server with a scheduling context.
//! 2. Call it, with any message, and wait for the answer.  The kernel answers
//!    and waits again in one step, so once the answer is here the server waits.
//! 3. Unbind the scheduling context, and only then hand out the capabilities
//!    with which others call or signal it.
//!
//! A passive server that is signalled runs on the notification's scheduling
//! context, so its notification needs one.

#![forbid(unsafe_code)]

use odo_core_message::Frame;
use odo_types::Untrusted;
use sele4n_abi::SyscallResponse;
use sele4n_sys::cap::{Cap, CapRights, Endpoint};
use sele4n_sys::ipc::{self, IpcMessage};
use sele4n_types::{Badge, CPtr, KernelError, KernelResult};

/// The badge bit that tells a signal from a call.
const SIGNAL: u64 = 1 << 63;

/// How many bits of the message-info word lie below the label.
const LABEL_SHIFT: u32 = 12;

/// The bits of the message-info word that hold the length.
const LENGTH: u64 = 0x7f;

/// Who called: the number its endpoint capability was minted with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Client(u64);

impl Client {
    /// The badge for client `number`'s capability to the server's endpoint, or
    /// `None` if the number needs the bit that marks a signal.
    #[must_use]
    pub const fn badge(number: u64) -> Option<u64> {
        if number & SIGNAL == 0 {
            Some(number)
        } else {
            None
        }
    }

    /// The client's number.
    #[inline]
    #[must_use]
    pub const fn number(self) -> u64 {
        self.0
    }
}

/// The signals that arrived since the last wait, at least one of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signals(u64);

impl Signals {
    /// The badge for a capability that signals the server as `source`, or
    /// `None` if the source is over 62.
    #[must_use]
    pub const fn badge(source: u32) -> Option<u64> {
        if source < 63 {
            Some(SIGNAL | 1 << source)
        } else {
            None
        }
    }

    /// Whether `source` signalled.
    #[inline]
    #[must_use]
    pub const fn contains(self, source: u32) -> bool {
        source < 63 && self.0 >> source & 1 == 1
    }
}

/// What a server does with what arrives.
pub trait Handler {
    /// Carries out a client's call and gives the answer.
    ///
    /// The kernel drops the answer to a client that sent its message without
    /// waiting for one.
    fn called(&mut self, client: Client, message: Untrusted<Frame>) -> Frame;

    /// Takes note of signals.
    fn signalled(&mut self, signals: Signals);
}

/// The two waits the loop makes; the tests stand in for the kernel here.
trait Kernel {
    /// Waits.
    fn wait(&mut self) -> KernelResult<(u64, Frame)>;
    /// Answers the last caller, if it waits for an answer, and waits.
    fn answer_and_wait(&mut self, answer: &IpcMessage) -> KernelResult<(u64, Frame)>;
}

/// The capabilities a server waits with.
struct Port {
    endpoint: CPtr,
    reply: CPtr,
}

impl Kernel for Port {
    #[inline]
    fn wait(&mut self) -> KernelResult<(u64, Frame)> {
        received(ipc::endpoint_receive_with_reply(self.endpoint, self.reply)?)
    }

    #[inline]
    fn answer_and_wait(&mut self, answer: &IpcMessage) -> KernelResult<(u64, Frame)> {
        received(ipc::endpoint_reply_recv(self.endpoint, self.reply, answer)?)
    }
}

/// The badge and the frame of what the kernel delivered.
#[inline]
fn received((badge, response): (Badge, SyscallResponse)) -> KernelResult<(u64, Frame)> {
    let frame = Frame {
        info: response.msg_info().encode()?,
        words: response.msg_regs,
    };
    Ok((badge.raw(), frame))
}

/// The frame as `sele4n-sys` sends it.
#[inline]
fn outgoing(frame: &Frame) -> KernelResult<IpcMessage> {
    let length = u8::try_from(frame.info & LENGTH).map_err(|_| KernelError::InvalidMessageInfo)?;
    IpcMessage::new_with_length(frame.words, length, frame.info >> LABEL_SHIFT)
        .ok_or(KernelError::InvalidMessageInfo)
}

/// Serves the endpoint for ever.  `reply` is a reply object of the server's
/// own, which the kernel ties to whoever is being answered.
///
/// It returns only if the handler answers with a frame that is not a message
/// of the kernel's, whose error it gives.
pub fn serve<R: CapRights>(
    endpoint: &Cap<Endpoint, R>,
    reply: CPtr,
    handler: &mut impl Handler,
) -> KernelError {
    let mut port = Port {
        endpoint: endpoint.cptr(),
        reply,
    };
    match run(&mut port, handler) {
        Err(error) => error,
    }
}

/// The loop itself.
fn run(
    kernel: &mut impl Kernel,
    handler: &mut impl Handler,
) -> KernelResult<core::convert::Infallible> {
    let mut arrived = kernel.wait()?;
    loop {
        let (badge, frame) = arrived;
        let answer = if badge & SIGNAL == 0 {
            outgoing(&handler.called(Client(badge), Untrusted::new(frame)))?
        } else {
            handler.signalled(Signals(badge));
            // No caller waits, so the kernel sends this to nobody.
            IpcMessage::empty(0)
        };
        arrived = kernel.answer_and_wait(&answer)?;
    }
}

/// Calls a server and waits for its answer.
///
/// # Errors
///
/// The kernel's, if it refused the call.
#[inline]
pub fn call<R: CapRights>(
    server: &Cap<Endpoint, R>,
    message: &Frame,
) -> KernelResult<Untrusted<Frame>> {
    let (_, frame) = received(ipc::endpoint_call(server.cptr(), &outgoing(message)?)?)?;
    Ok(Untrusted::new(frame))
}

/// Sends a message for which no answer is wanted, waiting until it is taken.
///
/// # Errors
///
/// Only if the frame is not a message of the kernel's: the kernel does not
/// report whether it delivered one.
#[inline]
pub fn send<R: CapRights>(server: &Cap<Endpoint, R>, message: &Frame) -> KernelResult<()> {
    ipc::endpoint_send(server.cptr(), &outgoing(message)?)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use odo_core_message::Message;
    use odo_types::OdoError;

    /// Stands in for the kernel: delivers what it was given and keeps the
    /// answers.  Like the kernel, it delivers a program's message with the
    /// label 0, and leaves the server's own outgoing words in place when a
    /// signal ends the wait.
    pub(crate) struct Script<'a> {
        arrivals: &'a [(u64, Option<Frame>)],
        pub(crate) answers: [Option<Frame>; 8],
        next: usize,
    }

    impl Script<'_> {
        fn deliver(&mut self, outgoing: Frame) -> KernelResult<(u64, Frame)> {
            let (badge, frame) = self
                .arrivals
                .get(self.next)
                .ok_or(KernelError::ObjectNotFound)?;
            self.next += 1;
            let delivered = frame.map(|sent| Frame {
                info: sent.info & LENGTH,
                ..sent
            });
            Ok((*badge, delivered.unwrap_or(outgoing)))
        }
    }

    impl Kernel for Script<'_> {
        fn wait(&mut self) -> KernelResult<(u64, Frame)> {
            self.deliver(Frame {
                info: 0,
                words: [0; 4],
            })
        }

        fn answer_and_wait(&mut self, answer: &IpcMessage) -> KernelResult<(u64, Frame)> {
            let frame = Frame {
                info: answer.label << LABEL_SHIFT | u64::from(answer.length()),
                words: answer.regs,
            };
            self.answers[self.next - 1] = Some(frame);
            self.deliver(frame)
        }
    }

    /// Runs the handler until the arrivals run out.  An arrival with no frame
    /// is a signal.
    pub(crate) fn play<'a>(
        arrivals: &'a [(u64, Option<Frame>)],
        handler: &mut impl Handler,
    ) -> (KernelError, Script<'a>) {
        let mut script = Script {
            arrivals,
            answers: [None; 8],
            next: 0,
        };
        let Err(error) = run(&mut script, handler);
        (error, script)
    }

    /// Refuses everything but a power call, and counts what it saw.
    #[derive(Default)]
    struct Counter {
        calls: [u64; 2],
        signals: [u64; 2],
    }

    impl Handler for Counter {
        fn called(&mut self, client: Client, message: Untrusted<Frame>) -> Frame {
            self.calls[usize::try_from(client.number()).unwrap()] += 1;
            match Message::decode(message) {
                Some(Message::Power {
                    arguments: [first, ..],
                    ..
                }) => Message::Done(first),
                _ => Message::Refused(OdoError::NotFound),
            }
            .encode()
        }

        fn signalled(&mut self, signals: Signals) {
            for (source, count) in (0..).zip(&mut self.signals) {
                *count += u64::from(signals.contains(source));
            }
        }
    }

    fn power(first: u64) -> Frame {
        Message::Power {
            function: Untrusted::new(0),
            arguments: [first, 0, 0].map(Untrusted::new),
        }
        .encode()
    }

    #[test]
    fn each_caller_gets_its_answer_and_signals_get_none() {
        let first = Signals::badge(0).unwrap();
        let both = first | Signals::badge(1).unwrap();
        let mut handler = Counter::default();
        let nothing = Frame {
            info: 0,
            words: [0; 4],
        };
        let arrivals = [
            (0, Some(power(7))),
            (both, None),
            (1, Some(power(8))),
            (first, None),
            (1, Some(nothing)),
        ];
        let (error, script) = play(&arrivals, &mut handler);
        assert_eq!(error, KernelError::ObjectNotFound);
        assert_eq!(handler.calls, [1, 2]);
        assert_eq!(handler.signals, [2, 1]);
        let done = |value| Some(Message::Done(Untrusted::new(value)).encode());
        let refused = Some(Message::Refused(OdoError::NotFound).encode());
        assert_eq!(
            script.answers[..6],
            [
                done(7),
                Some(nothing),
                done(8),
                Some(nothing),
                refused,
                None
            ]
        );
    }

    #[test]
    fn a_signal_is_not_taken_for_a_call_whatever_the_registers_hold() {
        // The signal finds the answer to the last caller still in the
        // registers, and it reads as a message.
        let mut handler = Counter::default();
        let arrivals = [(0, Some(power(7))), (Signals::badge(1).unwrap(), None)];
        play(&arrivals, &mut handler);
        assert_eq!((handler.calls, handler.signals), ([1, 0], [0, 1]));
    }

    #[test]
    fn an_answer_that_is_no_message_stops_the_loop() {
        struct Wrong;
        impl Handler for Wrong {
            fn called(&mut self, _: Client, _: Untrusted<Frame>) -> Frame {
                Frame {
                    info: 5,
                    words: [0; 4],
                }
            }
            fn signalled(&mut self, _: Signals) {}
        }
        let arrivals = [(0, Some(power(0)))];
        let (error, script) = play(&arrivals, &mut Wrong);
        assert_eq!(error, KernelError::InvalidMessageInfo);
        assert_eq!(script.answers, [None; 8]);
    }

    #[test]
    fn badges_of_clients_and_signals_never_meet() {
        assert_eq!(Client::badge(SIGNAL - 1), Some(SIGNAL - 1));
        assert_eq!(Client::badge(SIGNAL), None);
        assert_eq!(Signals::badge(63), None);
        for source in 0..63 {
            let badge = Signals::badge(source).unwrap();
            assert_eq!(Client::badge(badge), None);
            assert!(Signals(badge).contains(source));
        }
        assert!(!Signals(u64::MAX).contains(63));
    }
}
