-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Message
import SeLe4n.Kernel.IPC.DualQueue.SenderMessage

/-!
# How seLe4n delivers Odo's messages

`Odo.Spec.Message` puts nothing in a message's label, because seLe4n delivers
0 in its place.  `delivered_frame` holds that to the kernel's own definitions:
what a receiver finds in its registers is the frame that was sent.  If a later
seLe4n delivers messages differently, this proof fails.
-/

namespace Odo.System

open SeLe4n SeLe4n.Model SeLe4n.Kernel
open Odo.Spec.Message (Frame Message encode)

/-- The kernel's reading of a sender's registers, which hold the frame `f`. -/
def sent (f : Frame) (info : MessageInfo) (d : SyscallDecodeResult) : SyscallDecodeResult :=
  { d with
    msgInfo := info
    msgRegs := #[⟨f.first⟩, ⟨f.second⟩, ⟨f.third⟩, ⟨f.fourth⟩] }

/-- The frame in a receiver's registers. -/
def received (r : Architecture.SyscallReturnFrame) : Frame := ⟨r.x1, r.x2, r.x3, r.x4, r.x5⟩

/-- **Delivery.**  Whoever receives a message of Odo's from seLe4n finds the
frame its sender wrote, and the sender's badge.  `d` is the rest of what the
kernel read from the sender. -/
theorem delivered_frame (m : Message) (badge : Badge) (d : SyscallDecodeResult) :
    ∃ info, Architecture.RegisterDecode.decodeMsgInfo ⟨(encode m).info⟩ = .ok info ∧
      let r := Architecture.returnFrameOfMessage
        (senderFrameMessage (.ok (sent (encode m) info d)) (some badge)) 0 0
      received r = encode m ∧ r.x0 = badge.word := by
  have hi : (encode m).info = 4 := by cases m <;> rfl
  have hd : Architecture.RegisterDecode.decodeMsgInfo ⟨4⟩ = .ok ⟨4, 0, 0, 0⟩ := rfl
  refine ⟨⟨4, 0, 0, 0⟩, by rw [hi]; exact hd, ?_, rfl⟩
  generalize encode m = f at hi
  obtain ⟨i, a, b, c, e⟩ := f
  cases hi
  have hr : Architecture.RegisterDecode.extractMessageRegisters
      #[⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨e⟩] ⟨4, 0, 0, 0⟩ = #[⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨e⟩] := by
    simp [Architecture.RegisterDecode.extractMessageRegisters, maxMessageRegisters]
  have hx : ∀ msg : IpcMessage, msg.registers.size = 4 → msg.label = 0 →
      Architecture.returnMessageInfo msg 0 0 = ⟨4, 0, 0, 0⟩ := by
    intro msg hs hl
    simp [Architecture.returnMessageInfo, hs, hl, maxMessageRegisters]
  have he : (MessageInfo.encode ⟨4, 0, 0, 0⟩).toUInt64 = 4 := by decide
  simp only [senderFrameMessage, sent, hr, received, Architecture.returnFrameOfMessage]
  rw [hx _ rfl rfl, he]
  rfl

end Odo.System
