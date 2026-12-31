-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Message.Spec
import SeLe4n.Kernel.IPC.EndpointQueue.SenderMessage

/-!
# How seLe4n delivers Odo's messages: specification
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

end Odo.System
