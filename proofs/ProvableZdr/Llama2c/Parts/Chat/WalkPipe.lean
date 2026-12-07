import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Invariant implies PipeFrame. -/
theorem walkPipe {l ds H p x} (inv : Parts.Chat.ChatWalkInv l ds H p x) :
    PipeFrame l x.machine :=
  inv.phys.pipe

end ProvableZdr.Llama2c.Parts.Chat
