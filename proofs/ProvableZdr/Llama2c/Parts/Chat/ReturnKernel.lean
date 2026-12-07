import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- KernelFacts at the return successor. -/
theorem returnKernel {l ds H p y} (inv : Parts.Chat.ChatWalkInv l ds H p y) :
    KernelFacts l (atPrefix l (ds ++ p)) := by
  rw [inv.machine]
  exact inv.phys.kernel

end ProvableZdr.Llama2c.Parts.Chat
