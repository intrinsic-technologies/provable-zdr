import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Pending pipe requests have a quiet state and a request witness. -/
theorem walkRequest {l ds H p x} {e : SyscallEntry} (inv : Parts.Chat.ChatWalkInv l ds H p x) :
    ¬ RowStop l .chat (atPrefix l ds) x.machine → PendingPipe l x.machine e →
      PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e) :=
  fun _ pending => ⟨inv.phys.kernel.pipeQuiet, inv.pipeRequest e pending⟩

end ProvableZdr.Llama2c.Parts.Chat
