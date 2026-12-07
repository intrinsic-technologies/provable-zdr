import ProvableZdr.Gate.Contracts.Wire.SendPacketLoop
import ProvableZdr.Gate.Contracts.Wire.WriteReplyPacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs
open LinuxUser.Syscalls.Files

/-- Propagate a real input refusal through the catalog's growth and driver
wrappers. A missing or invalid answer cannot produce an engine edge. -/
theorem write_input_refused {k : KernelData} {raw : RawArguments} {answers cpu err}
    (kind : err = ReplyError.missing ∨ err = .invalid)
    (refused : (Write.execute (Write.Arguments.decode raw)).run ⟨k,answers,[],some [],cpu⟩ = .error (.input err)) :
    Syscalls.execute k 1 raw answers cpu = .error (.input err) := by
  let body := Write.execute (Write.Arguments.decode raw)
  have grew := VM.growingStacks_run_error body ⟨k,answers,[],none,cpu⟩ _ refused (by
    intro _ _ _ _; rcases kind with rfl | rfl <;> intro impossible <;> cases impossible)
  exact VM.runOutcome_release_error k answers (growingStacks body) _ grew

end ProvableZdr.Gate.Contracts.Wire
