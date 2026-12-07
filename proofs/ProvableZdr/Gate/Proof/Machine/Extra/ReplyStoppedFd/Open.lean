import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem openStopped_of_handler
    (safe : HandlerAt 2 (Handler.returning fun raw => growingStacks (Files.Open.execute (.decode raw)))) :
    Stopped 2 :=
  stopped_of_handler rfl safe

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
