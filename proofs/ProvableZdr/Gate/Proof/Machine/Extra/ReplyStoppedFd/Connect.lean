import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem connectStopped_of_handler
    (safe : HandlerAt 42 (fun raw => growingStacks (Socket.Connect.execute (.decode raw)))) :
    Stopped 42 :=
  stopped_of_handler rfl safe

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
