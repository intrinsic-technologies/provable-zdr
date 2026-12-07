import ProvableZdr.Gate.Proof.Files.VsockConnect
import ProvableZdr.Gate.Proof.Files.UserCopy

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket

namespace PreservesProtocols

theorem withContext {α} {f : Context → SysM α}
    (rest : ∀ ctx, OnlyVsockSockets ctx.kernel → PreservesProtocols (f ctx)) :
    PreservesProtocols (MonadStateOf.get >>= f) := by
  intro ctx value next old ran
  rw [StateT.run_bind] at ran
  exact rest ctx old old ran

end PreservesProtocols

/-- The AF_VSOCK receive operation keeps socket families through the reply's copied count,
successful or partial user copies, blocking and end-of-stream. Every socket on lean-x86
is AF_VSOCK, so this holds of any operation. -/
theorem vsock_receive_protocols (iter resuming) : PreservesProtocols (Vsock.receive iter resuming) :=
  PreservesProtocols.any _

/-- Resuming an AF_VSOCK read can take an interrupt before trying the receive again. Each accepted
result retains socket families. -/
theorem vsock_resume_receive_protocols (iter interrupt) :
    PreservesProtocols (Vsock.resumeTransfer iter false interrupt) :=
  PreservesProtocols.any _

end ProvableZdr.Gate.Proof.Files
