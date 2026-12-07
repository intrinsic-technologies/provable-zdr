import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Socket and register facts at the heartbeat write CALL. -/
def HeartbeatWriteAt (h : List Edge) (s : KernelState) : Prop :=
  ((s.regValue .rdi).setWidth 32).toNat = (s.regValue .rbx).toNat % 2^32 ∧
  (socketHistory installed (history h)).creations = 1 ∧
  ∃ id f, descriptorFile? s pid1 ((s.regValue .rbx).toNat % 2^32) = some f ∧
    installed.vsock.socketId f = some id ∧
    ∀ peer, installed.vsock.peer s f = some peer → peer = (3,9000)

end ProvableZdr.Gate.Proof.Sub.Pid1Table
