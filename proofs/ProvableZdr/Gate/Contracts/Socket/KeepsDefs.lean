import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Files.SignalActions

/-! # `ExecuteKeeps`: the per-number obligation of the socket reply proof -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open Files

namespace SocketReply

/-- The kernel facts a dispatched call must keep for its completion to keep every socket VSOCK:
the socket protocols, the default or ignored signal dispositions that delivery relies on, and
no context restore. -/
def ExecuteKeeps (n : Nat) : Prop :=
  ∀ {k raw answers cpu r}, OnlyVsockSockets k → defaultActions k →
    Syscalls.execute k (BitVec.ofNat 64 n) raw answers cpu = .ok r →
    OnlyVsockSockets r.kernel ∧ defaultActions r.kernel ∧ ∀ context fp, r.outcome ≠ .restores context fp

end SocketReply

end ProvableZdr.Gate.Proof
