import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealSock

/-! # `SealKept` for the protocol send paths and the socket send dispatch -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem sk_vsockSend (a) : Walk.Act SealKept (Socket.Vsock.send a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Vsock.send"; with_reducible exact Walk.From.of_act (sk_vsockSend _)))

theorem sk_transferSend (a b) : Walk.Act SealKept (Socket.Transfer.send a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Transfer.send"; with_reducible exact Walk.From.of_act (sk_transferSend _ _)))

theorem sk_transferVector (a b c d) : Walk.Act SealKept (Socket.Transfer.vector a b c d true) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Socket.Transfer.vector
  simp only [↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Transfer.vector"; with_reducible exact Walk.From.of_act (sk_transferVector _ _ _ _)))

end ProvableZdr.Gate.Proof.Quiet.Handlers
