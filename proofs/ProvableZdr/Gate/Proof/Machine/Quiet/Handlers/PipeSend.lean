import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeConnect
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealSock

/-! # `PipeKept` for the socket send paths

A send queues bytes on sockets, never on pipes. Each subroutine is walked once and registered as a
`hwalk_lemma`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem pk_readErrorAnswer (es) : Walk.Act PipeKept (readErrorAnswer? es) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "readErrorAnswer?"; exact Walk.From.of_act (pk_readErrorAnswer _)))

theorem pk_tkillSend (a b c d) : Walk.Act PipeKept (Tkill.send a b c d) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Tkill.send"; exact Walk.From.of_act (pk_tkillSend _ _ _ _)))

theorem pk_brokenPipe (a b) : Walk.Act PipeKept (Socket.Stream.brokenPipe a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "brokenPipe"; exact Walk.From.of_act (pk_brokenPipe _ _)))

theorem pk_vsockSend (a) : Walk.Act PipeKept (Socket.Vsock.send a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Vsock.send"; exact Walk.From.of_act (pk_vsockSend _)))

theorem pk_transferSend (a b) : Walk.Act PipeKept (Socket.Transfer.send a b) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Transfer.send"; exact Walk.From.of_act (pk_transferSend _ _)))

theorem pk_socketVectorWrite (f fl a c) : Walk.Act PipeKept (Socket.Transfer.vector f fl a c true) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Socket.Transfer.vector
  simp only [↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Transfer.vector"; exact Walk.From.of_act (pk_socketVectorWrite _ _ _ _)))

end ProvableZdr.Gate.Proof.Quiet.Handlers
