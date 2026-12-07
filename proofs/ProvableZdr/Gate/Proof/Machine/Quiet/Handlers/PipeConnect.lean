import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealSock

/-! # `PipeKept` for `connect`

An AF_VSOCK connect changes sockets only. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

/-- A connection request's answer (a listed error, success, or a gap) only reads. Its rule keeps the
walker from unfolding the error list (`Vsock.requestErrnos`, a scan of the socket table). -/
theorem pk_orGap_reads (errors uncovered gap) :
    ProvableZdr.Gate.Proof.Walk.Reads (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' reads_step
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "readErrorAnswerOrGap?"; exact pipeOfReads (pk_orGap_reads _ _ _)))

/-- The connection request to the network only reads the kernel. -/
theorem pk_networkEmit_reads (id out) :
    ProvableZdr.Gate.Proof.Walk.Reads (Socket.Network.emit id out) := by
  intro c last v ran
  cases ran
  rfl
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Network.emit"; exact pipeOfReads (pk_networkEmit_reads _ _)))

theorem pk_vsockSetState (id st) : Walk.Act PipeKept
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  refine Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))))
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Vsock.setState"; exact Walk.From.of_act (pk_vsockSetState _ _)))

theorem pk_awaitConnection (file) : Walk.Act PipeKept
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file) := by
  refine Walk.Act.of_from fun _ => ?_
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Vsock.awaitConnection"; exact Walk.From.of_act (pk_awaitConnection _)))

theorem pk_vsockConnect (a b c d e f) : Walk.Act PipeKept (Socket.Vsock.connect a b c d e f) :=
  Walk.Act.of_from fun _ => by unfold Socket.Vsock.connect; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Vsock.connect"; exact Walk.From.of_act (pk_vsockConnect _ _ _ _ _ _)))

theorem pk_connectExecute a : Walk.Act PipeKept (Socket.Connect.execute a) :=
  Walk.Act.of_from fun _ => by unfold Socket.Connect.execute; repeat' hwalk

end ProvableZdr.Gate.Proof.Quiet.Handlers
