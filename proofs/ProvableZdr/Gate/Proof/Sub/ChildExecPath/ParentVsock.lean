import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBuffers
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentSignal

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket
variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

theorem socketHeld (f : OpenFileId) : Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) f) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' first | (apply ParentAction.stop; intro _ _ _ _; nofun) | parent_packet

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  refine ParentAction.of_noGrowth ?_ (by rintro _ _ _ _ _ ⟨⟩)
  intro c last v h ran
  have sock := Files.PreservesProtocols.setState id st h.sockets ran
  cases ran
  exact h.tables (sock := sock)

private theorem waitSocket (it : SocketTransfer) (wait : VsockWait) :
    Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | parent_buffer

/-- The blocking connect waits through `awaitConnection` (lean-x86), which ends at the
`signalGap` stop when a signal is pending. -/
private theorem awaitConn (f : OpenFileId) :
    Acts ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) f) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' first | with_reducible apply block | parent_buffer | (apply ParentAction.stop; intro _ _ _ _; nofun)

theorem socketResumeConnect (f : OpenFileId) (intr : Bool) : Acts (Vsock.resumeConnect f intr) := by
  unfold Vsock.resumeConnect
  repeat' first | with_reducible apply socketHeld | with_reducible apply setVsock
                | with_reducible apply block | parent_buffer | (apply ParentAction.stop; intro _ _ _ _; nofun)

theorem emitSocket (id : SocketId) (out : LinuxUser.Socket.NetworkOutput) : Acts (Network.emit id out) :=
  ParentAction.of_noGrowth (by rintro _ _ _ h ⟨⟩; exact h) (by rintro _ _ _ _ _ ⟨⟩)

theorem socketConnect (f : OpenFileId) (id : SocketId) (sock : LinuxUser.Socket)
    (state : LinuxUser.Socket.VsockState) (bytes : List UInt8) (nonblock : Bool) :
    Acts (Vsock.connect f id sock state bytes nonblock) := by
  have orGap (es us : List Errno) (gap : String) : Acts (readErrorAnswerOrGap? es us gap) := by
    unfold readErrorAnswerOrGap? noAnswerLeft
    repeat' first | parent_buffer | (apply ParentAction.stop; intro _ _ _ _; nofun)
  unfold Vsock.connect
  repeat' first | with_reducible apply setVsock | with_reducible apply emitSocket | with_reducible apply block
                | with_reducible apply awaitConn | with_reducible apply orGap
                | with_reducible apply ParentAction.branch | parent_buffer | (apply ParentAction.stop; intro _ _ _ _; nofun)

theorem socketReceive (it : SocketTransfer) (resuming : Bool) : Acts (Vsock.receive it resuming) := by
  have count : Acts readCount := by unfold readCount; repeat' parent_buffer
  unfold Vsock.receive
  repeat' first | with_reducible apply socketHeld | with_reducible apply waitSocket | with_reducible apply setVsock
                | with_reducible exact count | with_reducible apply scatterCount | parent_buffer
                | (apply ParentAction.stop; intro _ _ _ _; nofun)

private theorem broken (n : Nat) (flags : BitVec 32) : Acts (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply pipeSignal | parent_buffer

theorem socketSend (it : SocketTransfer) : Acts (Vsock.send it) := by
  have peek (m) : Acts (peekAnswers m) := by unfold peekAnswers; repeat' parent_buffer
  have gather (bs n) : Acts (Message.gather bs n) := by
    unfold Message.gather
    repeat' first | with_reducible apply readBuffers | with_reducible exact peek _
                  | with_reducible apply ParentAction.ignoredResult | parent_buffer
  unfold Vsock.send
  repeat' first | with_reducible apply socketHeld | with_reducible apply waitSocket | with_reducible apply setVsock
                | with_reducible apply broken | with_reducible apply gather
                | with_reducible apply emitSocket | parent_buffer

theorem socketResumeTransfer (it : SocketTransfer) (sending intr : Bool) : Acts (Vsock.resumeTransfer it sending intr) := by
  unfold Vsock.resumeTransfer
  repeat' first | with_reducible apply socketHeld | with_reducible apply socketSend | with_reducible apply socketReceive | parent_buffer

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
