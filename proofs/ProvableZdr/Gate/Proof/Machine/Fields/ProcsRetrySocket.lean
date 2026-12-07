import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryIO

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket

namespace Keeps
variable {origin : KernelData} {tid child}

theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps origin tid child (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  exact h.memory (MemoryFrame.writeEnd ran)

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps origin tid child (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | retry_step

theorem socketHeld (file : OpenFileId) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro ctx last value h ran
  have vsock := Files.PreservesProtocols.setState id st h.sockets ran
  cases ran
  exact h.socketPipes _ _ vsock

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply socketBlock | retry_step

theorem connect (file : OpenFileId) (intr : Bool) : Keeps origin tid child (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply socketBlock
    | retry_step

theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps origin tid child (Vsock.receive it resuming) := by
  have count : Keeps origin tid child readCount := by unfold readCount; repeat' retry_step
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | retry_step

theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Keeps origin tid child (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | retry_step
end Keeps

theorem resume_vsock_connect {k : KernelData} {tid t e file answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.socket (.vsock (.connect file))))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body _ chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply Keeps.connect

theorem resume_vsock_receive {k : KernelData} {tid t e it answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.socket (.vsock (.receive it))))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body _ chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply Keeps.resumeReceive

end ProvableZdr.Gate.Proof.Procs.Retry
