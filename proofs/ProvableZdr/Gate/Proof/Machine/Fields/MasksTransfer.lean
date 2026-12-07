import ProvableZdr.Gate.Proof.Machine.Fields.MasksAction

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket

namespace Safe
local macro "unchanged_rows" : tactic => `(tactic| (rintro _ _ _ h ⟨⟩; exact ⟨h.1.tables rfl rfl, ⟨h.2.root, h.2.init, h.2.actions⟩⟩))

/-- The copy primitive (lean-x86) stores into user memory only. -/
theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Safe (writeUserBytesEnd address bytes n full) := by
  intro c last ok h ran
  have fr := Procs.MemoryFrame.writeEnd ran
  have lift {k u} (fr : Procs.MemoryFrame k u) (m : ReadyRows k) : ReadyRows u := by
    cases fr; exact ⟨m.1.tables rfl rfl, ⟨m.2.root,m.2.init,m.2.actions⟩⟩
  exact lift fr h

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Safe (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | mask_walk

theorem socketHeld (file : OpenFileId) : Safe
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Safe
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  unchanged_rows

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Safe
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply Safe.block | mask_walk

theorem connect (file : OpenFileId) (intr : Bool) : Safe (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply Safe.block
    | mask_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : Safe (Vsock.receive it resuming) := by
  have count : Safe readCount := by unfold readCount; repeat' mask_walk
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | mask_walk

theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Safe (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | mask_walk
theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Safe (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Safe (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | mask_walk

theorem current : Safe getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

theorem brokenPipe (n : Nat) (flags : BitVec 32) : Safe (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | mask_walk

theorem send (it : SocketTransfer) : Safe (Vsock.send it) := by
  have emit (id output) : Safe (Network.emit id output) := by
    rintro _ _ _ h ⟨⟩; exact h
  have dropped {α : Type} {op : SysM α} (safe : Safe op) : Safe (discard op) := by
    intro c l v h ran
    obtain ⟨_, _, first, rest⟩ := run_bind_ok (show (op >>= fun _ => pure PUnit.unit).run c = _ from ran)
    cases rest
    exact safe h first
  have peek (m) : Safe (peekAnswers m) := by unfold peekAnswers; repeat' mask_walk
  have gather (bs n) : Safe (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply read (Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | mask_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | mask_walk

theorem resumeSend (it : SocketTransfer) (intr : Bool) : Safe (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | mask_walk
theorem getPipe (f : OpenFileId) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

theorem pipeOf (id : PipeId) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  unchanged_rows

theorem notifyReaders (id : PipeId) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  unchanged_rows

theorem notifyWriters (id : PipeId) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  unchanged_rows

theorem notifyAfterWrite (id : PipeId) (first : Bool) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | mask_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : Safe readCount := by unfold readCount; repeat' mask_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Safe op) : Safe (discard op) := by
  show Safe (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | mask_walk

private theorem pipeOfCount (available n : Nat) : Safe (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' mask_walk

private theorem pipePeek (n : Nat) : Safe (peekAnswers n) := by unfold peekAnswers; repeat' mask_walk

private theorem pipeWriteChoice (chunks : Nat) : Safe (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | mask_walk

set_option maxHeartbeats 1500000 in
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Safe
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Safe (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeWriteChoice
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOf
    | with_reducible apply signal
    | with_reducible apply current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply Safe.block
    | mask_walk

theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Safe (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | mask_walk

end Safe
end ProvableZdr.Gate.Proof.MaskSteps
