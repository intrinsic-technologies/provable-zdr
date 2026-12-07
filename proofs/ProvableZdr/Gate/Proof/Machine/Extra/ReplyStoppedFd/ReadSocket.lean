import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveQueue
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Attempt

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open ProvableZdr.Gate.Contracts.Wire

/-- The single buffer of a scalar socket read lies in user memory and is writable throughout. -/
def SocketReadSpan (k : KernelData) (sp : AddressSpace) (b n : Nat) : Prop :=
  b + n ≤ Memory.Range.taskSize ∧ ∀ m ≤ n, sp.accessiblePrefix k.backing .write b m = m

/-- A scalar read drains a live VSOCK queue through the same buffer-copy loop as a resumed read.
The first call also checks close and shutdown before the loop. With its one buffer writable
throughout, a stop never asks for stack growth. -/
theorem scalarVsockReadStop {c : Context} {it : SocketTransfer} {f id sock st t tid entry sp a why}
    (fd : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (found : c.kernel.socket? id = some sock) (proto : sock.protocolState = .vsock st)
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (single : it.buffers = [⟨a,it.remaining⟩]) (fits : a + it.remaining ≤ Memory.Range.taskSize)
    (access : ∀ n ≤ it.remaining, sp.accessiblePrefix c.kernel.backing .write a n = n)
    (err : (Socket.Vsock.receive it).run c = .error why) :
    ReadStop c.kernel c why ∧ ∀ sid start count left, why ≠ .input (.grewStack sid start count left) := by
  have held : (vsockHeld it.file).run c = .ok ((id,sock,st),c) := by
    simp only [vsockHeld,Socket.heldSocket,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,pure_bind,fd,target,
      found,proto,StateT.run_pure]; rfl
  have body := err
  unfold Socket.Vsock.receive at body
  change (vsockHeld it.file >>= _).run c = _ at body
  rw [StateT.run_bind,held,ok_bind] at body
  cases st with
  | unconnected | connecting | failed => cases body
  | connected peer q =>
    have conn : Connected c it id sock peer q := ⟨⟨_,fd,target⟩,found,proto⟩
    by_cases closing : q.closing = true
    · simp only [Bool.not_false,Bool.true_and,closing,ite_true] at body; cases body
    have openQ := Bool.eq_false_iff.mpr closing
    by_cases shut : sock.shutdown.read = true
    · simp only [Bool.not_false,Bool.true_and,openQ,Bool.false_eq_true,ite_false,shut,Bool.true_or,ite_true] at body
      cases body
    have canRead := Bool.eq_false_iff.mpr shut
    by_cases zero : it.remaining = 0
    · simp only [Bool.not_false,Bool.true_and,openQ,Bool.false_eq_true,ite_false,canRead,zero,beq_self_eq_true,
        Bool.false_or,ite_true] at body
      cases body
    by_cases empty : q.received.isEmpty = true
    · simp only [Bool.not_false,Bool.true_and,openQ,Bool.false_eq_true,ite_false,canRead,beq_eq_false_iff_ne.mpr zero,
        Bool.false_or,empty,ite_true] at body
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor)) at *))
      have task : getCurrentTask.run c = .ok (t,c) := by
        simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,row]; rfl
      have next : ∃ last, (block (.socket (.vsock (.receive it)))).run c = .ok (.blocked,last) := by
        unfold block getSyscallEntry modifyCurrentTask
        simp only [StateT.run_bind,task,ok_bind,saved,getCurrent,StateT.run_get,pure_bind,cur,StateT.run_pure]
        exact ⟨_,rfl⟩
      obtain ⟨last,blocked⟩ := next
      cases peerShut : q.peerWriteShut <;> by_cases nonblock : it.flags &&& Socket.Message.MSG_DONTWAIT != 0 <;>
        cases signal : t.signalPending <;>
        simp only [peerShut,Bool.false_eq_true,ite_false,ite_true,nonblock,
          StateT.run_bind,task,ok_bind,signal,blocked,StateT.run_pure] at body <;> cases body
    · have data := Bool.eq_false_iff.mpr empty
      have walk := receive_queue_walk c rfl conn false (by simpa using openQ) (by simpa using canRead) zero data
        pages row parent space growth single fits access
      rw [err] at walk
      exact walk

/-- `Transfer.receive` of a scalar read without flags other than `MSG_DONTWAIT` is the VSOCK
receive. -/
theorem scalarReceiveStop {c : Context} {it : SocketTransfer} {f id sock st t tid entry sp a why}
    (fd : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (found : c.kernel.socket? id = some sock) (proto : sock.protocolState = .vsock st)
    (flags : it.flags &&& ~~~Socket.Message.MSG_DONTWAIT = 0)
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (single : it.buffers = [⟨a,it.remaining⟩]) (fits : a + it.remaining ≤ Memory.Range.taskSize)
    (access : ∀ n ≤ it.remaining, sp.accessiblePrefix c.kernel.backing .write a n = n)
    (err : (Socket.Transfer.receive it).run c = .error why) :
    ReadStop c.kernel c why ∧ ∀ sid start count left, why ≠ .input (.grewStack sid start count left) := by
  have held : (Socket.heldSocket it.file).run c = .ok ((id,sock),c) := by
    simp only [Socket.heldSocket,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,pure_bind,fd,target,found,
      StateT.run_pure]
    rfl
  unfold Socket.Transfer.receive at err
  rw [StateT.run_bind,held,ok_bind] at err
  simp only [proto,flags,bne_self_eq_false,Bool.false_or,Bool.false_eq_true,ite_false] at err
  exact scalarVsockReadStop fd target found proto pages growth cur row space parent saved single fits access err

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
