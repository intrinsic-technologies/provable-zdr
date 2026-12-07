import ProvableZdr.Gate.Contracts.Wire.PacketKernel
import ProvableZdr.Gate.Proof.ReplyCut

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The state left by a credit-limited write. The saved syscall and iterator
identify the original buffer, the accepted count, and the retained socket. -/
structure CreditBlock (u : KernelState) (c : Call) (ch : SessionFd) (f : Frame) (stop : Nat) : Prop where
  away : u.external.current ≠ some pid1
  held : ∃ task entry it, u.external.task? pid1 = some task ∧
    task.phase = .blocked entry (.socket (.vsock (.send it))) ∧
    (Engine.syscallNumber entry.context).toNat = 1 ∧ Engine.syscallArguments entry.context = c.args ∧
    it.file = ch.ofd ∧ it.completed = stop ∧ it.completed + it.remaining = f.encode.size ∧
    it.buffers = Syscalls.Files.advanceBuffers [⟨0x5510e1,f.encode.size⟩] it.completed
  peer : ∃ file, u.external.openFiles.openFiles.get? ch.ofd = some file ∧
    installed.vsock.socketId file = some ch.socket ∧ installed.vsock.peer u file = some (3,5000)

/-- Any next decision observing a PID 1 syscall must resume the saved write. -/
theorem CreditBlock.resume {s c ch f stop d u es other} (cut : CreditBlock s c ch f stop)
    (call : (Edge.mk s d u es).call = some other) (pid : other.tid = pid1) :
    (∃ ans, d = .resume pid1 ans) ∧ other.args = c.args ∧ other.nr = 1 := by
  obtain ⟨task,entry,it,found,blocked,nr,args,_⟩ := cut.held
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call,cur] at call
    | some tid =>
      cases pend : s.external.pendingSyscall? tid <;> simp [Edge.call,cur,pend] at call
      subst other
      exact (cut.away (pid ▸ cur)).elim
  case resume tid answers =>
    cases look : s.external.task? tid with
    | none => simp [Edge.call,look] at call
    | some t =>
      cases phase : t.phase <;> simp [Edge.call,look,phase] at call
      subst other
      change tid = pid1 at pid
      subst tid
      obtain rfl := Option.some.inj (found.symm.trans look)
      rw [blocked] at phase
      cases phase
      exact ⟨⟨_,rfl⟩,args,nr⟩

theorem CreditBlock.cuts {h : List Edge} {e c ch f stop w} (cut : CreditBlock e.after c ch f stop)
    (life : ChildLifetime h e.before) (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (frame : PacketKernelFacts e.before e.after) (pending : SendPendingCut installed (h ++ [e]))
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte e.after a = none) :
    MachineCuts installed (h ++ [e]) e.after w ∧ KillCut installed (h ++ [e]) e.after ∧
      ChildLifetime (h ++ [e]) e.after := by
  obtain ⟨task,entry,it,found,blocked,nr,_⟩ := cut.held
  have away := cut.away
  have keep : childAfter (outstandingChild h) e = outstandingChild h := by simp [childAfter,call,pid,write]
  refine ⟨⟨fun record => (away record.1).elim, fun cur => (away cur).elim,
    fun cur => (away cur).elim, fun cur => (away cur).elim, ?_, fun selected => (away selected.1).elim,
    pending,low⟩, ⟨fun user => (away user.1).elim,fun user => (away user.1).elim,?_⟩,
    life.advance keep frame.taskKeys frame.groupKeys (fun _ _ cur => (away cur).elim)⟩
  · rintro (⟨ctx,context,_⟩ | ⟨t,ent,other,phase,pause⟩)
    · simp [Control.scrubContext,found,blocked] at context
    · obtain rfl := Option.some.inj (found.symm.trans other)
      simp [blocked,Task.Phase.syscallEntry?] at phase
  · intro t ent other phase kill
    obtain rfl := Option.some.inj (found.symm.trans other)
    rcases phase with sys | ⟨wait,ph⟩
    · rw [blocked] at sys; contradiction
    · rw [blocked] at ph
      cases ph
      omega

end ProvableZdr.Gate.Contracts.Wire
