import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- A successful quiet completion restores the caller's own saved RSP and
continuation. Its transition back to user mode preserves every PID-1 slot
that survived the syscall handler, even after a nested CALL. -/
theorem syscall_resume_frame {s u es} {r : Syscalls.Result} {v : BitVec 64}
    {caller : KernelData.PendingSyscall r.kernel pid1} (pending : r.kernel.pendingSyscall? pid1 = some caller)
    (outcome : r.outcome = .returns v) (signals : caller.task.signalPending = false)
    (notify : caller.task.rseqNotify = false)
    (done : Engine.completeSyscall P s pid1 r = .next u es) :
    Control.selected u ∧ u.RIP = caller.entry.returnPoint.rip ∧
    stackPtr u = caller.entry.context.get .rsp ∧ ∀ f, SlotSaved {s with external := r.kernel} f → SlotSaved u f := by
  let ret := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry v)
  have task : ret.external.task? pid1 = some {caller.task with phase := .user} := by
    simp [ret, Engine.resumeSyscall, task?_setTask]
  have quiet := VM.deliverSignals_quiet (p := P) (s := ret) (t := pid1)
    (by simp [task]; exact signals) (by simp [task,notify]) r.events none
  have same : u = ret := by
    simp only [Engine.completeSyscall, outcome, Rseq.guardTransition] at done
    split at done
    · split at done
      · -- A restart code is a gap, the clone-restart one included (lean-x86).
        have gaps : ∀ (c : Bool) g h, (if c = true then Step.Result.gap g else Step.Result.gap h) ≠
            Step.Result.next u es := by
          intro c _ _; cases c <;> simp
        exact absurd done (gaps _ _ _)
      · simp only [pending] at done
        change Engine.deliverSignals P ret pid1 r.events = .next u es at done
        exact (Step.Result.next.inj (quiet.symm.trans done)).1.symm
    · contradiction
  subst u
  have current : ret.external.current = some pid1 := caller.selected
  refine ⟨⟨current,by simp [task,Task.Phase.isUser]⟩,rfl,?_,?_⟩
  · change (caller.entry.context.set .rax v).get .rsp = caller.entry.context.get .rsp
    simp [Machine.ThreadContext.set,Machine.ThreadContext.get]
    rw [Vector.getElem_set_ne _ _ (by decide)]
  · intro f saved
    have before : r.kernel.task? pid1 = some caller.task := Option.get_mem caller.present
    intro j hj
    have value := saved j hj
    change Control.gateByte ret _ = _
    unfold Control.gateByte at value ⊢
    simp only [before,task,bind,Option.bind] at value ⊢
    exact value

/-- Restore the pending context and a particular frame after the syscall. -/
theorem syscall_resume_slot {s u f es} {r : Syscalls.Result} {v : BitVec 64}
    {caller : KernelData.PendingSyscall r.kernel pid1} (pending : r.kernel.pendingSyscall? pid1 = some caller)
    (outcome : r.outcome = .returns v) (signals : caller.task.signalPending = false)
    (notify : caller.task.rseqNotify = false)
    (saved : SlotSaved {s with external := r.kernel} f)
    (done : Engine.completeSyscall P s pid1 r = .next u es) :
    Control.selected u ∧ u.RIP = caller.entry.returnPoint.rip ∧
    stackPtr u = caller.entry.context.get .rsp ∧ SlotSaved u f := by
  obtain ⟨sel,ip,sp,keep⟩ := syscall_resume_frame pending outcome signals notify done
  exact ⟨sel,ip,sp,keep f saved⟩

end ProvableZdr.Gate.Proof.CallSetup
