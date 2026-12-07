import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Receive

/-- Completing another task's syscall preserves PID 1's phase, including the saved
entry, across signal delivery and rseq refresh. -/
theorem child_completion_pid1_exact {s u : KernelState} {r : Syscalls.Result} {tid es}
    (hc : ChildCtx r.kernel) (child : tid ≠ pid1)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? pid1).map Task.phase = (r.kernel.task? pid1).map Task.phase := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    -- A returned restart code is one of two gaps (lean-x86 clone-restart split).
    split at done_
    · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases pending : r.kernel.pendingSyscall? tid with
    | none => simp [pending] at done_
    | some call =>
      simp only [pending] at done_
      have other := hc.nonInit tid call.task (TaskAt.lookup call.toTaskAt) child
      have kept := Pid1Keep.setTask_other r.kernel tid {call.task with phase := .user} child other
      have next := kept.ctx hc
      have delivered := phaseExact_deliverSignals (Pid1Keep.deliveryReady next) child
        (fun task row => next.nonInit _ task row child) done_
      exact delivered.1.trans (phaseExact_setTask_other r.kernel tid _ child).1
  | executes entry stack =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i actor caller before current _ _ _
    have ne : actor ≠ pid1 := fun eq => hc.notCur (current.trans (congrArg some eq))
    exact (phaseExact_deliverSignals (Pid1Keep.deliveryReady hc) ne
      (fun task row => hc.nonInit _ task row ne) done_).1
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_
    · cases done_; rfl
    · split at done_ <;> try contradiction
      split at done_ <;> try contradiction
      cases done_
      exact (phaseExact_modifyTask_other r.kernel tid _ child).1
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_; rfl
  | restores ctx fp => exact (noRestore ctx fp out).elim

end ProvableZdr.Gate.Proof.KernelFrame
