import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectSchedule
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectExit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Engine completion can consume a pending entry, refresh the blocked task, or deliver
a default signal. Every held connect still comes from the successful handler's result. -/
theorem Kept.completion {s u : KernelState} {tid es} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel) (inactive : ∀ id t, r.kernel.task? id = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall P s tid r = .next u es) : Kept r.kernel u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    -- A returned restart code is one of two gaps (lean-x86 clone-restart split).
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
      have live : Files.DeliveryReady resumed.external := by
        refine ⟨ready.root, ?_, ready.actions⟩
        change ((r.kernel.setTask tid {c.task with phase := .user}).task? pid1).map _ = _
        rw [task?_setTask]
        split
        · subst tid
          have old := ready.init
          rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
          exact old
        · exact ready.init
      have stage : Kept r.kernel resumed.external := Kept.set (t := {c.task with phase := .user}) (fun _ held => by cases held)
      apply stage.trans (Kept.delivery live _ ran)
      intro t found
      change (r.kernel.setTask tid {c.task with phase := .user}).task? tid = some t at found
      simp only [task?_setTask, ite_true, Option.some.injEq] at found
      subst t
      exact inactive tid c.task (Option.get_mem c.present)
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | exact Kept.delivery ready (inactive _) ran | split at ran
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first
      | contradiction
      | (cases ran; first | exact Kept.tables rfl | exact (Kept.refl _).modify _ _ (fun t _ row held => ⟨t,row,held⟩))
      | split at ran


theorem Kept.forkHandler {k u : KernelData} (frame : ForkRows.Frame k u) : Kept k u := by
  cases frame with
  | unchanged => exact Kept.refl _
  | allocated _ _ _ _ rows => exact Kept.fork rows

end ProvableZdr.Gate.Proof.VsockConnect
