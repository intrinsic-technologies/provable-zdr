import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadSwitch
import ProvableZdr.Gate.Proof.Machine.Extra.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupReply

import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- Complete the actual caller's saved entry and process the signals it receives.
A parked peer retains its row when the caller returns to user mode. -/
theorem ThreadRows.returned {base s u tid actor r es val} (old : ThreadRows base s tid)
    (saved : StoredRows base tid r.kernel) (ready : Files.DeliveryReady r.kernel)
    (unregistered : ∀ t, r.kernel.task? actor = some t → t.rseq = none) (out : r.outcome = .returns val)
    (ran : Engine.completeSyscall P s actor r = .next u es) : ThreadRows base u tid := by
  obtain ⟨c,delivery⟩ := returning_delivery out ran
  obtain ⟨_,found,pending⟩ := pendingSyscall_lookup c
  let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry val)
  have rows : ThreadRows base resumed tid := old.install saved c.task _ c.selected (by
    rintro rfl
    have row := saved _ found
    rw [pending] at row
    exact (show StoredEntry base actor c.entry from row).2 val)
  have good : Files.DeliveryReady resumed.external :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set)
      ready found rfl
  apply rows.delivery (intr := none) (fun _ _ eq => nomatch eq) good _ delivery
  intro t hit
  change (r.kernel.setTask actor {c.task with phase := .user}).task? actor = some t at hit
  simp only [task?_setTask,ite_true,Option.some.injEq] at hit
  subst t; exact unregistered c.task found

/-- Completion installs PID 1's return context, clears the CPU on a block, or confirms
exit. Signal delivery retains the saved phases and the processor's system controls. -/
theorem thread_parent_complete {base s u tid r es} (old : ThreadRows base s tid)
    (saved : StoredRows base tid r.kernel) (ready : Files.DeliveryReady r.kernel)
    (unregistered : ∀ t, r.kernel.task? pid1 = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) : ThreadRows base u tid := by
  have idle {k : KernelData} (rows : StoredRows base tid k) (none_ : k.current = none) :
      ThreadRows base {s with external := k} tid :=
    .inactive old.cpu old.setup rows (fun _ _ cur => nomatch none_.symm.trans cur)
  cases out : r.outcome with
  | returns value => exact old.returned saved ready unregistered out ran
  | executes ip sp => exact (noExec ip sp out).elim
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked =>
    have refresh : StoredRows base tid (Rseq.scheduleRefreshFor r.kernel pid1) :=
      (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext.phase_stored)
        (PhaseFrame.modify r.kernel pid1 Rseq.scheduleRefresh (fun _ _ => rfl)) saved
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    repeat' first | contradiction | (cases ran; first | exact idle saved rfl | exact idle refresh rfl) | split at ran
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i no
    cases ran
    apply idle saved
    cases cur : r.kernel.current <;> first | rfl | simp [cur] at no

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext
