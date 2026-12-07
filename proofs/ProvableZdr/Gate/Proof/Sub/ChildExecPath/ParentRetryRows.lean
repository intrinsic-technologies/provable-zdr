import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTaskRows
import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack KernelFrame

private theorem traced_rows {s tid k u} {t e w} (old : StoredRows s tid k) (other : tid ≠ pid1)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (found : k.task? pid1 = some t) (gate : GateWait w) (trace : Resume.RetryTrace k u pid1 t e w) :
    StoredRows s tid u := by
  cases trace with
  | @intro op c mid out committed es pick active ran recorded release =>
    let start := Resume.started k pid1 t e
    let F := ParentTaskRows s tid
    have selected : ParentTaskRows s tid {k with current := some pid1} :=
      ⟨old,fun eq => other (Option.some.inj eq).symm⟩
    have startRows : ParentTaskRows s tid start := selected.selected rfl _
    have startReady := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
      ProvableZdr.Gate.Proof.Resume.started_ready) (entry := e) found ready
    have initial : KfFields.RetryWalk.State F c.kernel := active ▸
      ⟨startRows,startReady,⟨free.files,free.vms⟩,sockets⟩
    have acted := KfFields.RetryWalk.chosen (F := F) gate pick initial ran
    have last : ParentTaskRows s tid committed := by
      cases recorded with
      | returns i t val sel row => exact acted.1.selected sel _
      | blocked | exits => exact acted.1
    let final := {committed with current := Resume.restoredSelection k committed out}
    exact (show StoredRows s tid final from last.rows).tables (KernelStop.tasks_after_release release)

private theorem retry_step_rows {s tid} {c last : Context} {v} (other : tid ≠ pid1)
    (old : StoredRows s tid c.kernel) (ready : Files.DeliveryReady c.kernel)
    (free : VM.NoKvm c.kernel) (sockets : OnlyVsockSockets c.kernel)
    (waits : ∀ t e w, c.kernel.task? pid1 = some t → t.phase = .blocked e w → GateWait w)
    (ran : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run c = .ok (v,last)) :
    StoredRows s tid last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨val,mid,body,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,blocked,_,_,trace⟩ := Resume.resumeStep_trace ready sockets waits body
  have kept := traced_rows old other ready free sockets found (waits _ _ _ found blocked) trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,done_⟩ := run_bind_ok tail
    cases done_
    exact kept.tables (Files.driver_tasks sweep)
  · cases tail; exact kept

/-- A retry temporarily installs PID 1's entry. A different child's stored
registers survive selection, the wait body, outcome recording and release. -/
theorem stored_parent_resume {base s u tid answers es} (mi : MachineInv s) (other : tid ≠ pid1)
    (old : StoredRows base tid s.external)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : StoredRows base tid u.external := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,finish⟩ := Resume.run_value ran
  change StoredRows base tid r.kernel
  rw [finish]
  obtain ⟨_,facts⟩ := mi.procs
  unfold Syscalls.resume at body
  apply stack_retries (Q := fun _ k => StoredRows base tid k) _ body
  intro c last value grows action
  have prior := grows.induct_state (A := fun k => Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k)
    ⟨Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.pid1.noKvm,mi.sockets⟩ (by
      intro k id start count region upper h
      unfold StackGrowth.grow; split <;>
        exact ⟨⟨h.1.root,h.1.init,h.1.actions⟩,⟨h.2.1.files,h.2.1.vms⟩,h.2.2⟩)
  exact retry_step_rows other (old.tables grows.quiet.tasks) prior.1 prior.2.1 prior.2.2
    ((facts.waits.of_tasks grows.quiet.tasks) pid1) action

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
