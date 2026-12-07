import ProvableZdr.Gate.Proof.Machine.ProcessMemory
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryRows
import ProvableZdr.Gate.Proof.Machine.ScheduleQueues

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserProofs Walk

private def killed : ExitStatus → Bool
  | .killed sig _ => sig == Signal.SIGKILL
  | _ => false

/-- With an active task and group, only the published status can witness
death by SIGKILL. This form uses just the two rows read by the field. -/
structure Rows (k : KernelData) : Prop where
  mask : ∀ id t, k.task? id = some t → Signal.member t.blockedSignals Signal.SIGKILL = false
  queue : ∀ id t p, k.task? id = some t → k.process? id.toProcessId = some p →
    t.exitWork = none → p.groupExit = none → ∀ i : Signal.Info,
    i ∈ t.pendingSignals ∨ i ∈ p.sharedPending → i.number = Signal.SIGKILL → p.exitStatus.any killed = true

theorem Rows.of_fields {s : KernelState}
    (old : MachineSignals.NoTaskBlocksSigkill s ∧ MachineSignals.ActiveSigkillQueuedDying s) : Rows s.external := by
  refine ⟨old.1, ?_⟩
  intro id t p row group active live i queued number
  have dying := old.2 id t p row group active live i queued number
  change ((s.external.process? id.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
    (s.external.task? id).any (fun t => t.exitWork.any (fun w => killed w.status))) = true at dying
  simpa only [group, row, Option.any_some, live, active, Option.any_none, Bool.false_or, Bool.or_false] using dying

theorem Rows.fields {s : KernelState} (h : Rows s.external) :
    MachineSignals.NoTaskBlocksSigkill s ∧ MachineSignals.ActiveSigkillQueuedDying s := by
  refine ⟨h.mask, ?_⟩
  intro id t p row group active live i queued number
  change ((s.external.process? id.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
    (s.external.task? id).any (fun t => t.exitWork.any (fun w => killed w.status))) = true
  simpa only [group, row, Option.any_some, live, active, Option.any_none, Bool.false_or, Bool.or_false] using
    h.queue id t p row group active live i queued number

theorem Rows.tables {k u : KernelData} (h : Rows k) (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : Rows u :=
  ⟨fun id t hit => h.mask id t (by simpa only [KernelData.task?, tasks] using hit),
   fun id t p hit found => h.queue id t p (by simpa only [KernelData.task?, tasks] using hit)
     (by simpa only [KernelData.process?, groups] using found)⟩

theorem Rows.grow {k : KernelData} (h : Rows k) (id start count perm kind) :
    Rows (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact h.tables rfl rfl

theorem Rows.memory {k u : KernelData} (h : Rows k) (frame : Procs.MemoryFrame k u) : Rows u := by
  cases frame; exact h.tables rfl rfl

structure TaskStep (old new : Task) : Prop where
  mask : Signal.member old.blockedSignals Signal.SIGKILL = false →
    Signal.member new.blockedSignals Signal.SIGKILL = false
  active : new.exitWork = none → old.exitWork = none
  pending : new.exitWork = none → ∀ i ∈ new.pendingSignals, i.number = Signal.SIGKILL → i ∈ old.pendingSignals

theorem TaskStep.refl (t : Task) : TaskStep t t := ⟨id,id,fun _ _ mem _ => mem⟩

theorem Rows.taskSteps {k u : KernelData} (h : Rows k) (groups : u.processes = k.processes)
    (rows : ∀ id t, u.task? id = some t → ∃ b, k.task? id = some b ∧ TaskStep b t) : Rows u := by
  constructor
  · intro id t found
    obtain ⟨b, hit, step⟩ := rows id t found
    exact step.mask (h.mask id b hit)
  · intro id t p found group active live i mem number
    obtain ⟨b, hit, step⟩ := rows id t found
    exact h.queue id b p hit (by simpa only [KernelData.process?, groups] using group) (step.active active) live i
      (mem.imp (fun m => step.pending active i m number) (fun v => v)) number

theorem Rows.modify {k : KernelData} (h : Rows k) (tid : Tid) (f : Task → Task)
    (each : ∀ t, k.task? tid = some t → TaskStep t (f t)) : Rows (k.modifyTask tid f) := by
  apply h.taskSteps (u := k.modifyTask tid f) rfl
  intro id t found
  rw [task?_modifyTask] at found
  split at found
  · subst id
    obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨b, hit, each b hit⟩
  · exact ⟨t, found, .refl t⟩

theorem Rows.exiting {k : KernelData} (h : Rows k) (tid : Tid) (work : Task.ExitWork) :
    Rows {k.modifyTask tid (fun t => {t with phase := .exiting work}) with current := none} := by
  have post := h.modify tid (fun t => {t with phase := .exiting work})
    (fun t _ => by
      constructor
      · exact id
      · intro bad; cases bad
      · intro bad; cases bad)
  exact post.tables rfl rfl

end ProvableZdr.Gate.Proof.MaskSteps
