import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.ScheduleRows
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A task still outside exit work can only have lost pending signals. -/
def TaskQueue (before after : Task) : Prop :=
  after.exitWork = none → before.exitWork = none ∧ after.pendingSignals ⊆ before.pendingSignals

/-- A group whose exit is still undecided retains its published status
and can only have lost shared pending signals. -/
def GroupQueue (before after : Process) : Prop :=
  after.groupExit = none → before.groupExit = none ∧
    after.exitStatus = before.exitStatus ∧ after.sharedPending ⊆ before.sharedPending

structure ActiveQueues (k u : KernelData) : Prop where
  tasks : ∀ id t, u.task? id = some t → ∃ b, k.task? id = some b ∧ TaskQueue b t
  groups : ∀ id p, u.process? id = some p → ∃ b, k.process? id = some b ∧ GroupQueue b p

theorem TaskQueue.refl (t : Task) : TaskQueue t t := fun active => ⟨active, fun _ h => h⟩
theorem GroupQueue.refl (p : Process) : GroupQueue p p :=
  fun active => ⟨active, rfl, fun _ h => h⟩

theorem ActiveQueues.same {k u : KernelData} (tasks : u.tasks = k.tasks)
    (groups : u.processes = k.processes) : ActiveQueues k u :=
  ⟨fun _ t row => ⟨t, by simpa only [KernelData.task?, tasks] using row, .refl t⟩,
    fun _ p row => ⟨p, by simpa only [KernelData.process?, groups] using row, .refl p⟩⟩

theorem ActiveQueues.trans {k v u} (a : ActiveQueues k v) (b : ActiveQueues v u) : ActiveQueues k u := by
  constructor
  · intro id t row
    obtain ⟨mid, found, last⟩ := b.tasks id t row
    obtain ⟨old, hit, first⟩ := a.tasks id mid found
    refine ⟨old, hit, fun active => ?_⟩
    obtain ⟨active, sub⟩ := last active
    obtain ⟨active, sub'⟩ := first active
    exact ⟨active, sub.trans sub'⟩
  · intro id p row
    obtain ⟨mid, found, last⟩ := b.groups id p row
    obtain ⟨old, hit, first⟩ := a.groups id mid found
    refine ⟨old, hit, fun active => ?_⟩
    obtain ⟨active, status, sub⟩ := last active
    obtain ⟨active, status', sub'⟩ := first active
    exact ⟨active, status.trans status', sub.trans sub'⟩

theorem ActiveQueues.modifyTask (k : KernelData) (id f) (ok : ∀ t, TaskQueue t (f t)) :
    ActiveQueues k (k.modifyTask id f) := by
  refine ⟨?_, fun _ p atP => ⟨p, atP, .refl p⟩⟩
  intro q t got
  rw [task?_modifyTask] at got
  split at got
  · subst q
    obtain ⟨b, was, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨b, was, ok b⟩
  · exact ⟨t, got, .refl t⟩

theorem ActiveQueues.setTask (k : KernelData) (id t) {b} (row : k.task? id = some b)
    (ok : TaskQueue b t) : ActiveQueues k (k.setTask id t) := by
  refine ⟨?_, fun _ p atP => ⟨p, atP, .refl p⟩⟩
  intro q new got
  rw [task?_setTask] at got
  split at got
  · subst q
    cases got
    exact ⟨b, row, ok⟩
  · exact ⟨new, got, .refl new⟩

theorem ActiveQueues.modifyGroup (k : KernelData) (id f) (ok : ∀ p, GroupQueue p (f p)) :
    ActiveQueues k (k.modifyProcess id f) := by
  refine ⟨fun _ t atT => ⟨t, atT, .refl t⟩, ?_⟩
  intro q p got
  simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i same
    obtain rfl : id = q := Std.LawfulEqOrd.eq_of_compare same
    obtain ⟨b, was, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨b, was, ok b⟩
  · exact ⟨p, got, .refl p⟩

/-- For an active task in an undecided group, the published exit status is
the only way the projection can record a fatal kill. -/
theorem ActiveQueues.queued_dying {s u : KernelState} (queues : ActiveQueues s.external u.external)
    (old : MachineSignals.ActiveSigkillQueuedDying s) : MachineSignals.ActiveSigkillQueuedDying u := by
  intro id t p row group active undecided info queued number
  obtain ⟨b, was, rel⟩ := queues.tasks id t row
  obtain ⟨g, had, grel⟩ := queues.groups id.toProcessId p group
  obtain ⟨before, privateSub⟩ := rel active
  obtain ⟨prior, status, sharedSub⟩ := grel undecided
  have killed := old id b g was had before prior info (queued.imp (fun h => privateSub h) (fun h => sharedSub h)) number
  let fatal : ExitStatus → Bool := fun st => match st with
    | .killed sig _ => sig == Signal.SIGKILL
    | _ => false
  change ((s.external.process? id.toProcessId).any (fun x => x.groupExit.any fatal || x.exitStatus.any fatal) ||
    (s.external.task? id).any (fun x => x.exitWork.any (fun w => fatal w.status))) = true at killed
  change ((u.external.process? id.toProcessId).any (fun x => x.groupExit.any fatal || x.exitStatus.any fatal) ||
    (u.external.task? id).any (fun x => x.exitWork.any (fun w => fatal w.status))) = true
  simpa only [row, group, was, had, Option.any_some, active, before, undecided, prior, status,
    Option.any_none, Bool.false_or, Bool.or_false] using killed

end ProvableZdr.Gate.Proof.ScheduleRows
