import ProvableZdr.Gate.Proof.MachineProcsTrap
import ProvableZdr.Gate.Proof.MachineProcsSchedule
import ProvableZdr.Gate.Proof.Files.SignalDequeue

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Removing a signal from a group's shared queue leaves the table checks and fork guard valid. -/
private theorem Facts.dequeueShared {k : KernelData} {child} (old : Facts k child)
    (pid : ProcessId) (info : Signal.Info) :
    Facts (k.modifyProcess pid fun p => {p with sharedPending := p.sharedPending.erase info}) child := by
  let u := k.modifyProcess pid fun p => {p with sharedPending := p.sharedPending.erase info}
  have frame : Staged k u := (Staged.refl old.tasks).modifyProcess _ _ (fun _ =>
    ⟨⟨rfl, rfl, id, id⟩, rfl, rfl⟩)
  have domain {index} (d : ProcessDomain k index) : ProcessDomain u index := by
    apply d.of_domains (u := u) (fun _ inside => inside)
    intro q mem
    obtain ⟨p, hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_, prior, _⟩ := frame.records q p hit
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some prior)
  have lookup {α : Type} (q : ProcessId) (f : Process → α)
      (same : ∀ p : Process, f {p with sharedPending := p.sharedPending.erase info} = f p) :
      (u.process? q).map f = (k.process? q).map f := by
    unfold u
    rw [process?_modifyProcess]
    split
    · subst q
      simp [Function.comp_def, same]
    · rfl
  have alive (q) : (u.process? q).any (·.exitStatus.isNone) = (k.process? q).any (·.exitStatus.isNone) := by
    have h := congrArg (fun o => o.getD false) (lookup q (fun p => p.exitStatus.isNone) (fun p => rfl))
    cases hu : u.process? q <;> cases hk : k.process? q <;> rw [hu, hk] at h <;> exact h
  have tasks := old.tasks
  change Facts u child
  refine ⟨domain old.domain, ?_, processesValid_refine old.groups old.noNotification frame.taskProc rfl
    (fun q => lookup q _ (fun _ => rfl)) rfl (fun q a found => ?_), ?_, ?_,
    old.leaders.of_tables rfl, old.noNotification, old.initParent.of_records ?_, old.waits.of_tasks rfl⟩
  · unfold KernelData.tasksValid at tasks ⊢
    have waits (w : Wait) : u.taskWaitValid w = k.taskWaitValid w := blockedWait_congr rfl w
    simp only [alive, waits]
    exact tasks
  · obtain ⟨b, before, r⟩ := frame.records q a found
    exact ⟨b, before, r.toProcRefines⟩
  · intro call _ number
    have found : k.task? pid1 = some call.task := Option.get_mem call.present
    have pending : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    have phase : call.task.phase = .syscall call.entry := by
      cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
    obtain ⟨prior, hit, _, entry⟩ := pendingSyscall?_of (k := k) call.selected found phase
    exact domain (old.fork prior hit (by rw [entry]; exact number))
  · intro q a found notInit
    obtain ⟨b, before, r⟩ := frame.records q a found
    exact r.parentThread.trans (old.parents q b before notInit)
  · intro a found
    obtain ⟨b, before, r⟩ := frame.records .namespaceInit a found
    exact ⟨b, before, r.parentThread⟩

/-- Signal delivery removes the first deliverable signal and recomputes its thread's wake flag. -/
theorem Facts.dequeue {k : KernelData} {child tid task} (old : Facts k child)
    (found : k.task? tid = some task) (info : Signal.Info) :
    Facts (Files.dequeueSignal k tid task info) child := by
  unfold Files.dequeueSignal
  dsimp only
  split
  · have prior := old.setTask_view found {task with pendingSignals := task.pendingSignals.erase info}
        rfl (.inr rfl)
    apply prior.modifyTask_view <;> intros <;> first | rfl | exact .inr rfl
  · apply (old.dequeueShared _ _).modifyTask_view <;> intros <;> first | rfl | exact .inr rfl

end ProvableZdr.Gate.Proof.Procs
