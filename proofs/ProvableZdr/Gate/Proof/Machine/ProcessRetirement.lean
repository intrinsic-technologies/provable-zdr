import ProvableZdr.Gate.Proof.Machine.ProcessPublication

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The retired leader's group remains until its wait status has been published. -/
structure Retirement (k u : KernelData) (tid : Tid) : Prop where
  idle : u.current = none
  task : ∀ key, u.task? key = if tid = key then none else k.task? key
  other : ∀ q, tid.toProcessId ≠ q → u.process? q = k.process? q
  group : ∃ before after, k.process? tid.toProcessId = some before ∧
    u.process? tid.toProcessId = some after ∧ after.pidIdentity = before.pidIdentity ∧
    after.parentThread = before.parentThread ∧ after.exitedLeader.isSome
  execs : u.pendingExecs = k.pendingExecs
  rest : restView u = restView k
  root : u.hostFacts.nestedPidNamespace = k.hostFacts.nestedPidNamespace

namespace Retirement
variable {k u : KernelData} {tid : Tid}

theorem publish (r : Retirement k u tid) (status reported : ExitStatus) :
    Publication k (u.modifyProcess tid.toProcessId fun p =>
      {p with groupExit := some status, leaderExitStatus := some reported}) tid := by
  refine ⟨r.idle, r.task, ?_, ?_, r.execs, ?_⟩
  · intro q diff
    rw [process?_modifyProcess, ite_eq_right diff, r.other q diff]
  · obtain ⟨before, after, was, now, identity, parent, saved⟩ := r.group
    refine ⟨before, {after with groupExit := some status, leaderExitStatus := some reported}, was, ?_, identity, parent, rfl, saved⟩
    rw [process?_modifyProcess, ite_eq_left rfl, now]; rfl
  · exact r.rest

private def removeLeader (k : KernelData) (tid : Tid) (task : Task) : KernelData :=
  let saved := k.modifyProcess tid.toProcessId fun g =>
    {g with exitedLeader := some ⟨task.credentials, task.blockedSignals⟩}
  {saved with
    current := none
    tasks := k.tasks.erase tid
    time.observations := k.time.observations.erase (.threadCpu tid)}

private theorem remove {base : KernelData} (task : Task) {group mid : Process}
    (found : base.process? tid.toProcessId = some group) (atMid : k.process? tid.toProcessId = some mid)
    (identity : mid.pidIdentity = group.pidIdentity) (parent : mid.parentThread = group.parentThread)
    (other : ∀ q, tid.toProcessId ≠ q → k.process? q = base.process? q)
    (tasks : k.tasks = base.tasks) (execs : k.pendingExecs = base.pendingExecs)
    (rest : restView k = restView base) (root : k.hostFacts = base.hostFacts) :
    Retirement base (removeLeader k tid task) tid := by
  refine ⟨rfl, ?_, ?_, ?_, execs, rest, congrArg (·.nestedPidNamespace) root⟩
  · intro key
    change (k.tasks.erase tid).get? key = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    by_cases same : tid = key
    · subst key; simp
    · rw [ite_eq_right same, ite_eq_right (fun eq => same (Std.LawfulEqCmp.eq_of_compare eq))]
      exact congrArg (fun t : Std.TreeMap Tid Task compare => t[key]?) tasks
  · intro q diff
    change (k.modifyProcess tid.toProcessId _).process? q = _
    rw [process?_modifyProcess, ite_eq_right diff, other _ diff]
  · refine ⟨group, {mid with exitedLeader := some ⟨task.credentials, task.blockedSignals⟩}, found, ?_, identity, parent, rfl⟩
    change (k.modifyProcess tid.toProcessId _).process? tid.toProcessId = _
    rw [process?_modifyProcess, ite_eq_left rfl, atMid]; rfl

theorem retire (k : KernelData) (tid : Tid) (task : Task) (group : Process)
    (found : k.task? tid = some task) (record : k.process? tid.toProcessId = some group) :
    Retirement k (VM.retireExitTask k tid tid.toProcessId) tid := by
  have lookup : (k.retireSignalTarget tid.toProcessId tid).task? tid = some task := by
    unfold KernelData.retireSignalTarget; split <;> exact found
  have shape : VM.retireExitTask k tid tid.toProcessId =
      removeLeader (k.retireSignalTarget tid.toProcessId tid) tid task := by
    unfold VM.retireExitTask
    simp only [show tid.toProcessId.leaderTid = tid from rfl, beq_self_eq_true, ite_true,
      KernelData.rememberLeader, lookup, Id.run, removeLeader]
    rfl
  have changed (target : Option Tid) : Retirement k
      (removeLeader (k.modifyProcess tid.toProcessId (fun p => {p with signalTarget := target})) tid task) tid := by
    refine remove (k := k.modifyProcess tid.toProcessId (fun p => {p with signalTarget := target}))
      (mid := {group with signalTarget := target}) task record ?_ rfl rfl ?_ rfl rfl rfl rfl
    · rw [process?_modifyProcess, ite_eq_left rfl, record]; rfl
    · intro q diff; rw [process?_modifyProcess, ite_eq_right diff]
  rw [shape]
  unfold KernelData.retireSignalTarget
  split
  · exact remove task record record rfl rfl (fun _ _ => rfl) rfl rfl rfl rfl
  · exact changed _

end Retirement
end ProvableZdr.Gate.Proof.Procs
