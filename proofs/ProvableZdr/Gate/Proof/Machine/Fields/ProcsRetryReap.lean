import ProvableZdr.Gate.Proof.Machine.ProcessGroups

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs

local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨by
  rintro ⟨a⟩ ⟨b⟩ eq
  simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
  exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩

private theorem erased_sublist (m : Std.TreeMap ProcessId Process) (pid : ProcessId) :
    (m.erase pid).toList.Sublist m.toList := by
  have same : (m.erase pid).Equiv (m.filter (fun key _ => key != pid)) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro key
    rw [Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_filter']
    by_cases eq : key = pid
    · subst key; simp
    · cases m[key]? <;> simp [Option.filter, eq, Ne.symm eq]
  rw [same.toList_eq, Std.TreeMap.toList_filter]
  exact List.filter_sublist

private theorem counted_sublist {small large : List Nat} {bound : Nat} (sub : small.Sublist large)
    (counted : large.all (fun n => n < bound && large.count n == 1) = true) :
    small.all (fun n => n < bound && small.count n == 1) = true := by
  apply List.all_eq_true.mpr
  intro n mem
  have h := List.all_eq_true.mp counted n (sub.subset mem)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  have lo := List.count_pos_iff.mpr mem
  have hi := sub.count_le n
  exact ⟨h.1, by omega⟩

local macro "pidIds" : term => `(LinuxUser.KernelData.pidIdentitiesValid)

/-- Erasing a collected process preserves the uniqueness and allocation bounds
of the identities of all surviving groups. -/
private theorem erased_ids {k : KernelData} (pid : ProcessId) (valid : pidIds k = true) :
    pidIds {k with processes := k.processes.erase pid} = true := by
  apply counted_sublist _ valid
  exact (erased_sublist k.processes pid).filterMap _

/-- A zombie has no live task. Removing its process record therefore retains
every task's live group and every remaining process's row checks. -/
theorem erase_zombie {k : KernelData} {child pid zombie}
    (old : Facts k child) (found : k.process? pid = some zombie)
    (dead : zombie.exitStatus.isSome = true) (other : pid ≠ .namespaceInit) :
    Facts {k with processes := k.processes.erase pid} child := by
  let u := {k with processes := k.processes.erase pid}
  change Facts u child
  have lookup (p : ProcessId) : u.process? p = if p = pid then none else k.process? p := by
    by_cases eq : p = pid
    · subst p; simp [u, KernelData.process?]
    · simp [u, KernelData.process?, Std.TreeMap.getElem?_erase, Ne.symm eq, eq]
  have mems (p : ProcessId) (m : p ∈ u.processes) : p ∈ k.processes := (Std.TreeMap.mem_erase.mp m).2
  refine ⟨old.domain.of_domains (fun _ m => m) mems, ?_, ?_, ?_, ?_, old.leaders.of_tables rfl,
    old.noNotification, old.initParent.of_records ?_, old.waits.of_tasks rfl⟩
  · have v := old.tasks
    unfold KernelData.tasksValid at v ⊢
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(Bool.and_eq_true_iff.mp v).1, List.all_eq_true.mpr ?_⟩
    intro pair inside
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 pair inside
    rcases pair with ⟨id,t⟩
    dsimp only at row ⊢
    have ne : t.process ≠ pid := by
      intro same
      have live := row
      simp only [Bool.and_eq_true] at live
      have alive := live.1.1.1.1.1.2
      rw [same, found] at alive
      cases ex : zombie.exitStatus <;> simp [ex] at dead alive
    rw [lookup, ite_eq_right ne]
    simpa only [show u.taskWaitValid = k.taskWaitValid from funext (blockedWait_congr rfl)] using row
  · have v := old.groups
    unfold KernelData.processesValid at v ⊢
    simp only [Bool.and_eq_true] at v ⊢
    refine ⟨⟨⟨erased_ids pid v.1.1.1, ?_⟩, ?_⟩, ?_⟩
    · rw [lookup, ite_eq_right (Ne.symm other)]
      exact v.1.1.2
    · rw [show u.notifyingChild = none from old.noNotification]; rfl
    · exact List.all_eq_true.mpr (fun x h => List.all_eq_true.mp v.2 x ((erased_sublist _ pid).subset h))
  · intro call _ nr
    have source : k.task? pid1 = some call.task := Option.get_mem call.present
    have saved : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    have phase : call.task.phase = .syscall call.entry := by
      cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?]
    obtain ⟨prior, hit, _, e⟩ := pendingSyscall?_of (k := k) call.selected source phase
    exact (old.fork prior hit (by rw [e]; exact nr)).of_domains (fun _ m => m) mems
  · intro p g hit ne
    rw [lookup] at hit
    split at hit <;> first | contradiction | exact old.parents p g hit ne
  · intro g hit
    rw [lookup, ite_eq_right (Ne.symm other)] at hit
    exact ⟨g, hit, rfl⟩

/-- A waitable non-init group accounts for the optional child. Its task has
already departed, so the calling task is the only row and cannot be retargeted
by the scan for other waiters. -/
theorem reap_account_state {k : KernelData} {tid caller entry child pid zombie}
    (state : HandlerState child k) (row : k.task? tid = some caller)
    (calling : caller.phase = .syscall entry) (found : k.process? pid = some zombie)
    (dead : zombie.exitStatus.isSome = true) (other : pid ≠ .namespaceInit)
    (usage : ResourceUsage) :
    HandlerState child ((k.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})) := by
  have old := state.facts
  have domain := domain_of_child_group (id := pid.leaderTid) old
    (fun h => other (congrArg Tid.toProcessId h)) found
  have gone := ProcessDomain.departed old.tasks old.groups found dead
  have unique {key : Tid} {t : Task} (hit : k.task? key = some t) : key = pid1 := by
    have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
    rcases domain.task key mem with init | eq
    · exact init
    · exact (gone ((Option.some.inj eq) ▸ mem)).elim
  have kept (q : Tid) : (k.reapProcess pid).task? q = k.task? q := by
    cases hit : k.task? q with
    | none =>
      simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_map] at hit ⊢
      rw [hit]; rfl
    | some t =>
      cases (unique hit).trans (unique row).symm
      cases Option.some.inj (hit.symm.trans row)
      exact (Contracts.Attempt.reap_frame k pid caller.process id).2.2.2 _ _ hit
        (fun _ _ h => by rw [calling] at h; contradiction)
  let erased := {k with processes := k.processes.erase pid}
  have erasedFacts : Facts erased child := erase_zombie old found dead other
  have retargeted := erasedFacts.of_rows (k.reapProcess pid).tasks
    (fun q => congrArg (Option.map rowView) (kept q)) (fun e hit => by
      change ((k.reapProcess pid).task? pid1).bind _ = _ at hit
      rwa [kept] at hit)
  have reapedFacts : Facts (k.reapProcess pid) child :=
    (MemoryFrame.update _ _ _ rfl).holds retargeted
  have reaped : HandlerState child (k.reapProcess pid) :=
    ⟨reapedFacts, ⟨state.noKvm.files, state.noKvm.vms⟩, (Handled.reap k pid).ready state.ready,
      state.empty⟩
  exact (reaped.modifyProcess caller.process (fun p => {p with reapedUsage := p.reapedUsage.add usage})
    (fun _ => ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩) (fun _ => rfl))

theorem reap_account {k : KernelData} {tid caller entry child pid zombie}
    (state : HandlerState child k) (row : k.task? tid = some caller)
    (calling : caller.phase = .syscall entry) (found : k.process? pid = some zombie)
    (dead : zombie.exitStatus.isSome = true) (other : pid ≠ .namespaceInit)
    (usage : ResourceUsage) :
    Facts ((k.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})) child :=
  (reap_account_state state row calling found dead other usage).facts

end ProvableZdr.Gate.Proof.Procs.Retry
