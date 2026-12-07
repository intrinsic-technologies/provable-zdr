import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

namespace ProvableZdr.Gate.Proof.Procs.ExecCall
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The de-threaded child keeps its public TID. Both the pre-cleanup kernel and the
installed image replace that row and update its existing process record. -/
structure Tables (k u : KernelData) (tid : Tid) (before after : Task) : Prop where
  row : k.task? tid = some before
  selected : u.current = some tid
  tasks : ∀ key, u.task? key = if tid = key then some after else k.task? key
  group : after.process = before.process
  groups : ∀ pid p, u.process? pid = some p → ∃ prev, k.process? pid = some prev ∧ ProcStaged p prev
  live : ∀ pid, (k.process? pid).any (·.exitStatus.isNone) = true → (u.process? pid).any (·.exitStatus.isNone) = true
  identities : ∀ pid, (u.process? pid).map (·.pidIdentity) = (k.process? pid).map (·.pidIdentity)
  reaper : u.namespaceReaper = k.namespaceReaper
  counter : u.nextPidIdentity = k.nextPidIdentity
  notification : u.notifyingChild = k.notifyingChild
  empty : u.pendingExecs.isEmpty = true
  files : u.openFiles = k.openFiles

private theorem tasks_valid {k u tid a b child} (f : Tables k u tid a b) (old : HandlerState child k)
    (plain : b.phase = .user ∨ ∃ e, b.phase = .syscall e)
    (registered : b.rseq.all RseqRegistration.valid = true) (notify : (!b.rseqNotify || b.rseq.isSome) = true)
    (resources : (u.spaces.contains b.space && u.fileTables.contains b.fileTable && u.fsContexts.contains b.fsContext) = true)
    (other : ∀ key (t : Task), tid ≠ key → k.task? key = some t →
      (k.spaces.contains t.space && k.fileTables.contains t.fileTable && k.fsContexts.contains t.fsContext) = true →
      (u.spaces.contains t.space && u.fileTables.contains t.fileTable && u.fsContexts.contains t.fsContext) = true) :
    u.tasksValid = true := by
  have atId : u.task? tid = some b := by rw [f.tasks, ite_eq_left rfl]
  have contains : u.tasks.contains tid = true := Std.TreeMap.contains_iff_mem.mpr
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atId))
  have nilExecs : u.pendingExecs.toList = [] := List.isEmpty_iff.mp (by rw [Std.TreeMap.isEmpty_toList, f.empty])
  have notExec : (b.phase != .exec) = true := by rcases plain with ph | ⟨_, ph⟩ <;> rw [ph] <;> rfl
  unfold KernelData.tasksValid KernelData.currentTask?
  simp only [f.selected, Option.all_some, Option.bind_some, contains, atId, notExec,
    Bool.true_or, Bool.true_and, nilExecs, List.all_nil]
  apply Bool.and_eq_true_iff.mpr ⟨by rcases plain with ph | ⟨_, ph⟩ <;> rw [ph] <;> rfl, ?_⟩
  apply List.all_eq_true.mpr
  rintro ⟨id,t⟩ mem
  have hit : u.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have src {id t} (was : k.task? id = some t) :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp old.facts.tasks).2 (id,t)
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
  rw [f.tasks] at hit
  split at hit
  · subst id; cases hit
    have prior := src f.row
    simp only [Bool.and_eq_true] at prior ⊢
    refine ⟨⟨⟨⟨⟨⟨prior.1.1.1.1.1.1, f.group ▸ f.live _ prior.1.1.1.1.1.2⟩, ?_⟩, ?_⟩, registered⟩, notify⟩, ?_⟩
    · simp only [resources, Bool.or_true]
    · simp only [notExec, Bool.true_or]
    · rcases plain with ph | ⟨_, ph⟩ <;> rw [ph]
  · have prior := src hit
    have ne := old.facts.noExec_of_empty old.empty hit
    simp only [Bool.and_eq_true] at prior ⊢
    refine ⟨⟨⟨⟨⟨⟨prior.1.1.1.1.1.1, f.live _ prior.1.1.1.1.1.2⟩, ?_⟩, by simp [ne]⟩,
      prior.1.1.2⟩, prior.1.2⟩, ?_⟩
    · exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp prior.1.1.1.1.2).imp (fun h => h) (other id t (by assumption) hit))
    · simpa only [show u.taskWaitValid = k.taskWaitValid from funext (blockedWait_congr f.files)] using prior.2

/-- Changing the selected child's resource IDs and returning it to user mode
is compatible with every other task's wait and with the leader/parent checks. -/
theorem Tables.facts {k u tid a b child} (f : Tables k u tid a b) (old : HandlerState child k)
    (off : tid ≠ pid1) (plain : b.phase = .user ∨ ∃ e, b.phase = .syscall e)
    (registered : b.rseq.all RseqRegistration.valid = true) (notify : (!b.rseqNotify || b.rseq.isSome) = true)
    (resources : (u.spaces.contains b.space && u.fileTables.contains b.fileTable && u.fsContexts.contains b.fsContext) = true)
    (other : ∀ key (t : Task), tid ≠ key → k.task? key = some t →
      (k.spaces.contains t.space && k.fileTables.contains t.fileTable && k.fsContexts.contains t.fsContext) = true →
      (u.spaces.contains t.space && u.fileTables.contains t.fileTable && u.fsContexts.contains t.fsContext) = true) :
    Facts u child := by
  have tasks (key : Tid) : (u.task? key).map (·.process) = (k.task? key).map (·.process) := by
    rw [f.tasks]
    split
    · subst key; simp only [f.row, Option.map_some, f.group]
    · rfl
  have back {key t} (hit : u.task? key = some t) : ∃ prev, k.task? key = some prev ∧ t.process = prev.process := by
    rw [f.tasks] at hit
    split at hit
    · subst key; cases hit; exact ⟨a, f.row, f.group⟩
    · exact ⟨t, hit, rfl⟩
  have quiet := f.notification.trans old.facts.noNotification
  refine ⟨old.facts.domain.of_domains ?_ ?_, tasks_valid f old plain registered notify resources other,
    processesValid_refine old.facts.groups quiet tasks f.reaper f.identities f.counter
      (fun pid p hit => by obtain ⟨prev,was,rel⟩ := f.groups pid p hit; exact ⟨prev,was,rel.toProcRefines⟩),
    ?_, ?_, ?_, quiet, ?_, ?_⟩
  · intro key mem
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_,was,_⟩ := back hit
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)
  · intro key mem
    obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_,was,_⟩ := f.groups key p hit
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)
  · intro call; exact (off (Option.some.inj (f.selected.symm.trans call.selected))).elim
  · intro q p hit diff
    obtain ⟨prev,was,rel⟩ := f.groups q p hit
    exact rel.parentThread.trans (old.facts.parents q prev was diff)
  · intro id t hit
    obtain ⟨prev,was,grp⟩ := back hit
    exact grp.trans (old.facts.leaders id prev was)
  · exact old.facts.initParent.of_records fun p hit => by
      obtain ⟨prev,was,rel⟩ := f.groups _ p hit
      exact ⟨prev,was,rel.parentThread⟩
  · intro id t e w hit ph
    rw [f.tasks] at hit
    split at hit
    · cases hit; rcases plain with p | ⟨_,p⟩ <;> rw [p] at ph <;> cases ph
    · exact old.facts.waits _ _ _ _ hit ph

end ProvableZdr.Gate.Proof.Procs.ExecCall
