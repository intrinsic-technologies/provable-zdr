import ProvableZdr.Gate.Proof.Machine.ProcessGroups

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Publishing the last thread removes its task row and records the wait status
and saved leader in its group. -/
structure Publication (k u : KernelData) (tid : Tid) : Prop where
  idle : u.current = none
  task : ∀ key, u.task? key = if tid = key then none else k.task? key
  other : ∀ pid, tid.toProcessId ≠ pid → u.process? pid = k.process? pid
  group : ∃ before after, k.process? tid.toProcessId = some before ∧
    u.process? tid.toProcessId = some after ∧ after.pidIdentity = before.pidIdentity ∧
    after.parentThread = before.parentThread ∧ after.exitStatus.isSome ∧ after.exitedLeader.isSome
  execs : u.pendingExecs = k.pendingExecs
  rest : restView u = restView k

namespace Publication
variable {k u : KernelData} {tid : Tid}

private theorem surviving (pub : Publication k u tid) {key t} (found : u.task? key = some t) :
    tid ≠ key ∧ k.task? key = some t := by
  rw [pub.task] at found
  split at found
  · contradiction
  · exact ⟨by assumption, found⟩

/-- Every surviving task belongs to a group other than the published zombie. -/
theorem tasksValid {child} (pub : Publication k u tid) (facts : Facts k child)
    (empty : k.pendingExecs.isEmpty = true) : u.tasksValid = true := by
  have noExec : u.pendingExecs.toList = [] := List.isEmpty_iff.mp (by
    rw [Std.TreeMap.isEmpty_toList, pub.execs, empty])
  have valid := facts.tasks
  unfold KernelData.tasksValid at valid ⊢
  simp only [KernelData.currentTask?, pub.idle, noExec, Option.all_none, Option.bind_none,
    Bool.true_and, List.all_nil]
  apply List.all_eq_true.mpr
  rintro ⟨key, t⟩ mem
  obtain ⟨off, was⟩ := pub.surviving (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (key,t)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
  have different : tid.toProcessId ≠ t.process := fun eq =>
    off (congrArg ProcessId.leaderTid (eq.trans (facts.leaders key t was)))
  have eq := pub.rest
  simp only [restView, Prod.mk.injEq] at eq
  have wait := funext (blockedWait_congr eq.2.2.2.2.1)
  dsimp only at row ⊢
  rw [pub.other _ different, eq.1, eq.2.1, eq.2.2.1, pub.execs, wait]
  exact row

local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) :=
  ⟨fun {a b} eq => by
    cases a with | mk av =>
      cases b with | mk bv =>
        simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
        exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩

private theorem identities (pub : Publication k u tid) (pid : ProcessId) :
    (u.process? pid).map (·.pidIdentity) = (k.process? pid).map (·.pidIdentity) := by
  by_cases same : tid.toProcessId = pid
  · subst pid
    obtain ⟨before, after, was, now, identity, _⟩ := pub.group
    simp [was, now, identity]
  · rw [pub.other _ same]

/-- The zombie has a saved leader and a published wait status. The init group keeps
its live leader and remains the child's parent. -/
theorem groupsValid {child} (pub : Publication k u tid) (facts : Facts k child)
    (init : Pid1ProcessFacts k) (childId : tid ≠ pid1) : u.processesValid = true := by
  obtain ⟨before, after, was, now, _, parent, status, saved⟩ := pub.group
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => childId (congrArg ProcessId.leaderTid eq)
  have domain := domain_of_child_group facts childId was
  obtain ⟨t, source, group, _, _⟩ := init.task
  have live : u.task? pid1 = some t := by rw [pub.task, ite_eq_right childId, source]
  have parentAt := facts.parents _ _ was other
  have eq := pub.rest
  simp only [restView, Prod.mk.injEq] at eq
  have reaper : u.namespaceReaper = pid1 := eq.2.2.2.2.2.2.1.trans init.reaper
  have valid := facts.groups
  unfold KernelData.processesValid at valid ⊢
  simp only [Bool.and_eq_true] at valid ⊢
  refine ⟨⟨⟨(pidIds_congr pub.identities eq.2.2.2.2.2.2.2.1) ▸ valid.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · rw [reaper, live, pub.other _ other]
    cases k.process? .namespaceInit <;> simp [group]
  · rw [eq.2.2.2.2.2.2.2.2, facts.noNotification]; rfl
  · apply List.all_eq_true.mpr
    rintro ⟨pid, p⟩ member
    have found : u.process? pid = some p := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have row (q : ProcessId) (proc : Process) (hit : k.process? q = some proc) :=
      List.all_eq_true.mp valid.2 (q, proc) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit)
    dsimp only
    by_cases zombie : tid.toProcessId = pid
    · subst pid
      cases Option.some.inj (now.symm.trans found)
      have prior := row _ _ was
      simp only [Bool.and_eq_true] at prior ⊢
      refine ⟨⟨⟨prior.1.1.1, ?_⟩, ?_⟩, ?_⟩
      · rw [pub.task, ite_eq_left (show tid = tid.toProcessId.leaderTid from rfl)]
        exact saved
      · simp [status]
      · simp [parent, parentAt, live, group, Ne.symm other]
    · have atSource := (pub.other _ zombie).symm.trans found
      rcases domain.group pid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atSource))
        with rfl | tracked
      · have prior := row _ _ atSource
        simp only [Bool.and_eq_true] at prior ⊢
        refine ⟨⟨⟨prior.1.1.1, ?_⟩, ?_⟩, ?_⟩
        · exact (show u.task? pid1 = k.task? pid1 from live.trans source.symm) ▸ prior.1.1.2
        · apply Bool.or_eq_true_iff.mpr
          exact .inr (List.any_eq_true.mpr ⟨(pid1,t),
            Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr live, beq_iff_eq.mpr group⟩)
        · rw [facts.initParent _ atSource]; rfl
      · exact (zombie (Option.some.inj tracked).symm).elim

theorem facts {child} (pub : Publication k u tid) (old : Facts k child)
    (init : Pid1ProcessFacts k) (off : tid ≠ pid1) (empty : k.pendingExecs.isEmpty = true) :
    Facts u child := by
  have records {q p} (found : u.process? q = some p) :
      ∃ before, k.process? q = some before ∧ p.parentThread = before.parentThread := by
    by_cases same : tid.toProcessId = q
    · subst q
      obtain ⟨before, after, was, now, _, parent, _⟩ := pub.group
      cases Option.some.inj (now.symm.trans found)
      exact ⟨before, was, parent⟩
    · exact ⟨p, (pub.other _ same).symm.trans found, rfl⟩
  have eq := pub.rest
  simp only [restView, Prod.mk.injEq] at eq
  refine ⟨old.domain.of_domains ?_ ?_, pub.tasksValid old empty, pub.groupsValid old init off,
    ?_, ?_, ?_, eq.2.2.2.2.2.2.2.2.trans old.noNotification,
    old.initParent.of_records (fun p found => records found), ?_⟩
  · intro key member
    obtain ⟨t, row⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp member)
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some (pub.surviving row).2)
  · intro q member
    obtain ⟨p, row⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp member)
    obtain ⟨_, before, _⟩ := records row
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some before)
  · intro call
    have selected := call.selected
    rw [pub.idle] at selected
    contradiction
  · intro q p found different
    obtain ⟨before, was, parent⟩ := records found
    exact parent.trans (old.parents q before was different)
  · exact fun key t found => old.leaders key t (pub.surviving found).2
  · exact fun key t e w found => old.waits key t e w (pub.surviving found).2

end Publication
end ProvableZdr.Gate.Proof.Procs
