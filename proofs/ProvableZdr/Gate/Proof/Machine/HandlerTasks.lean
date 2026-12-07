import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Ordinary handlers preserve the filter chain and the saved fault record of each surviving
task. A task in user mode after an ordinary handler was already in user mode before it.

The combinators below take the two kept fields as one pair equation
`(new.seccompFilters, new.signalFault) = (old.seccompFilters, old.signalFault)`, which `rfl`
closes for a record update that touches neither. -/
def HandlerTasks (k u : KernelData) : Prop :=
  ∀ tid new, u.task? tid = some new → ∃ old, k.task? tid = some old ∧
    new.seccompFilters = old.seccompFilters ∧
    (new.phase = .user → old.phase = .user) ∧
    new.signalFault = old.signalFault

namespace HandlerTasks

theorem same {k u : KernelData} (tasks : u.tasks = k.tasks) : HandlerTasks k u :=
  fun _ new hit => ⟨new, by simpa only [KernelData.task?, tasks] using hit, rfl, id, rfl⟩

theorem trans {k g u : KernelData}
    (first : HandlerTasks k g) (last : HandlerTasks g u) : HandlerTasks k u := by
  intro tid new hit
  obtain ⟨mid, was, late, user, lateFault⟩ := last tid new hit
  obtain ⟨old, found, early, before, earlyFault⟩ := first tid mid was
  exact ⟨old, found, late.trans early, fun phase => before (user phase), lateFault.trans earlyFault⟩

theorem setTask {k : KernelData} {tid : Tid} {old new : Task}
    (found : k.task? tid = some old)
    (filters : (new.seccompFilters, new.signalFault) = (old.seccompFilters, old.signalFault))
    (user : new.phase = .user → old.phase = .user) :
    HandlerTasks k (k.setTask tid new) := by
  intro q after hit
  rw [task?_setTask] at hit
  split at hit
  · subst q
    cases hit
    exact ⟨old, found, (Prod.mk.inj filters).1, user, (Prod.mk.inj filters).2⟩
  · exact ⟨after, hit, rfl, id, rfl⟩

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (filters : ∀ t, ((f t).seccompFilters, (f t).signalFault) = (t.seccompFilters, t.signalFault) := by
      exact fun _ => rfl)
    (user : ∀ t, (f t).phase = .user → t.phase = .user := by
      first | exact fun _ h => h | exact fun _ h => by cases h) :
    HandlerTasks k (k.modifyTask tid f) := by
  intro q new hit
  rw [task?_modifyTask] at hit
  split at hit
  · subst q
    obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨old, found, (Prod.mk.inj (filters old)).1, user old, (Prod.mk.inj (filters old)).2⟩
  · exact ⟨new, hit, rfl, id, rfl⟩

theorem mapTasks (k : KernelData) (f : Tid → Task → Task)
    (filters : ∀ tid t,
      ((f tid t).seccompFilters, (f tid t).signalFault) = (t.seccompFilters, t.signalFault))
    (user : ∀ tid t, (f tid t).phase = .user → t.phase = .user) :
    HandlerTasks k {k with tasks := k.tasks.map f} := by
  intro q new hit
  simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hit
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was,
    (Prod.mk.inj (filters q old)).1, user q old, (Prod.mk.inj (filters q old)).2⟩

theorem reap (k : KernelData) (pid : ProcessId) : HandlerTasks k (k.reapProcess pid) := by
  apply mapTasks
  · intro tid task
    repeat' first | rfl | split
  · intro tid task
    repeat' first | exact id | exact fun h => by cases h | split

private theorem modifyProcess (k : KernelData) (pid f) : HandlerTasks k (k.modifyProcess pid f) := same rfl

set_option maxHeartbeats 1800000 in
private theorem groupExit (k : KernelData) (pid proc status members) :
    HandlerTasks k (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  apply HandlerTasks.trans _ (same rfl)
  apply List.foldlRecOn (motive := fun v => HandlerTasks k v)
  · exact same rfl
  · rintro v prior ⟨tid, task⟩ _
    have retarget := Procs.retarget_invariant (fun g => HandlerTasks k g)
      (fun v id h => h.trans (modifyTask v id _)) v tid task (~~~task.blockedSignals) prior
    have dying (work : Task.ExitWork) := retarget.trans
      (modifyTask _ tid (fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []})
        (fun _ => rfl) (fun _ bad => by cases bad))
    unfold Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' first
        | exact dying _
        | exact (dying _).trans (modifyProcess _ _ _)
        | split

theorem fatal {ctx last : Context} {pid status value} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) : HandlerTasks ctx.kernel last.kernel := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have permitted : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases group : ctx.kernel.process? pid with
  | some g =>
    obtain ⟨t, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads found (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) permitted] at ran
    cases ran
    apply groupExit
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, permitted,
      liftRequire, StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction

end HandlerTasks
end ProvableZdr.Gate.Proof
