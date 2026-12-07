import ProvableZdr.Gate.Proof.Machine.Fields.MasksResume

namespace ProvableZdr.Gate.Proof.Frame.Publication
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- At intermediate syscall states, retain the previously published status
and keep the leader status of each process with a live task unset. -/
structure Rows (base k : KernelData) : Prop where
  retained : ∀ pid st, (k.process? pid).bind Process.exitStatus = some st →
    (base.process? pid).bind Process.exitStatus = some st
  live : ∀ tid t p, k.task? tid = some t → k.process? t.process = some p → p.leaderExitStatus = none

theorem Rows.initial {s : KernelState} (mi : MachineInv s) : Rows s.external s.external := by
  refine ⟨fun _ _ => id, ?_⟩
  intro tid t p task group
  obtain ⟨_,facts⟩ := mi.procs
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2 (tid,t)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr task)
  simp only [Bool.and_eq_true] at row
  have alive := row.1.1.1.1.1.2
  change (s.external.process? t.process).any (·.exitStatus.isNone) = true at alive
  rw [group] at alive
  exact Option.isNone_iff_eq_none.mp ((Procs.exit_isNone p).symm.trans alive)

private theorem Rows.live_of {base k u : KernelData} (prior : Rows base k)
    (tasks : ∀ id, (u.task? id).map Task.process = (k.task? id).map Task.process)
    (leaders : ∀ q p, u.process? q = some p → ∃ old, k.process? q = some old ∧
      p.leaderExitStatus = old.leaderExitStatus) :
    ∀ tid t p, u.task? tid = some t → u.process? t.process = some p → p.leaderExitStatus = none := by
  intro tid task p found group
  obtain ⟨t, present, eq⟩ := Option.map_eq_some_iff.mp
    ((tasks tid).symm.trans (congrArg (Option.map Task.process) found))
  obtain ⟨old, was, same⟩ := leaders _ _ group
  exact same.trans (prior.live tid t old present (eq.symm ▸ was))

theorem Rows.of_views {base k u : KernelData} (prior : Rows base k)
    (tasks : ∀ id, (u.task? id).map Task.process = (k.task? id).map Task.process)
    (groups : ∀ q p, u.process? q = some p → ∃ old, k.process? q = some old ∧
      old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus) : Rows base u := by
  refine ⟨?_,prior.live_of tasks (fun q p hit => by
    obtain ⟨old,was,_,eq⟩ := groups q p hit
    exact ⟨old,was,eq.symm⟩)⟩
  intro pid st published
  obtain ⟨p,found,status⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨old,was,group,leader⟩ := groups pid p found
  exact prior.retained pid st (by simpa only [was,Option.bind_some,Process.exitStatus,leader,group] using status)

theorem Rows.tables {base k u : KernelData} (prior : Rows base k)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : Rows base u := by
  apply prior.of_views (fun _ => by simp only [KernelData.task?,tasks])
  exact fun _ p hit => ⟨p,by simpa only [KernelData.process?,groups] using hit,rfl,rfl⟩

theorem Rows.setter {base k u : KernelData} (prior : Rows base k) (fr : SetterFrame k u) : Rows base u := by
  apply prior.of_views
  · intro id
    have same := congrArg (Option.map Prod.fst) (fr.tasks id)
    simpa only [Option.map_map,Function.comp_def,taskSignalView] using same
  · intro q p hit
    obtain ⟨old,was,_,group,leader⟩ := fr.retained hit
    exact ⟨old,was,group,leader⟩

theorem Rows.set {base k : KernelData} (prior : Rows base k) {tid t}
    (hit : k.task? tid = some t) (next : Task) (eq : next.process = t.process) :
    Rows base (k.setTask tid next) := by
  apply prior.of_views (u := k.setTask tid next) _ (fun _ p found => ⟨p,found,rfl,rfl⟩)
  intro id
  rw [task?_setTask]
  by_cases same : tid = id
  · subst id; simp [hit,eq]
  · simp [same]

theorem Rows.fatal {base : KernelData} {c last : Context} {caller status value}
    (prior : Rows base c.kernel) (ready : Files.DeliveryReady c.kernel) (hit : c.kernel.currentTask? = some caller)
    (ran : (Exit.fatal caller.process status).run c = .ok (value,last)) : Rows base last.kernel := by
  by_cases init : caller.process = .namespaceInit
  · unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, init, ready.root] at ran
    contradiction
  have ok : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases grp : c.kernel.process? caller.process with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨t,present,identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    obtain ⟨id,_,task⟩ := Option.bind_eq_some_iff.mp hit
    have frame := ScheduleRows.group_exit c.kernel caller.process p status (c.kernel.threadsInOrder caller.process)
    refine ⟨fun q st pub => prior.retained q st
      (staged_keeps_published _ _ _ _ grp (prior.live id caller p task grp) q st pub),?_⟩
    apply prior.live_of
    · intro q
      have eq := congrArg (Option.map Prod.fst) (frame.tasks q)
      simpa only [Option.map_map,Function.comp_def,ScheduleRows.taskRow] using eq
    · intro q g found
      have eq := startGroupExit_leader c.kernel caller.process q p status (c.kernel.threadsInOrder caller.process)
      rw [found] at eq
      obtain ⟨old, was, same⟩ := Option.map_eq_some_iff.mp eq.symm
      exact ⟨old,was,same.symm⟩

end ProvableZdr.Gate.Proof.Frame.Publication
