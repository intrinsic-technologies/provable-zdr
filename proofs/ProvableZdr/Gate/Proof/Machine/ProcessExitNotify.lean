import ProvableZdr.Gate.Proof.Machine.ProcessRetirement
import ProvableZdr.Gate.Proof.Machine.ProcessReap
import ProvableZdr.Gate.Proof.Machine.ProcessExitRelease
import ProvableZdr.Gate.Proof.MachineProcsChildExit
import ProvableZdr.Gate.Proof.MachineProcsTrap

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

namespace Retirement
variable {k retired : KernelData} {tid : Tid}

private theorem parents (r : Retirement k retired tid) (old : ChildParents k) : ChildParents retired := by
  intro q g got diff
  by_cases mine : tid.toProcessId = q
  · subst q
    obtain ⟨before, after, was, now, _, parent, _⟩ := r.group
    cases Option.some.inj (now.symm.trans got)
    exact parent.trans (old _ _ was diff)
  · exact old _ _ ((r.other _ mine).symm.trans got) diff

theorem noChildren (r : Retirement k retired tid) {child} (facts : Facts k child) (off : tid ≠ pid1) :
    retired.childrenOf tid = [] := by
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨q, g⟩ mem
  have got : retired.process? q = some g := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  by_cases init : q = .namespaceInit
  · subst q
    have lookup := r.other .namespaceInit (fun eq => off (congrArg ProcessId.leaderTid eq))
    simp [facts.initParent _ (lookup.symm.trans got)]
  · simp [(r.parents facts.parents) _ _ got init, Ne.symm off]

theorem noMembers (r : Retirement k retired tid) (leaders : TaskLeaders k) :
    retired.tasks.toList.any (fun p => p.2.process == tid.toProcessId) = false := by
  apply List.any_eq_false.mpr
  rintro ⟨key, t⟩ mem
  have got : retired.task? key = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [r.task] at got
  split at got
  · contradiction
  · rename_i off
    simp only [leaders key t got, beq_iff_eq]
    exact fun eq => off (congrArg ProcessId.leaderTid eq).symm

/-- The exact two successors of child status publication under the gate dispositions. -/
theorem finish_choices (r : Retirement k retired tid) {child} (old : Facts k child) (init : Pid1ProcessFacts k)
    (quiet : Cleanup.Pid1SignalsQuiet k) (actions : Files.defaultActions k) (off : tid ≠ pid1)
    {status reported final es}
    (ran : retired.finishProcess tid.toProcessId status reported = .ok (final, es)) :
    let marked := retired.modifyProcess tid.toProcessId fun p =>
      {p with groupExit := some status, leaderExitStatus := some reported}
    final = marked ∨ final = marked.reapProcess tid.toProcessId := by
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  have groupAt := r.other .namespaceInit other
  have initAt : retired.task? pid1 = k.task? pid1 := by rw [r.task, ite_eq_right off]
  have tables := r.rest
  simp only [restView, Prod.mk.injEq] at tables
  have init' : Pid1ProcessFacts retired := by
    refine ⟨r.root.trans init.rootNamespace, tables.2.2.2.2.2.2.1.trans init.reaper, ?_, ?_⟩
    · rw [initAt]; exact init.task
    · rw [groupAt]; exact init.group
  have quiet' : Cleanup.Pid1SignalsQuiet retired :=
    ⟨fun t hit => quiet.task t (initAt.symm.trans hit), fun p hit => quiet.group p (groupAt.symm.trans hit)⟩
  obtain ⟨before, after, was, now, _⟩ := r.group
  obtain ⟨next, finish, choice⟩ := finish_child_cases (r.parents old.parents) init' quiet'
    (fun p hit => actions .namespaceInit p (groupAt.symm.trans hit) _) other now status reported
  cases Prod.mk.inj (Except.ok.inj (ran.symm.trans finish)) |>.1
  exact choice

/-- Finishing the child group retains a valid zombie or auto-reaps it immediately. -/
theorem finish_removed (r : Retirement k retired tid) {child} (old : Facts k child) (init : Pid1ProcessFacts k)
    (quiet : Cleanup.Pid1SignalsQuiet k) (actions : Files.defaultActions k) (off : tid ≠ pid1)
    (empty : k.pendingExecs.isEmpty = true) {status reported final es}
    (ran : retired.finishProcess tid.toProcessId status reported = .ok (final, es)) : Facts final child ∧ final.task? tid = none := by
  have choice := r.finish_choices old init quiet actions off ran
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  let pub := r.publish status reported
  have kept := pub.facts old init off empty
  have absent : retired.task? tid = none := by rw [r.task, ite_eq_left rfl]
  rcases choice with rfl | rfl
  · exact ⟨kept, absent⟩
  · obtain ⟨_, zombie, _, found, _, _, dead, _⟩ := pub.group
    obtain ⟨t, was, _⟩ := init.task
    have atInit : retired.task? pid1 = some t := by rw [r.task, ite_eq_right off, was]
    refine ⟨reap_zombie kept pub.idle atInit found dead other, ?_⟩
    simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map, KernelData.modifyProcess] at absent ⊢
    rw [absent]; rfl

end Retirement

/-- The notify stage retires the sole group member and publishes its status. -/
theorem exit_notify_exact {ctx last : Context} {tid task work child clear out}
    (f : Facts ctx.kernel child) (notInit : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify)
    (raw : (Exit.advance work clear).run ctx = .ok (out, last)) :
    out = .exits ∧ ∃ status reported events, Retirement ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) tid ∧
      (VM.retireExitTask ctx.kernel tid task.process).finishProcess tid.toProcessId status reported = .ok (last.kernel, events) := by
  have leader := f.leaders tid task owner
  obtain ⟨g, group⟩ := row_process f.tasks owner
  have retired : Retirement ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) tid := by
    rw [leader] at group ⊢
    exact Retirement.retire _ _ _ _ owner group
  have other : task.process ≠ .namespaceInit := fun eq => notInit (congrArg ProcessId.leaderTid (leader.symm.trans eq))
  unfold Exit.advance at raw
  obtain ⟨caller, c1, getId, raw⟩ := run_bind_ok raw
  obtain ⟨one, idEq⟩ := run_getCurrent getId
  rw [one] at raw
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, c2, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨two, row⟩ := run_getCurrentTask getTask
  rw [two] at raw
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some,
    owner, Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  obtain ⟨adopted, c3, reparented, tail⟩ := run_bind_ok raw
  have plain := reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx other
    (retired.noChildren f notInit)
  obtain ⟨same, stayed⟩ : adopted = VM.retireExitTask ctx.kernel tid task.process ∧ c3 = ctx :=
    Prod.mk.inj (Except.ok.inj (reparented.symm.trans plain))
  rw [same, stayed] at tail
  have noMembers := retired.noMembers f.leaders
  rw [← leader] at noMembers
  simp only [noMembers, Bool.false_eq_true, ite_false] at tail
  obtain ⟨_, c4, checked, more⟩ := run_bind_ok tail
  split at more
  · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
    obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
    cases set
    cases tail
    obtain ⟨final, events⟩ := pair
    have result := run_liftM_gap finished
    exact ⟨rfl, _, _, _, retired, by simpa only [← leader] using result⟩
  · first | cases more | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

theorem exit_notify_finish {ctx last : Context} {tid task work child clear out}
    (f : Facts ctx.kernel child) (notInit : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify)
    (raw : (Exit.advance work clear).run ctx = .ok (out, last)) :
    out = .exits ∧ ∃ retired status reported events, Retirement ctx.kernel retired tid ∧
      retired.finishProcess tid.toProcessId status reported = .ok (last.kernel, events) := by
  obtain ⟨out, status, reported, events, retired, finished⟩ := exit_notify_exact f notInit selected owner stage raw
  exact ⟨out, _, status, reported, events, retired, finished⟩

/-- A notification in the middle of exit_group removes the released leader, including
when the parent automatically reaps the zombie. -/
theorem exit_notify_body {ctx last : Context} {tid task work child clear out}
    (f : Facts ctx.kernel child) (init : Pid1ProcessFacts ctx.kernel)
    (quiet : Cleanup.Pid1SignalsQuiet ctx.kernel) (actions : Files.defaultActions ctx.kernel)
    (empty : ctx.kernel.pendingExecs.isEmpty = true) (notInit : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify)
    (raw : (Exit.advance work clear).run ctx = .ok (out, last)) :
    out = .exits ∧ Facts last.kernel child ∧ last.kernel.task? tid = none := by
  obtain ⟨exits, _, _, _, _, retired, finished⟩ :=
    exit_notify_finish f notInit selected owner stage raw
  exact ⟨exits, retired.finish_removed f init quiet actions notInit empty finished⟩

/-- A reached notification retires the one child leader and publishes its exit.
PID 1 keeps its process, resource tables and valid saved wait in both outcomes. -/
theorem exit_notify_completed {s u : KernelState} {tid task work child answers r es}
    (mi : MachineInv s) (old : Facts s.external child) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .notify)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have notInit : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨t, init, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (init.symm.trans found)
    simp [Task.exitWork, phase] at alive
  let A (k : KernelData) := Facts k child ∧ Pid1ProcessFacts k ∧ Cleanup.Pid1SignalsQuiet k ∧
    Files.defaultActions k ∧ k.pendingExecs.isEmpty = true
  apply exit_stage_of (A := A)
    ⟨old, mi.pid1.pid1Process, mi.pid1.pid1Quiet, mi.defaultActions, mi.childCalls.gate.noExec⟩
    _ current found _ ran done_
  · rintro k id start count perm kind ⟨f, init, quiet, actions, empty⟩
    refine ⟨f.grow id start count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨init.rootNamespace, init.reaper, init.task, init.group⟩,
      ⟨quiet.task, quiet.group⟩, actions, empty⟩
  · rintro ctx last out ⟨f, init, quiet, actions, empty⟩ selected owner raw
    obtain ⟨exits, kept, _⟩ := exit_notify_body f init quiet actions empty notInit selected owner stage raw
    exact ⟨exits, kept⟩

end ProvableZdr.Gate.Proof.Procs
