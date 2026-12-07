import ProvableZdr.Gate.Proof.Machine.Fields.MasksExitState

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk

private theorem cleanup {ctx last : Context} {v work clear tid task} (prior : ExitState ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v,last)) :
    ExitState last.kernel := by
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, copied, raw⟩ := run_bind_ok raw
    have frame := Procs.MemoryFrame.scalar (n := 4) copied
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact (prior.memory frame).exiting tid _
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact prior.exiting tid _
    · obtain ⟨_, mid, cleanup, raw⟩ := run_bind_ok raw
      have frame := Procs.MemoryFrame.exitCleanup prior.2 cleanup
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact (prior.memory frame).exiting tid _

private theorem release {ctx last : Context} {v work clear tid task} (h : ExitState ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v,last)) :
    ExitState last.kernel := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok pair =>
    obtain ⟨next, more⟩ := pair
    rw [released] at raw
    cases raw
    obtain ⟨tasks,groups⟩ := releaseDeparted (k := VM.finishExitStage k tid work .notify) sockets
      (LinuxUser.KernelData.releaseDepartedE_of_ok released)
    exact (h.exiting tid {work with stage := .notify}).tables tasks groups

private theorem notify {ctx last : Context} {out work clear tid task} (h : ExitState ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (child : tid ≠ pid1) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out,last)) :
    ExitState last.kernel := by
  unfold Exit.advance at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  rw [stage] at ran
  dsimp only at ran
  have retired := h.retired tid task.process
  have childless : (VM.retireExitTask ctx.kernel tid task.process).childrenOf tid = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨pid, g⟩ member
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    have hit : (VM.retireExitTask ctx.kernel tid task.process).process? pid = some g :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    obtain ⟨g0, was, same⟩ := (Departs.retired ctx.kernel tid task.process child).2 pid g hit
    have outside := parents pid g0 was
    rw [← same] at outside
    simp [outside]
  obtain ⟨kernel, c3, reparented, rest⟩ := run_bind_ok ran
  have plain := reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx group
    childless
  obtain ⟨eq3, eq4⟩ : kernel = VM.retireExitTask ctx.kernel tid task.process ∧ c3 = ctx := by
    have both := reparented.symm.trans plain
    injection both with both
    injection both with first second
    exact ⟨first, second⟩
  rw [eq3, eq4] at rest
  clear eq3 eq4 reparented plain
  split at rest
  · obtain ⟨_, c4, set, tail⟩ := run_bind_ok rest
    cases set
    cases tail
    exact retired
  · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    split at more
    · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      exact retired.finished done
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)


theorem stage_state {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool} {out : Outcome} {cur : Task}
    (h : ExitState ctx.kernel) (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (got : ctx.kernel.task? tid = some cur)
    (phase : cur.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : ExitState last.kernel := by
  cases st : work.stage with
  | cleanup => exact cleanup h current got st ran
  | release => exact release h sockets current got st ran
  | notify =>
    obtain ⟨old,was,_,_,group,_⟩ := departs.tasks tid cur got
    obtain rfl := Option.some.inj (lone.found.symm.trans was)
    exact notify h current got lone.child (group ▸ lone.group) (fun pid g row => by
      obtain ⟨g0, was0, _, parent⟩ := departs.groups _ _ row
      rw [parent]
      exact lone.parents pid g0 was0) st ran

end ProvableZdr.Gate.Proof.MaskSteps
