import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentAssembly

/-! # The child's kill fields through its own exit stages

The caller of an exit stage is the child (PID 1 is settled, and the process domain has one child).
The child is not alive there (it has exit work), so only `ResumeKillStep` is needed (`ExitKill`). One
stage of `Exit.advance`, as in `SigExit.lean`:

* cleanup: stores and futex wakes keep every exit field; the move to the next work keeps the
  status, or takes the group's committed status (`thenExit`);
* release: the move to notify, then `releaseDeparted` keeps the tables;
* notify: the child's row leaves; the last task publishes `groupExit.getD status` (`finish_kill`),
  then the group stays, is erased or is reaped. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk

private theorem memory_tables {k u : KernelData} (frame : Procs.MemoryFrame k u) :
    u.tasks = k.tasks ∧ u.processes = k.processes := by
  cases frame
  exact ⟨rfl, rfl⟩

/-! ## Kill steps for single updates -/

/-- A step that keeps or removes the child's task and group rows. -/
theorem ResumeKillStep.of_sub {tid : Tid} {k u : KernelData}
    (tasks : ∀ t, u.task? tid = some t → k.task? tid = some t)
    (procs : ∀ p, u.process? tid.toProcessId = some p → k.process? tid.toProcessId = some p) :
    ResumeKillStep tid k u := by
  refine ⟨?_, fun t hit => ⟨t, tasks t hit, rfl⟩, ?_, ?_, ?_⟩
  · intro present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    rw [procs p hp]; rfl
  · intro alive
    unfold aliveK at alive ⊢
    cases ht : u.task? tid with
    | none => simp [ht] at alive
    | some t =>
      cases hp : u.process? tid.toProcessId with
      | none => simp [hp] at alive
      | some p => rw [ht, hp] at alive; rw [tasks t ht, procs p hp]; exact alive
  · intro dying
    unfold dyingK at dying ⊢
    cases ht : u.task? tid with
    | none =>
      cases hp : u.process? tid.toProcessId with
      | none => simp [ht, hp] at dying
      | some p =>
        rw [ht, hp] at dying
        rw [procs p hp]
        simp only [Option.any_none, Bool.or_false] at dying
        simp [dying]
    | some t =>
      cases hp : u.process? tid.toProcessId with
      | none =>
        rw [ht, hp] at dying
        rw [tasks t ht]
        simp only [Option.any_none, Bool.false_or] at dying
        simp [dying]
      | some p => rw [ht, hp] at dying; rw [tasks t ht, procs p hp]; exact dying
  · intro core group present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    rw [procs p hp] at group
    rw [hp]; exact group

/-- A group update that keeps its committed exit and leader status. -/
theorem ResumeKillStep.modifyProcess {tid : Tid} (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (group : ∀ p, (f p).groupExit = p.groupExit) (leader : ∀ p, (f p).leaderExitStatus = p.leaderExitStatus) :
    ResumeKillStep tid k (k.modifyProcess pid f) := by
  refine ResumeKillStep.of_views (fun p hit => ?_) rfl
  rcases process?_modifyProcess k pid _ f hit with same | ⟨g0, was, rfl⟩
  · exact ⟨p, same, rfl, rfl⟩
  · exact ⟨g0, was, (group g0).symm, (leader g0).symm⟩

/-- The exiting child moves to other exit work, unselected. The new status is a SIGKILL death only
when the child was already dying at `base`. -/
theorem ResumeKillStep.thenExit {tid : Tid} {base mid : KernelData} (prior : ResumeKillStep tid base mid)
    (w : Task.ExitWork) (origin : killedSig w.status = true → dyingK tid base = true) :
    ResumeKillStep tid base {mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} := by
  have taskAt : ∀ t, ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
      KernelData).task? tid = some t → ∃ x, mid.task? tid = some x ∧ t = {x with phase := .exiting w} := by
    intro t hit
    change (mid.modifyTask tid _).task? tid = some t at hit
    rw [task?_modifyTask] at hit
    simp only [ite_true] at hit
    obtain ⟨x, was, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨x, was, rfl⟩
  have procs : ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
      KernelData).process? tid.toProcessId = mid.process? tid.toProcessId := rfl
  refine ⟨fun h => prior.present (procs ▸ h), fun t hit => ?_, fun alive => ?_, fun dying => ?_,
    fun core g present => ?_⟩
  · obtain ⟨x, was, rfl⟩ := taskAt t hit
    obtain ⟨old, first, same⟩ := prior.task x was
    exact ⟨old, first, same⟩
  · exfalso
    unfold aliveK at alive
    cases ht : ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
        KernelData).task? tid with
    | none => rw [ht] at alive; simp at alive
    | some t =>
      obtain ⟨x, _, rfl⟩ := taskAt _ ht
      rw [ht] at alive
      simp [Task.exitWork] at alive
  · unfold dyingK at dying
    rw [procs] at dying
    rcases Bool.or_eq_true_iff.mp dying with procPart | taskPart
    · apply prior.dying
      unfold dyingK
      rw [procPart]; rfl
    · cases ht : ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
          KernelData).task? tid with
      | none => rw [ht] at taskPart; simp at taskPart
      | some t =>
        obtain ⟨x, _, rfl⟩ := taskAt _ ht
        rw [ht] at taskPart
        simp only [Option.any_some, Task.exitWork] at taskPart
        exact origin taskPart
  · rw [procs] at present ⊢
    exact prior.persists core g present

/-! ## Cleanup -/

theorem wakeWaiter_kill {tid : Tid} (k : KernelData) (q : Tid) :
    ResumeKillStep tid k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k q) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine ResumeKillStep.modify k _ (fun t => ?_) (fun t => ?_)
  · split <;> rfl
  · split
    · rename_i ph
      simp [Task.exitWork, ph]
    · rfl

instance (tid : Tid) (base : KernelData) : Quiet.ExitCleanup.Operations (ResumeKillStep tid base) where
  stores old edits := by
    obtain ⟨tasks, procs⟩ := memory_tables (Procs.MemoryFrame.of_stores edits)
    exact old.trans (ResumeKillStep.tables tasks procs)
  wake q old := old.trans (wakeWaiter_kill _ q)

/-- The exiting child's own status at `base` is a SIGKILL death only when it is dying. -/
theorem own_origin {tid : Tid} {k : KernelData} {task : Task} {work : Task.ExitWork}
    (found : k.task? tid = some task) (phase : task.phase = .exiting work) :
    killedSig work.status = true → dyingK tid k = true := by
  intro killed
  unfold dyingK
  simp [found, phase, Task.exitWork, killed]

/-- The group's committed status, or the child's own: a SIGKILL death only when it is dying. -/
theorem group_origin {tid : Tid} {k : KernelData} {task : Task} {work : Task.ExitWork}
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (lead : task.process = tid.toProcessId) :
    killedSig (((k.process? task.process).bind fun x => x.groupExit).getD work.status) = true →
      dyingK tid k = true := by
  intro killed
  cases hp : k.process? task.process with
  | none => rw [hp] at killed; exact own_origin found phase killed
  | some p =>
    cases g : p.groupExit with
    | none => rw [hp] at killed; simp only [Option.bind_some, g, Option.getD_none] at killed
              exact own_origin found phase killed
    | some st =>
      rw [hp] at killed
      simp only [Option.bind_some, g, Option.getD_some] at killed
      rw [lead] at hp
      unfold dyingK
      simp [hp, g, killed]

private theorem cleanup_kill {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (lead : task.process = tid.toProcessId)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ResumeKillStep tid ctx.kernel last.kernel := by
  have own := own_origin owner phase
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
    obtain ⟨tasks, procs⟩ := memory_tables (Procs.MemoryFrame.scalar (n := 4) copied)
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact (ResumeKillStep.tables (tid := tid) tasks procs).thenExit _ own
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact (ResumeKillStep.refl tid _).thenExit _ (group_origin owner phase lead)
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      have first := Quiet.ExitCleanup.cleanup (I := ResumeKillStep tid _) _ _ _ (ResumeKillStep.refl tid _) cleaned
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact first.thenExit _ own

/-! ## Release -/

private theorem release_kill {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ResumeKillStep tid ctx.kernel last.kernel := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  have own := own_origin (k := k) owner phase
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok pair =>
    obtain ⟨next, more⟩ := pair
    rw [released] at raw
    cases raw
    obtain ⟨tasks, groups⟩ := MaskSteps.releaseDeparted (k := VM.finishExitStage k tid work .notify)
      sockets (LinuxUser.KernelData.releaseDepartedE_of_ok released)
    exact ((ResumeKillStep.refl tid k).thenExit {work with stage := .notify} own).trans
      (ResumeKillStep.tables tasks groups)

/-! ## Notify -/

/-- Retiring the exiting task: its group's signal target and remembered leader, then its row. -/
theorem retire_kill {tid : Tid} (k : KernelData) (pid : ProcessId) :
    ResumeKillStep tid k (VM.retireExitTask k tid pid) := by
  have signal : ResumeKillStep tid k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split
    · exact .refl _ _
    · exact ResumeKillStep.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl)
  have leader (v : KernelData) : ResumeKillStep tid v (v.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · exact ResumeKillStep.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl)
    · exact .refl _ _
  have erase (v : KernelData) : ResumeKillStep tid v { v with
      current := none, tasks := v.tasks.erase tid
      time := { v.time with observations := v.time.observations.erase (.threadCpu tid) } } := by
    refine ResumeKillStep.of_sub (fun t found => ?_) (fun _ found => found)
    have lookup : (v.tasks.erase tid)[tid]? = if compare tid tid = .eq then none else v.tasks[tid]? :=
      Std.TreeMap.getElem?_erase
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup] at found
    split at found
    · cases found
    · simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found
  dsimp only [VM.retireExitTask]
  split
  · exact (signal.trans (leader _)).trans (erase _)
  · exact signal.trans (erase _)

theorem eraseProcess_kill {tid : Tid} (k : KernelData) (pid : ProcessId) :
    ResumeKillStep tid k {k with processes := k.processes.erase pid} := by
  refine ResumeKillStep.of_sub (fun t found => found) (fun p found => ?_)
  have look : ({k with processes := k.processes.erase pid} : KernelData).process? tid.toProcessId =
      if compare pid tid.toProcessId = .eq then none else k.process? tid.toProcessId := by
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  rw [look] at found
  split at found
  · cases found
  · exact found

theorem reap_kill {tid : Tid} (k : KernelData) (pid : ProcessId) :
    ResumeKillStep tid k (k.reapProcess pid) := by
  refine ResumeKillStep.of_views (fun p hit => ⟨p, ?_, rfl, rfl⟩) ?_
  · have look : (k.reapProcess pid).process? tid.toProcessId =
        if compare pid tid.toProcessId = .eq then none else k.process? tid.toProcessId := by
      simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_erase]
    rw [look] at hit
    split at hit
    · cases hit
    · exact hit
  · have same := congrArg (Option.map (fun row => (row.1, row.2.1))) (reap_task_signalView k pid tid)
    simpa only [Option.map_map, Function.comp_def, taskSignalView] using same

/-- `do_notify_parent`: unchanged, erased or reaped. -/
theorem prepare_kill {tid : Tid} {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : ResumeKillStep tid k u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .refl _ _
        | exact eraseProcess_kill _ _
        | (split <;> first | exact .refl _ _ | exact reap_kill _ _))
    | split at ran

private theorem procLook (k : KernelData) (pid q : ProcessId) (f : Process → Process) :
    (k.modifyProcess pid f).process? q = if compare pid q = .eq then (k.process? pid).map f
      else k.process? q := by
  simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]

/-- Marking a group's exit: the committed status is kept, and a new SIGKILL status of the child's
group comes from a death that was dying at `base`. -/
theorem mark_kill {tid : Tid} {base k : KernelData} {pid : ProcessId} {st nt : ExitStatus}
    (prior : ResumeKillStep tid base k)
    (keep : ∀ p, k.process? pid = some p → ∀ s, p.groupExit = some s → s = st)
    (origin : pid = tid.toProcessId → killedSig st = true → dyingK tid base = true) :
    ResumeKillStep tid base
      (k.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nt}) := by
  have look := procLook k pid tid.toProcessId
    (fun p => {p with groupExit := some st, leaderExitStatus := some nt})
  have taskSame : (k.modifyProcess pid (fun p => {p with groupExit := some st, leaderExitStatus := some nt})).task? tid =
      k.task? tid := rfl
  by_cases eq : compare pid tid.toProcessId = .eq
  · obtain rfl : pid = tid.toProcessId := pid_of_compare eq
    simp only [eq, ↓reduceIte] at look
    refine ⟨fun h => prior.present ?_, fun t hit => prior.task t (taskSame ▸ hit), fun alive => ?_,
      fun dying => ?_, fun core g present => ?_⟩
    · rw [look] at h; simpa using h
    · exfalso
      revert alive
      unfold aliveK
      rw [look]
      cases hp : k.process? tid.toProcessId <;> simp
    · cases hp : k.process? tid.toProcessId with
      | none =>
        apply prior.dying
        revert dying
        unfold dyingK
        rw [look, taskSame, hp]
        simp
      | some q =>
        by_cases ks : killedSig st = true
        · exact origin rfl ks
        · have ks' : killedSig st = false := by simpa using ks
          apply prior.dying
          revert dying
          unfold dyingK
          rw [look, taskSame, hp]
          simp only [Process.exitStatus, ks', Option.map_some, Option.any_some, Option.getD_some,
            Bool.false_or, Bool.or_false]
          intro h
          simp [h]
    · have kpres : (k.process? tid.toProcessId).isSome := by rw [look] at present; simpa using present
      have kg := prior.persists core g kpres
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp kpres
      rw [hq] at kg
      simp only [Option.bind_some] at kg
      have same := keep q hq _ kg
      subst same
      rw [look, hq]
      simp
  · simp only [eq, ↓reduceIte] at look
    exact prior.trans (ResumeKillStep.of_views (fun p hit => ⟨p, by rw [look] at hit; exact hit, rfl, rfl⟩) rfl)

/-- Publishing a group's exit: `mark_kill`, then `do_notify_parent`. -/
theorem finish_kill {tid : Tid} {base k u : KernelData} {pid : ProcessId} {st nt : ExitStatus}
    {es : List Event} (prior : ResumeKillStep tid base k)
    (keep : ∀ p, k.process? pid = some p → ∀ s, p.groupExit = some s → s = st)
    (origin : pid = tid.toProcessId → killedSig st = true → dyingK tid base = true)
    (ran : k.finishProcess pid st nt = .ok (u, es)) : ResumeKillStep tid base u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  let marked := k.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nt}
  have mark : ResumeKillStep tid base marked := mark_kill prior keep origin
  cases prepared : marked.prepareParentNotification pid with
  | error e => rw [prepared] at ran; cases ran
  | ok pair =>
    rw [prepared] at ran
    obtain ⟨s', queue⟩ := pair
    have prep : ResumeKillStep tid marked s' := prepare_kill prepared
    rw [show ∀ (x : KernelData × Bool) (g : KernelData × Bool → Except String (KernelData × List Event)),
      (Except.ok x >>= g) = g x from fun _ _ => rfl] at ran
    dsimp only at ran
    split at ran
    · cases ran
      exact (mark.trans prep).trans (ResumeKillStep.tables rfl rfl)
    · cases ran
      exact mark.trans prep

private theorem notify_kill {ctx last : Context} {out : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (lead : task.process = tid.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    ResumeKillStep tid ctx.kernel last.kernel := by
  have own := own_origin found phase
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
  have retire : ResumeKillStep tid ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) :=
    retire_kill ctx.kernel task.process
  obtain ⟨_, back⟩ := retire_sig (owner := tid) ctx.kernel tid task.process
  have childless : (VM.retireExitTask ctx.kernel tid task.process).childrenOf tid = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨pid, g⟩ member
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    have hit : (VM.retireExitTask ctx.kernel tid task.process).process? pid = some g :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    obtain ⟨g0, was, same⟩ := back pid g hit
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
    exact retire
  · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    split at more
    · rename_i grp hgrp
      obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      refine finish_kill retire (fun p hp s hs => by rw [hgrp] at hp; cases hp; simp [hs])
        (fun _ killed => ?_) done
      cases g : grp.groupExit with
      | none =>
        simp only [g, Option.getD_none] at killed
        exact own killed
      | some st =>
        simp only [g, Option.getD_some] at killed
        apply retire.dying
        unfold dyingK
        rw [← lead, hgrp]
        simp [g, killed]
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-! ## A whole stage, and the exiting reply -/

/-- One exit stage of the selected child. Site facts as in `advance_sig`, plus the child leads
its group. -/
theorem advance_kill {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool} {out : Outcome}
    {t : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some t) (found : ctx.kernel.task? t = some task)
    (phase : task.phase = .exiting work) (lead : task.process = t.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some t)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    ResumeKillStep t ctx.kernel last.kernel := by
  cases st : work.stage with
  | cleanup => exact cleanup_kill current found phase lead st ran
  | release => exact release_kill sockets current found phase st ran
  | notify => exact notify_kill current found phase lead group parents st ran

/-- The exiting reply: one stage under stack growth. -/
theorem exiting_reply_kill {k : KernelData} {answers : List Answer} {cpu : CpuInfo} {r : Result}
    {work : Task.ExitWork} {t : Tid} {task : Task} (sockets : OnlyVsockSockets k)
    (current : k.current = some t) (found : k.task? t = some task)
    (phase : task.phase = .exiting work) (lead : task.process = t.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, k.process? pid = some g → g.parentThread ≠ some t)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    ResumeKillStep t k r.kernel := by
  obtain ⟨last, body, eq⟩ := runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  exact retry_exit
    (P := fun u => u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.current = k.current ∧
      u.sockets = k.sockets)
    (Q := fun _ u => ResumeKillStep t k u)
    (fun _ _ _ _ _ _ old => by unfold StackGrowth.grow; split <;> exact old)
    (fun {c l v} same run => (ResumeKillStep.tables same.1 same.2.1).trans
      (advance_kill (fun id sock got => sockets id sock (by
          simpa only [KernelData.socket?, same.2.2.2] using got))
        (same.2.2.1.trans current) (by simpa only [KernelData.task?, same.1] using found) phase lead group
        (fun pid g got => parents pid g (by simpa only [KernelData.process?, same.2.1] using got)) run))
    ⟨rfl, rfl, rfl, rfl⟩ body

/-- The exit-stage family: the caller is the child (PID 1 is settled; the domain has the one
child), which leads its group outside namespace init, and every group's parent is PID 1 or none. -/
theorem exitKill_of {s : KernelState} {answers : List Answer} {tid : Tid} (mi : MachineInv s)
    (facts : Procs.Facts s.external (some tid)) (outside : tid.toProcessId ≠ .namespaceInit) :
    ExitKill tid s answers := by
  intro t task work r current found phase ran
  have exitW : task.exitWork = some work := by simp [Task.exitWork, phase]
  obtain rfl : t = tid := by
    rcases facts.domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Option.isSome_of_eq_some found)) with one | child
    · subst one
      have idle := (mi.pid1.settled task found).idle
      rw [exitW] at idle
      cases idle
    · exact Option.some.inj child
  have lead : task.process = t.toProcessId := facts.leaders t task found
  refine ⟨exiting_reply_kill mi.sockets current found phase lead (lead ▸ outside) ?_ ran, ?_⟩
  · intro pid g got same
    by_cases init : pid = .namespaceInit
    · subst init
      rw [facts.initParent g got] at same
      cases same
    · rw [facts.parents pid g got init] at same
      apply outside
      rw [← Option.some.inj same]
      rfl
  · intro alive
    exfalso
    unfold aliveK at alive
    simp [found, exitW] at alive

end ProvableZdr.Gate.Proof.KfSigkill
