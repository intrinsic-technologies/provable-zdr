import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReap
import ProvableZdr.Gate.Proof.Machine.Fields.MasksExitStages
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitCleanupFrame

/-! # `SigStep` through the exit stages

One stage of `Exit.advance` for the exiting task `t` is a `SigStep t`:
- cleanup: the startup TID store, the `PF_EXITING` status refresh, or `Exit.cleanup` (stores and
  futex wakes) followed by the move to release;
- release: `releaseDeparted` keeps the task and process tables;
- notify: the task leaves, reparenting is a no-op (no group names `t` as its parent), and the last
  task of a group publishes its status (`finishProcess`), which keeps a committed status and may
  erase or reap the group.

Then the exiting reply (`exiting_reply_sig`) and its engine edge (`exiting_edge_sig`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk

private theorem memory_tables {k u : KernelData} (frame : Procs.MemoryFrame k u) :
    u.tasks = k.tasks ∧ u.processes = k.processes := by
  cases frame
  exact ⟨rfl, rfl⟩

namespace SigStep

/-- A step that only removes task and group rows, keeping the group of every surviving task whose
group existed. -/
theorem of_sub {owner : Tid} {k u : KernelData}
    (tasks : ∀ q t, u.task? q = some t → k.task? q = some t)
    (procs : ∀ pid p, u.process? pid = some p → k.process? pid = some p)
    (group : ∀ q t, u.task? q = some t → (k.process? t.process).isSome → (u.process? t.process).isSome) :
    SigStep owner k u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t _ found i mem; exact .inl ⟨t, tasks q t found, mem⟩
  · intro pid p _ found i mem; exact .inl ⟨p, procs pid p found, mem⟩
  · intro q t _ found w; exact .inl ⟨t, tasks q t found, w⟩
  · intro q t old _ found was; rw [tasks q t found] at was; cases was; rfl
  · rintro q e w _ ⟨t, got, ph⟩; exact .inl ⟨t, tasks q t got, ph⟩
  · intro pid st h present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    rw [procs pid p hp] at h
    rw [hp]; exact h
  · intro q t old found was; rw [tasks q t found] at was; cases was; rfl
  · intro q t old found was h; rw [tasks q t found] at was; cases was; exact group q t found h
  · intro q t old found was h; rw [tasks q t found] at was; cases was; exact h
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q t found i mem; exact r.pending q t (tasks q t found) i mem
    · intro q t w found wk; exact r.work q t w (tasks q t found) wk
    · intro pid p found i mem; exact r.shared pid p (procs pid p found) i mem
    · intro pid p st found g; exact r.group pid p st (procs pid p found) g
    · intro pid p st found l; exact r.leader pid p st (procs pid p found) l
  · intro q h
    obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp h
    rw [tasks q t found]; rfl
  · intro pid h
    obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp h
    rw [procs pid p found]; rfl

/-- Erasing a group none of whose tasks is left. -/
theorem eraseProcess {owner : Tid} {k : KernelData} {pid : ProcessId}
    (noTask : ∀ q t, k.task? q = some t → t.process ≠ pid) :
    SigStep owner k {k with processes := k.processes.erase pid} := by
  have look (x : ProcessId) : ({k with processes := k.processes.erase pid} : KernelData).process? x =
      if compare pid x = .eq then none else k.process? x := by
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  refine of_sub (fun q t found => found) (fun x p found => ?_) (fun q t found h => ?_)
  · rw [look] at found
    split at found
    · cases found
    · exact found
  · rw [look, if_neg]
    · exact h
    · intro eq
      exact noTask q t found (groupEq eq).symm

/-- Erasing a task row, unselecting it and dropping its CPU clock. -/
theorem eraseTask {owner : Tid} (k : KernelData) (tid : Tid) :
    SigStep owner k { k with
      current := none, tasks := k.tasks.erase tid
      time := { k.time with observations := k.time.observations.erase (.threadCpu tid) } } := by
  refine of_sub (fun q t found => ?_) (fun _ _ found => found) (fun _ _ _ h => h)
  have lookup : (k.tasks.erase tid)[q]? = if compare tid q = .eq then none else k.tasks[q]? :=
    Std.TreeMap.getElem?_erase
  simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup] at found
  split at found
  · cases found
  · simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found

theorem unselect {owner : Tid} (k : KernelData) : SigStep owner k {k with current := none} :=
  of_tables rfl rfl

/-- The exiting owner moves to another exit work, unselected: the frame part. -/
theorem setExiting_core {owner : Tid} (k : KernelData) (w : Task.ExitWork) :
    SigCore owner k {k.modifyTask owner (fun t => {t with phase := .exiting w}) with current := none} :=
  (modifyTask_core k owner (fun t => {t with phase := .exiting w}) (fun _ _ => rfl)
    (fun _ _ i mem => .inl mem) (fun _ _ wk => .inl wk)
    (fun ne => absurd rfl ne) (fun ne => absurd rfl ne)
    (fun _ _ _ => by simp [Task.exitWork])).trans (unselect _).core

/-- The range part: the new status is in range. -/
theorem setExiting_ranged {owner : Tid} (k : KernelData) (w : Task.ExitWork)
    (range : Contracts.Attempt.StatusRange w.status) (r : Ranged k) :
    Ranged {k.modifyTask owner (fun t => {t with phase := .exiting w}) with current := none} :=
  (modifyTask_ranged k owner (fun t => {t with phase := .exiting w}) (fun _ _ i mem => .inl mem)
    (fun _ _ w' h => by
      simp only [Task.exitWork, Option.some.injEq] at h
      subst h; exact range) r).congr rfl rfl

theorem setExiting {owner : Tid} (k : KernelData) (w : Task.ExitWork)
    (range : Ranged k → Contracts.Attempt.StatusRange w.status) :
    SigStep owner k {k.modifyTask owner (fun t => {t with phase := .exiting w}) with current := none} :=
  .ofCore (setExiting_core k w) (fun r => setExiting_ranged k w (range r) r)

end SigStep

/-- A wait status from the group's committed exit or a fallback status in range. -/
theorem groupStatus_range {k : KernelData} {pid : ProcessId} {st : ExitStatus} (r : Ranged k)
    (fallback : Contracts.Attempt.StatusRange st) :
    Contracts.Attempt.StatusRange (((k.process? pid).bind (·.groupExit)).getD st) := by
  cases h : k.process? pid with
  | none => exact fallback
  | some p =>
    cases g : p.groupExit with
    | none => simpa [g] using fallback
    | some s => simpa [g] using r.group pid p s h g

/-- The exiting task's status is in range. -/
theorem ownStatus_range {k : KernelData} {tid : Tid} {task : Task} {work : Task.ExitWork}
    (found : k.task? tid = some task) (phase : task.phase = .exiting work) (r : Ranged k) :
    Contracts.Attempt.StatusRange work.status :=
  r.work tid task work found (by simp [Task.exitWork, phase])

/-! ## Cleanup -/

/-- A futex wake turns a futex wait into a parked completion. -/
theorem wakeWaiter_sig {owner : Tid} (k : KernelData) (tid : Tid) :
    SigStep owner k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine SigStep.modifyTask_view k tid _ (fun t => ?_) (fun t e w h => ?_)
  · split
    · rename_i ph
      simp [taskSignalView, Task.exitWork, ph]
    · rfl
  · split at h
    · cases h
    · exact h

instance (owner : Tid) (base : KernelData) : Quiet.ExitCleanup.Operations (SigStep owner base) where
  stores old edits := by
    obtain ⟨tasks, procs⟩ := memory_tables (Procs.MemoryFrame.of_stores edits)
    exact old.trans (SigStep.of_tables tasks procs)
  wake tid old := old.trans (wakeWaiter_sig _ tid)

private theorem cleanup_sig {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    SigStep tid ctx.kernel last.kernel := by
  have own := ownStatus_range owner phase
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
    have first := SigStep.of_tables (owner := tid) tasks procs
    exact .ofCore (first.core.trans (SigStep.setExiting_core _ _))
      (fun r => SigStep.setExiting_ranged _ _ (own r) (first.ranged r))
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact SigStep.setExiting _ _ (fun r => groupStatus_range r (own r))
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      have first := Quiet.ExitCleanup.cleanup (I := SigStep tid _) _ _ _ (SigStep.refl tid _) cleaned
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact .ofCore (first.core.trans (SigStep.setExiting_core _ _))
        (fun r => SigStep.setExiting_ranged _ _ (own r) (first.ranged r))

/-! ## Release -/

private theorem release_sig {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    SigStep tid ctx.kernel last.kernel := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  have own := ownStatus_range (k := k) owner phase
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok next =>
    -- lean-x86: the release returns only the kernel; `setReleased` emits its outputs.
    rw [released] at raw
    dsimp only at raw
    simp only [Syscalls.setReleased_run] at raw
    cases raw
    obtain ⟨tasks, groups⟩ := MaskSteps.releaseDeparted (k := VM.finishExitStage k tid work .notify)
      sockets (KernelData.releaseDepartedE_of_ok released)
    exact (SigStep.setExiting k {work with stage := .notify} own).trans (SigStep.of_tables tasks groups)

/-! ## Notify -/

/-- Retiring the exiting task: its group's signal target and remembered leader, then its row.
Every group row stays, with its parent. -/
theorem retire_sig {owner : Tid} (k : KernelData) (tid : Tid) (pid : ProcessId) :
    SigStep owner k (VM.retireExitTask k tid pid) ∧
      ∀ other g, (VM.retireExitTask k tid pid).process? other = some g →
        ∃ g0, k.process? other = some g0 ∧ g.parentThread = g0.parentThread := by
  have signal : SigStep owner k (k.retireSignalTarget pid tid) ∧
      ∀ other g, (k.retireSignalTarget pid tid).process? other = some g →
        ∃ g0, k.process? other = some g0 ∧ g.parentThread = g0.parentThread := by
    unfold KernelData.retireSignalTarget
    split
    · exact ⟨.refl _ _, fun _ g got => ⟨g, got, rfl⟩⟩
    · refine ⟨SigStep.modifyProcess_view _ _ _ (fun _ => rfl), fun other g got => ?_⟩
      rcases process?_modifyProcess _ _ _ _ got with same | ⟨g0, was, rfl⟩
      · exact ⟨g, same, rfl⟩
      · exact ⟨g0, was, rfl⟩
  have leader (v : KernelData) : SigStep owner v (v.rememberLeader pid) ∧
      ∀ other g, (v.rememberLeader pid).process? other = some g →
        ∃ g0, v.process? other = some g0 ∧ g.parentThread = g0.parentThread := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · refine ⟨SigStep.modifyProcess_view _ _ _ (fun _ => rfl), fun other g got => ?_⟩
      rcases process?_modifyProcess _ _ _ _ got with same | ⟨g0, was, rfl⟩
      · exact ⟨g, same, rfl⟩
      · exact ⟨g0, was, rfl⟩
    · exact ⟨.refl _ _, fun _ g got => ⟨g, got, rfl⟩⟩
  dsimp only [VM.retireExitTask]
  split
  · refine ⟨(signal.1.trans (leader _).1).trans (SigStep.eraseTask _ tid), fun other g got => ?_⟩
    obtain ⟨g1, was1, same1⟩ := (leader _).2 other g got
    obtain ⟨g0, was0, same0⟩ := signal.2 other g1 was1
    exact ⟨g0, was0, same1.trans same0⟩
  · exact ⟨signal.1.trans (SigStep.eraseTask _ tid), signal.2⟩

/-- `do_notify_parent` for a group none of whose tasks is left: unchanged, erased or reaped. -/
theorem prepare_sig {owner : Tid} {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (noTask : ∀ q t, k.task? q = some t → t.process ≠ pid)
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : SigStep owner k u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .refl _ _
        | exact SigStep.eraseProcess noTask
        | (split <;> first | exact .refl _ _ | exact reap_sig noTask))
    | split at ran

/-- Publishing a group's exit when none of its tasks is left and a committed status is the one
published: the frame part, and the range part given both statuses in range. -/
theorem finish_sig {owner : Tid} {k u : KernelData} {pid : ProcessId} {st nt : ExitStatus}
    {es : List Event}
    (keep : ∀ p, k.process? pid = some p → ∀ s, p.groupExit = some s → s = st)
    (noTask : ∀ q t, k.task? q = some t → t.process ≠ pid)
    (ran : k.finishProcess pid st nt = .ok (u, es)) :
    SigCore owner k u ∧ (Contracts.Attempt.StatusRange st → Contracts.Attempt.StatusRange nt →
      Ranged k → Ranged u) := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  let marked := k.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nt}
  have core : SigCore owner k marked :=
    SigStep.modifyProcess_core k pid _ (fun _ _ i mem => .inl mem)
      (fun p s found g => by rw [keep p found s g])
  have ranged (hst : Contracts.Attempt.StatusRange st) (hnt : Contracts.Attempt.StatusRange nt)
      (r : Ranged k) : Ranged marked :=
    SigStep.modifyProcess_ranged k pid _ (fun _ _ i mem => .inl mem)
      (fun _ _ s g => by cases g; exact .inr hst) (fun _ _ s g => by cases g; exact .inr hnt) r
  cases prepared : marked.prepareParentNotification pid with
  | error e => rw [prepared] at ran; cases ran
  | ok pair =>
    rw [prepared] at ran
    obtain ⟨s', queue⟩ := pair
    have prep : SigStep owner marked s' := prepare_sig noTask prepared
    rw [show ∀ (x : KernelData × Bool) (f : KernelData × Bool → Except String (KernelData × List Event)),
      (Except.ok x >>= f) = f x from fun _ _ => rfl] at ran
    dsimp only at ran
    split at ran
    · cases ran
      have done := prep.congr_right (u' := {s' with notifyingChild := some pid}) rfl rfl
      exact ⟨core.trans done.core, fun hst hnt r => done.ranged (ranged hst hnt r)⟩
    · cases ran
      exact ⟨core.trans prep.core, fun hst hnt r => prep.ranged (ranged hst hnt r)⟩

private theorem notify_sig {ctx last : Context} {out : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    SigStep tid ctx.kernel last.kernel := by
  have own := ownStatus_range found phase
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
  obtain ⟨retire, back⟩ := retire_sig (owner := tid) ctx.kernel tid task.process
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
  · rename_i lonely
    have noTask : ∀ q t, (VM.retireExitTask ctx.kernel tid task.process).task? q = some t →
        t.process ≠ task.process := by
      intro q t got same
      apply lonely
      exact List.any_eq_true.mpr ⟨(q, t), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr got,
        by simp [same]⟩
    obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    split at more
    · rename_i grp hgrp
      obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      have hst (r : Ranged ctx.kernel) :
          Contracts.Attempt.StatusRange (grp.groupExit.getD work.status) := by
        cases g : grp.groupExit with
        | none => exact own r
        | some s => exact (retire.ranged r).group _ grp s hgrp g
      obtain ⟨core, ranged⟩ := finish_sig (owner := tid)
        (fun p hp s hs => by rw [hgrp] at hp; cases hp; simp [hs]) noTask done
      refine .ofCore (retire.core.trans core) (fun r => ranged (hst r) ?_ (retire.ranged r))
      split
      · exact own r
      · exact hst r
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-! ## A whole stage, and the exiting reply -/

/-- One exit stage of the selected task `t`. Site facts: the sockets are AF_VSOCK (release); the
task's group is not namespace init and no group names `t` as its parent (notify: reparenting
returns its kernel). -/
theorem advance_sig {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool} {out : Outcome}
    {t : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some t) (found : ctx.kernel.task? t = some task)
    (phase : task.phase = .exiting work) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some t)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    SigStep t ctx.kernel last.kernel := by
  cases st : work.stage with
  | cleanup => exact cleanup_sig current found phase st ran
  | release => exact release_sig sockets current found phase st ran
  | notify => exact notify_sig current found phase group parents st ran

/-- Every successful run of `op` returns `x`. -/
def Yields (x : Outcome) (op : SysM Outcome) : Prop :=
  ∀ {ctx next v}, op.run ctx = .ok (v, next) → v = x

namespace Yields

theorem ret (x : Outcome) : Yields x (pure x) := by
  rintro _ _ _ ⟨⟩; rfl

theorem stop (x : Outcome) (err : Stop) : Yields x (throw err) := by
  rintro _ _ _ ⟨⟩

theorem bind {x : Outcome} {α : Type} {a : SysM α} {f : α → SysM Outcome} (rest : ∀ y, Yields x (f y)) :
    Yields x (a >>= f) := by
  intro ctx last value ran
  obtain ⟨y, mid, _, right⟩ := run_bind_ok ran
  exact rest y right

end Yields

/-- An exit stage always ends in `.exits`. -/
theorem advance_exits (work : Task.ExitWork) (clear : Option Bool) :
    Yields .exits (Exit.advance work clear) := by
  unfold Exit.advance
  repeat' (try dsimp only) <;> first
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind (fun _ => ?_)
    | split

/-- The exiting reply: one stage under stack growth, read off `runOutcome`. -/
theorem exiting_reply_sig {k : KernelData} {answers : List Answer} {cpu : CpuInfo} {r : Result}
    {work : Task.ExitWork} {t : Tid} {task : Task} (sockets : OnlyVsockSockets k)
    (current : k.current = some t) (found : k.task? t = some task)
    (phase : task.phase = .exiting work) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, k.process? pid = some g → g.parentThread ≠ some t)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    SigStep t k r.kernel ∧ r.outcome = .exits := by
  obtain ⟨last, body, eq⟩ := runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  exact retry_exit
    (P := fun u => u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.current = k.current ∧
      u.sockets = k.sockets)
    (Q := fun v u => SigStep t k u ∧ v = .exits)
    (fun _ _ _ _ _ _ old => by unfold StackGrowth.grow; split <;> exact old)
    (fun {c l v} same run => ⟨(SigStep.of_tables same.1 same.2.1).trans
      (advance_sig (fun id sock got => sockets id sock (by
          simpa only [KernelData.socket?, same.2.2.2] using got))
        (same.2.2.1.trans current) (by simpa only [KernelData.task?, same.1] using found) phase group
        (fun pid g got => parents pid g (by simpa only [KernelData.process?, same.2.1] using got)) run),
      advance_exits work none run⟩)
    ⟨rfl, rfl, rfl, rfl⟩ body

/-- The exiting reply's engine edge: the edge's kernel is the reply's. -/
theorem exiting_edge_sig {s u : KernelState} {answers : List Answer} {r : Result} {es}
    {work : Task.ExitWork} {t : Tid} {task : Task} (sockets : OnlyVsockSockets s.external)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, s.external.process? pid = some g → g.parentThread ≠ some t)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s t r = .next u es) :
    SigStep t s.external u.external := by
  obtain ⟨step, out⟩ := exiting_reply_sig sockets current found phase group parents ran
  rw [(completeSyscall_exits out completed).1]
  exact step

end ProvableZdr.Gate.Proof.KfSigkill
