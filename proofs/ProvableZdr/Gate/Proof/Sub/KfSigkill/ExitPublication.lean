import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitRanged
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubStart
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubExitGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigResume

/-! # `Frame.exitProvenance.replyCurrent`: where a reply publishes an exit status

A reply by the current task `t` publishes at most its own group's status, and only from the notify
stage, which runs either as the exit stage of the reply or inline in `exit_group` (231) without a
yield. `Placed base pid k es`: every status published at `k` and not at `base` is `pid`'s, reported
by an `Event.exit` in `es` or held for a SIGCHLD reply (`notifyingChild`, with no task current).

- Every other handler, the child start, and the cleanup and release stages keep
  `Frame.Publication.Rows` (`handler_pub`, `start_pub`, `cleanup_rows`, `release_rows`).
- The notify stage (`notify_placed`): retiring the task keeps the statuses; when it was the last of
  its group, `finishProcess` publishes the group status with its event, or queues the SIGCHLD reply.
- `exit_group` without a yield runs the caller's stages inline (`lone_runStages_placed`,
  `lone_group_placed`, a copy of the walks of `ReplyCurrentExitGroup` with `Placed`).

The range part, `StatusRange`, is `Ranged` at the edge's target (`ranged_step`, with `replyRanged`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Frame.Publication

namespace ExitPub

/-- Every status published at `k` and not at `base` is `pid`'s, with its report in `es` or its
SIGCHLD reply pending. -/
def Placed (base : KernelData) (pid : ProcessId) (k : KernelData) (es : List Event) : Prop :=
  ∀ q st, (k.process? q).bind Process.exitStatus = some st →
    (base.process? q).bind Process.exitStatus ≠ some st →
    q = pid ∧ (Event.exit q st ∈ es ∨ (k.current = none ∧ k.notifyingChild = some q))

theorem placed_of_rows {base k : KernelData} (m : Rows base k) (pid : ProcessId) (es : List Event) :
    Placed base pid k es :=
  fun q st pub fresh => (fresh (m.retained q st pub)).elim

/-- `Rows` across a step that only drops task rows, keeping each surviving task's group and each
group's exit fields. -/
theorem rows_sub {base k u : KernelData} (prior : Rows base k)
    (tasks : ∀ id t, u.task? id = some t → ∃ old, k.task? id = some old ∧ old.process = t.process)
    (groups : ∀ q p, u.process? q = some p → ∃ old, k.process? q = some old ∧
      old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus) : Rows base u := by
  refine ⟨fun pid st published => ?_, fun tid t p found group => ?_⟩
  · obtain ⟨p, found, status⟩ := Option.bind_eq_some_iff.mp published
    obtain ⟨old, was, g, l⟩ := groups pid p found
    exact prior.retained pid st (by simpa only [was, Option.bind_some, Process.exitStatus, g, l] using status)
  · obtain ⟨old, was, same⟩ := tasks tid t found
    obtain ⟨g0, was0, _, l⟩ := groups _ _ group
    rw [← l]
    exact prior.live tid old g0 was (by rw [same]; exact was0)

/-! ## Retiring the exiting task -/

private theorem retire_groups (k : KernelData) (tid : Tid) (pid : ProcessId) :
    ∀ q p, (VM.retireExitTask k tid pid).process? q = some p →
      ∃ old, k.process? q = some old ∧ old.groupExit = p.groupExit ∧
        old.leaderExitStatus = p.leaderExitStatus := by
  have signal : ∀ q p, (k.retireSignalTarget pid tid).process? q = some p →
      ∃ old, k.process? q = some old ∧ old.groupExit = p.groupExit ∧
        old.leaderExitStatus = p.leaderExitStatus := by
    unfold KernelData.retireSignalTarget
    split
    · exact fun _ p got => ⟨p, got, rfl, rfl⟩
    · intro q p got
      rcases process?_modifyProcess _ _ _ _ got with same | ⟨g0, was, rfl⟩
      · exact ⟨p, same, rfl, rfl⟩
      · exact ⟨g0, was, rfl, rfl⟩
  have leader (v : KernelData) : ∀ q p, (v.rememberLeader pid).process? q = some p →
      ∃ old, v.process? q = some old ∧ old.groupExit = p.groupExit ∧
        old.leaderExitStatus = p.leaderExitStatus := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · intro q p got
      rcases process?_modifyProcess _ _ _ _ got with same | ⟨g0, was, rfl⟩
      · exact ⟨p, same, rfl, rfl⟩
      · exact ⟨g0, was, rfl, rfl⟩
    · exact fun _ p got => ⟨p, got, rfl, rfl⟩
  dsimp only [VM.retireExitTask]
  split
  · intro q p got
    obtain ⟨g1, was1, a1, b1⟩ := leader _ q p got
    obtain ⟨g0, was0, a0, b0⟩ := signal q g1 was1
    exact ⟨g0, was0, a0.trans a1, b0.trans b1⟩
  · exact signal

private theorem retire_gone (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (VM.retireExitTask k tid pid).task? tid = none := by
  dsimp only [VM.retireExitTask]
  split <;> exact Std.TreeMap.getElem?_erase_self

private theorem retire_idle (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (VM.retireExitTask k tid pid).current = none := by
  dsimp only [VM.retireExitTask]

theorem retire_rows {base k : KernelData} (prior : Rows base k) (tid : Tid) (pid : ProcessId) :
    Rows base (VM.retireExitTask k tid pid) := by
  have ss := (retire_sig (owner := tid) k tid pid).1
  refine rows_sub prior (fun id t got => ?_) (retire_groups k tid pid)
  obtain ⟨old, was⟩ := Option.isSome_iff_exists.mp (ss.back id (by rw [got]; rfl))
  exact ⟨old, was, (ss.process id t old got was).symm⟩

/-! ## Publishing the group status -/

private theorem prepare_shape {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) :
    (u = k ∨ u = {k with processes := k.processes.erase pid} ∨ u = k.reapProcess pid) ∧
      (queue = true → u = k) := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact ⟨.inl rfl, fun _ => rfl⟩
        | exact ⟨.inr (.inl rfl), fun h => by cases h⟩
        | (split <;> first
            | exact ⟨.inl rfl, fun _ => rfl⟩
            | exact ⟨.inr (.inr rfl), fun h => by cases h⟩))
    | split at ran

private theorem erase_at (m : KernelData) (pid q : ProcessId) :
    ({m with processes := m.processes.erase pid} : KernelData).process? q =
      if pid = q then none else m.process? q := by
  by_cases h : pid = q
  · subst h
    rw [if_pos rfl]
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.getElem?_erase_self
  · rw [if_neg h]
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    rw [if_neg (fun e => h (SigStep.groupEq e))]

private theorem reap_at (m : KernelData) (pid q : ProcessId) :
    (m.reapProcess pid).process? q = if pid = q then none else m.process? q :=
  erase_at m pid q

private theorem reap_task (m : KernelData) (pid : ProcessId) (t : Tid) (none_ : m.task? t = none) :
    (m.reapProcess pid).task? t = none := by
  simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map] at none_ ⊢
  rw [none_]
  rfl

/-- `finishProcess`: other groups are kept; the group itself, if still present, has published
`st`, with its event or its SIGCHLD reply pending. -/
theorem finish_props {k k' : KernelData} {pid : ProcessId} {st nst : ExitStatus} {es : List Event}
    (ran : k.finishProcess pid st nst = .ok (k', es)) :
    (∀ q, pid ≠ q → k'.process? q = k.process? q) ∧
    (∀ p, k'.process? pid = some p → p.exitStatus = some st ∧
      (Event.exit pid st ∈ es ∨ k'.notifyingChild = some pid)) ∧
    k'.current = k.current ∧ (∀ t, k.task? t = none → k'.task? t = none) := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  let marked := k.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nst}
  have markedOther : ∀ q, pid ≠ q → marked.process? q = k.process? q := fun q ne => by
    simp only [marked, SigStep.process?_modifyProcess', if_neg ne]
  have markedSelf : ∀ p, marked.process? pid = some p → p.exitStatus = some st := fun p got => by
    simp only [marked, SigStep.process?_modifyProcess', if_pos rfl] at got
    obtain ⟨old, _, rfl⟩ := Option.map_eq_some_iff.mp got
    rfl
  cases prepared : marked.prepareParentNotification pid with
  | error e => rw [prepared] at ran; cases ran
  | ok pair =>
    rw [prepared] at ran
    obtain ⟨s', queue⟩ := pair
    obtain ⟨shape, queued⟩ := prepare_shape prepared
    rw [show ∀ (x : KernelData × Bool) (f : KernelData × Bool → Except String (KernelData × List Event)),
      (Except.ok x >>= f) = f x from fun _ _ => rfl] at ran
    dsimp only at ran
    have other : ∀ q, pid ≠ q → s'.process? q = k.process? q := by
      intro q ne
      rcases shape with rfl | rfl | rfl
      · exact markedOther q ne
      · rw [erase_at, if_neg ne]; exact markedOther q ne
      · rw [reap_at, if_neg ne]; exact markedOther q ne
    have self : ∀ p, s'.process? pid = some p → p.exitStatus = some st := by
      intro p got
      rcases shape with rfl | rfl | rfl
      · exact markedSelf p got
      · rw [erase_at, if_pos rfl] at got; cases got
      · rw [reap_at, if_pos rfl] at got; cases got
    have cur : s'.current = k.current := by
      rcases shape with rfl | rfl | rfl <;> rfl
    have tasks : ∀ t, k.task? t = none → s'.task? t = none := by
      intro t none_
      rcases shape with rfl | rfl | rfl
      · exact none_
      · exact none_
      · exact reap_task marked pid t none_
    split at ran
    · cases ran
      exact ⟨other, fun p got => ⟨self p got, .inr rfl⟩, cur, tasks⟩
    · cases ran
      exact ⟨other, fun p got => ⟨self p got, .inl (List.mem_singleton_self _)⟩, cur, tasks⟩

/-! ## The stages -/

private instance (base : KernelData) : Quiet.ExitCleanup.Operations (Rows base) where
  stores old edits := Pub.memory old (Procs.MemoryFrame.of_stores edits)
  wake tid old := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
    exact rows_modifyTask old tid _ (fun t => by split <;> rfl)

private theorem rows_exiting {base k u : KernelData} (prior : Rows base k) (tid : Tid) (f : Task → Task)
    (process : ∀ t, (f t).process = t.process)
    (tasks : u.tasks = (k.modifyTask tid f).tasks) (procs : u.processes = k.processes) : Rows base u :=
  (rows_modifyTask prior tid f process).tables tasks procs

theorem cleanup_rows {base : KernelData} {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} (rows : Rows base ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    Rows base last.kernel := by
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
    have m1 := Pub.memory rows (Procs.MemoryFrame.scalar (n := 4) copied)
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    refine rows_exiting m1 tid _ ?_ rfl rfl
    intro _; rfl
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      refine rows_exiting rows tid _ ?_ rfl rfl
      intro _; rfl
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      have first := Quiet.ExitCleanup.cleanup (I := Rows base) _ _ _ rows cleaned
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      refine rows_exiting first tid _ ?_ rfl rfl
      intro _; rfl

theorem release_rows {base : KernelData} {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} (rows : Rows base ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    Rows base last.kernel := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok u =>
    rw [released] at raw
    cases raw
    -- lean-x86: `releaseDeparted` returns the kernel alone; the old pair shape is
    -- `releaseDepartedE` (LinuxLemmas.Close).
    obtain ⟨tasks, groups⟩ := MaskSteps.releaseDeparted (k := VM.finishExitStage k tid work .notify)
      sockets (KernelData.releaseDepartedE_of_ok released)
    have mid : Rows base (VM.finishExitStage k tid work .notify) :=
      (rows_modifyTask rows tid (fun t => {t with phase := .exiting {work with stage := .notify}})
        (fun _ => rfl)).tables rfl rfl
    exact mid.tables tasks groups

private theorem liftM_ctx {α : Type} {x : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .ok (v, last)) : last = ctx := by
  cases x with
  | error err => cases ran
  | ok a => cases ran; rfl

/-- The notify stage of the current task `tid`, which leads its group: the task leaves, and its
group's status, if published, is reported or awaits its SIGCHLD reply. -/
theorem notify_placed {base : KernelData} {ctx last : Context} {out : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} (rows : Rows base ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (lead : task.process = tid.toProcessId) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    Placed base tid.toProcessId last.kernel last.events ∧ last.kernel.task? tid = none := by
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
  have retired : Rows base (VM.retireExitTask ctx.kernel tid task.process) :=
    retire_rows rows tid task.process
  have gone := retire_gone ctx.kernel tid task.process
  have idle := retire_idle ctx.kernel tid task.process
  split at rest
  · obtain ⟨_, c4, set, tail⟩ := run_bind_ok rest
    cases set
    cases tail
    exact ⟨placed_of_rows retired _ _, gone⟩
  · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    split at more
    · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      have same5 := liftM_ctx finished
      subst same5
      obtain ⟨other, self, curEq, tasks⟩ := finish_props done
      refine ⟨fun q st pub fresh => ?_, tasks _ gone⟩
      by_cases hq : task.process = q
      · subst hq
        refine ⟨lead, ?_⟩
        obtain ⟨p, got, status⟩ := Option.bind_eq_some_iff.mp pub
        obtain ⟨published, report⟩ := self p got
        obtain rfl : st = _ := Option.some.inj (status.symm.trans published)
        rcases report with ev | queued
        · exact .inl (List.mem_append_right _ ev)
        · exact .inr ⟨curEq.trans idle, queued⟩
      · exact (fresh (retired.retained q st (by rw [← other q hq]; exact pub))).elim
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- One exit stage of the current task: `Rows`, or its notify stage placed. -/
theorem advance_placed {base : KernelData} {ctx last : Context} {work : Task.ExitWork}
    {clear : Option Bool} {out : Outcome} {t : Tid} {task : Task} (rows : Rows base ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some t) (found : ctx.kernel.task? t = some task)
    (lead : task.process = t.toProcessId) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some t)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    Rows base last.kernel ∨ (Placed base t.toProcessId last.kernel last.events ∧ last.kernel.task? t = none) := by
  cases st : work.stage with
  | cleanup => exact .inl (cleanup_rows rows current found st ran)
  | release => exact .inl (release_rows rows sockets current found st ran)
  | notify => exact .inr (notify_placed rows current found lead group parents st ran)

/-! ## Wrappers (copied) -/

/-- `forIn` over a context invariant (a copy of `ReplyCurrentExitGroup.loop_ctx`). -/
private theorem loop_ctx {α : Type} {I : Context → Prop} (items : List α)
    (f : α → PUnit → SysM (ForInStep PUnit))
    (each : ∀ x ∈ items, ∀ {ctx last : Context} {v}, I ctx → (f x ⟨⟩).run ctx = .ok (v, last) → I last)
    {ctx last : Context} {v : PUnit} (holds : I ctx)
    (ran : (forIn items ⟨⟩ f).run ctx = .ok (v, last)) : I last := by
  induction items generalizing ctx with
  | nil =>
    simp only [List.forIn_nil] at ran
    cases ran
    exact holds
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step, mid, first, rest⟩ := run_bind_ok ran
    have next := each x (List.mem_cons_self ..) holds first
    cases step with
    | done b => cases rest; exact next
    | yield b => exact ih (fun y mem => each y (List.mem_cons_of_mem _ mem)) next rest

/-- Stack-growth retries over a kernel invariant (a copy of `ReplyCurrentExitGroup.retry_ctx`, the
conclusion on the value and the last context). -/
private theorem retry_ctx {α : Type} {P : KernelData → Prop} {Q : α → KernelData → List Event → Prop}
    {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → ctx.events = [] → body.run ctx = .ok (v, last) →
      Q v last.kernel last.events)
    {ctx last : Context} {v : α} (holds : P ctx.kernel) (old : ctx.events = [])
    (ran : (growingStacks body).run ctx = .ok (v, last)) : Q v last.kernel last.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran holds
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (grows _ _ _ _ _ _ holds) _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact @keep ⟨state, answers, ctx.events, some [], ctx.cpu⟩ mid val holds old accepted
    · contradiction

/-- `runOutcome_ok` with the events (copied). -/
private theorem runOutcome_events {k : KernelData} {answers cpu r} {body : SysM Outcome}
    (done : runOutcome k answers body cpu = .ok r) :
    ∃ last, body.run { kernel := k, answers := answers, cpu := cpu } = .ok (r.outcome, last) ∧
      r.kernel = last.kernel ∧ r.events = last.events := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
      (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
    dsimp only at done
    split at done
    · first
        | cases done
        | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
    · cases done; exact ⟨ctx, rfl, rfl, rfl⟩

/-- `Cleanup.OpenEvents.dispatch_outcome_release` with the kernel of an `.exits` outcome (copied):
the driver sweep runs on returns only. -/
private theorem dispatch_exits {k nr raw answers cpu r body}
    (route : catalog.lookup nr = some body)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (r.outcome,last) ∧
      (r.outcome = .exits → r.kernel = last.kernel ∧ r.events = last.events) := by
  unfold Syscalls.execute at ran
  rw [route] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair run
  obtain ⟨out,after⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at run
  obtain ⟨value,mid,handler,finish⟩ := Files.sysm_bind_ok run
  cases value <;> dsimp only at finish <;> try (cases finish; exact ⟨_,handler,fun _ => ⟨rfl, rfl⟩⟩)
  obtain ⟨task,next,getTask,sweep⟩ := Files.sysm_bind_ok finish
  obtain ⟨⟨⟩,last,release,done_⟩ := Files.sysm_bind_ok sweep
  cases done_
  have same : next = mid := by
    unfold getCurrentTask at getTask
    rw [StateT.run_bind,StateT.run_get,pure_bind] at getTask
    split at getTask <;> cases getTask
    rfl
  subst next
  exact ⟨_,handler,fun h => by cases h⟩

/-- `exit_group` (231) ends in `.exits` (a copy of `KillReply.exit_group_exits`). -/
private theorem group_exits (status : BitVec 32) : Yields .exits (Exit.group status) := by
  unfold Exit.group
  repeat' (try dsimp only) <;> first
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind (fun _ => ?_)
    | split

private theorem exit_group_exits {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) : r.outcome = .exits :=
  (dispatch_rel (R := fun _ => True) (post := fun out => out = .exits)
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun run => ⟨trivial, retry_exit (P := fun _ => True) (Q := fun v _ => v = .exits)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ body => group_exits _ body) trivial run⟩)
    (fun _ _ => trivial) ran).2

/-- An exit stage ends in `.exits` (a copy of `KillReply.stage_exits`). -/
private theorem stage_exits {k : KernelData} {answers cpu r} {work : Task.ExitWork}
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : r.outcome = .exits := by
  obtain ⟨last, body, _⟩ := runOutcome_ok ran
  unfold Syscalls.advanceExit at body
  exact retry_exit (P := fun _ => True) (Q := fun v _ => v = .exits) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ run => advance_exits work none run) trivial body

/-! ## The exit stage as the reply -/

theorem exit_stage_placed {s u : KernelState} {answers es} (mi : MachineInv s) {t task work r}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s t r = .next u es) :
    Placed s.external t.toProcessId u.external es := by
  obtain ⟨_, facts⟩ := mi.procs
  have child : t ≠ pid1 := by
    rintro rfl
    obtain ⟨t0, init, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (init.symm.trans found)
    simp [Task.exitWork, phase] at alive
  have lead : task.process = t.toProcessId := facts.leaders t task found
  have outside : t.toProcessId ≠ .namespaceInit := fun eq => child (congrArg ProcessId.leaderTid eq)
  have parents : ∀ pid g, s.external.process? pid = some g → g.parentThread ≠ some t := by
    intro pid g got same
    by_cases init : pid = .namespaceInit
    · subst init
      rw [facts.initParent g got] at same
      cases same
    · rw [facts.parents pid g got init] at same
      exact child (Option.some.inj same).symm
  obtain ⟨last, body, kEq, eEq⟩ := runOutcome_events ran
  obtain ⟨uEq, esEq, _⟩ := completeSyscall_exits (stage_exits ran) done_
  rw [uEq, esEq, kEq, eEq]
  unfold Syscalls.advanceExit at body
  have held := retry_ctx
    (P := fun k => k.tasks = s.external.tasks ∧ k.processes = s.external.processes ∧
      k.current = s.external.current ∧ k.sockets = s.external.sockets)
    (Q := fun _ k es => Rows s.external k ∨ (Placed s.external t.toProcessId k es ∧ k.task? t = none))
    (fun _ _ _ _ _ _ old => by unfold StackGrowth.grow; split <;> exact old)
    (fun {c l v} same _ run => advance_placed ((Rows.initial mi).tables same.1 same.2.1)
      (fun id sock got => mi.sockets id sock (by simpa only [KernelData.socket?, same.2.2.2] using got))
      (same.2.2.1.trans current) (by simpa only [KernelData.task?, same.1] using found) lead
      (lead ▸ outside)
      (fun pid g got => parents pid g (by simpa only [KernelData.process?, same.2.1] using got)) run)
    ⟨rfl, rfl, rfl, rfl⟩ rfl body
  rcases held with rows | ⟨placed, _⟩
  · exact placed_of_rows rows _ _
  · exact placed

/-! ## `exit_group` of the lone child (a copy of the walks of `ReplyCurrentExitGroup`) -/

/-- The walk's invariant: before the notify stage, `Rows` and the frame the stages need; after it,
the placement, with the caller gone. -/
abbrev J (s base : KernelData) (tid : Tid) (c : Context) : Prop :=
  (Rows base c.kernel ∧ Departs s c.kernel ∧ OnlyVsockSockets c.kernel) ∨
    (Placed base tid.toProcessId c.kernel c.events ∧ c.kernel.task? tid = none)

theorem lone_runStages_placed {s base : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (lead0 : task.process = tid.toProcessId)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (start : J s base tid ctx) (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) :
    J s base tid last := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine loop_ctx (I := J s base tid) _ _ (fun due _ c l v inv body => ?_) start looped
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work heq
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      obtain ⟨cur, got, exiting⟩ : ∃ cur, c.kernel.task? tid = some cur ∧
          cur.phase = .exiting work := by
        cases found : c.kernel.task? tid with
        | none => rw [found] at heq; cases heq
        | some cur =>
          rw [found] at heq
          simp only [Option.bind_some] at heq
          refine ⟨cur, rfl, ?_⟩
          unfold Task.exitWork at heq
          split at heq
          · rename_i w ph; cases heq; exact ph
          · cases heq
      rcases inv with ⟨rows, departs, sockets⟩ | ⟨_, gone⟩
      · have selected := Departs.select c.kernel tid lone.child (fun t e f ph => by
          obtain rfl := Option.some.inj (got.symm.trans f)
          rw [exiting] at ph
          cases ph)
        obtain ⟨⟨reached, _⟩, socks⟩ := lone.stage
          (ctx := { c with kernel := { c.kernel with current := some tid } })
          (departs.trans selected) (fun id sock g => sockets id sock g) rfl got exiting advanced
        obtain ⟨old', was, _, _, same, _⟩ := departs.tasks tid cur got
        obtain rfl : task = old' := Option.some.inj (lone.found.symm.trans was)
        have grp : cur.process ≠ .namespaceInit := same ▸ lone.group
        have lead : cur.process = tid.toProcessId := by
          first | (rw [same]; exact lead0) | (rw [← same]; exact lead0)
        have parents : ∀ pid g, ({ c.kernel with current := some tid } : KernelData).process? pid = some g →
            g.parentThread ≠ some tid := fun pid g row => by
          obtain ⟨g0, was0, _, parent⟩ := departs.groups _ _ row
          rw [parent]
          exact lone.parents pid g0 was0
        rcases advance_placed (ctx := { c with kernel := { c.kernel with current := some tid } })
            (rows.tables rfl rfl) (fun id sock g => sockets id sock g) rfl got lead grp parents
            advanced with r | p
        · exact Or.inl ⟨r, reached, socks⟩
        · exact Or.inr p
      · rw [gone] at got; cases got
    · cases body; exact inv
  · cases body; exact inv

/-- Committing the group exit keeps `Rows` (a copy of `PubExitGroup.commit_pub`). -/
private theorem commit_rows {base : KernelData} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)} (m : Rows base ctx.kernel)
    (live : ∀ p, ctx.kernel.process? pid = some p → p.leaderExitStatus = none)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) : Rows base last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    exact (staged_rows m pid group status chosen (live group chosen)).tables rfl rfl

/-- `Exit.group` by the lone child `tid`, from a kernel with the base's tables. -/
theorem lone_group_placed {s base : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (lead0 : task.process = tid.toProcessId)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (start : Quiet s ctx.kernel) (rows : Rows base ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    Rows base last.kernel ∨
      (Placed base tid.toProcessId last.kernel last.events ∧ last.kernel.task? tid = none) := by
  have lookup (t : Tid) : ctx.kernel.task? t = s.task? t := by
    simp only [KernelData.task?, start.tasks]
  unfold Exit.group at ran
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
    simpa [KernelData.currentTask?, current, lookup, lone.found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok _ =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    obtain ⟨memEq, departs⟩ := Departs.commitGroup committed
    have rows4 : Rows base c4.kernel :=
      commit_rows rows (fun p hit => rows.live tid task p ((lookup tid).trans lone.found) hit) committed
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      exact .inl ((same5 ▸ rows4 : Rows base c5.kernel).tables rfl rfl)
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have rows6 : Rows base c6.kernel := by rw [same6, same5]; exact rows4
      have reached6 : Departs s c6.kernel := by rw [same6, same5]; exact reached4
      have socks6 : OnlyVsockSockets c6.kernel := by rw [same6, same5]; exact socks4
      have others : ∀ x ∈ c5.kernel.tasks.toList,
          (x.fst != tid && members.any fun m => m.fst == x.fst) = false := by
        intro x _
        by_cases self : x.fst = tid
        · simp [self]
        · have none : (members.any fun m => m.fst == x.fst) = false := by
            apply List.any_eq_false.mpr
            rintro ⟨a, b⟩ mem
            rw [memEq] at mem
            unfold KernelData.threadsInOrder at mem
            obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
            have was : s.task? a = some b := by
              rw [← lookup]
              simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
            have same : b.process = task.process := by simpa using grouped
            rcases lone.alone a b was with mine | isInit
            · subst mine
              simp only [beq_iff_eq]
              exact fun eq => self eq.symm
            · obtain ⟨init, initFound, _, _, apart⟩ := lone.init
              subst isInit
              obtain rfl : init = b := Option.some.inj (initFound.symm.trans was)
              exact (apart same).elim
          simp [none]
      have finish : ∀ {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome}, J s base tid c →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          Rows base l.kernel ∨ (Placed base tid.toProcessId l.kernel l.events ∧ l.kernel.task? tid = none) := by
        intro clear f c l o held idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        have arrived := lone_runStages_placed lone lead0 held staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine Or.imp (fun h => h.1) id
          (loop_ctx (I := J s base tid) _ _ (fun x mem c l v inv step => ?_) arrived looped)
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      -- lean-x86: the last holder is read as a `LastHolderChoice` (its admission check
      -- is part of the read), so the stages run with no further split.
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (Or.inl ⟨rows6, reached6, socks6⟩)
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

/-- `exit_group` (231) by the lone child `owner`. -/
theorem handler_231_placed {base : KernelData} {owner : Tid} {k : KernelData} {raw : RawArguments}
    {answers cpu r} {task : Task}
    (selected : k.current = some owner) (lone : Lone k owner task) (lead0 : task.process = owner.toProcessId)
    (rows : Rows base k) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) :
    Placed base owner.toProcessId r.kernel r.events := by
  obtain ⟨last, run, same⟩ := dispatch_exits
    (body := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ran
  have held := retry_ctx (P := fun g => Quiet k g ∧ OnlyVsockSockets g ∧ Rows base g)
    (Q := fun _ g es => Rows base g ∨ (Placed base owner.toProcessId g es ∧ g.task? owner = none))
    (fun g id start count permissions kind held =>
      ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
        held.2.1 sid sock ((privconst% ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
          ProvableZdr.Gate.Proof.ChildCases.grow_socket) g id start count permissions kind sid ▸ got),
        Pub.grow held.2.2 id start count permissions kind⟩)
    (fun {c l v} held _ stage =>
      lone_group_placed lone lead0 held.1 held.2.2 held.2.1 (held.1.current.trans selected) stage)
    ⟨.refl _, sockets, rows⟩ rfl run
  obtain ⟨kernel, events⟩ := same (exit_group_exits ran)
  rw [events, kernel]
  rcases held with rows | ⟨placed, _⟩
  · exact placed_of_rows rows _ _
  · exact placed

/-! ## The handlers -/

private theorem childListed : ∀ n ∈ childReplyNumbers, n ∈ processHandlerNumbers := by
  decide

theorem handler_placed {h s w answers t r u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (current : s.external.current = some t)
    (call : KernelData.PendingSyscall s.external t) (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s t r = .next u es) :
    Placed s.external t.toProcessId u.external es := by
  by_cases group : (Engine.syscallNumber call.entry.context).toNat = 231
  · have n : Engine.syscallNumber call.entry.context = 231 := BitVec.eq_of_toNat_eq group
    obtain ⟨_, facts⟩ := mi.procs
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    have child : t ≠ Spec.Gate.pid1 := by
      rintro rfl
      obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
      have listed := registers.1.allowed
      rw [n] at listed
      exact absurd listed (by decide)
    have lone := ChildCases.loneChild inv mi found child
    have lead := facts.leaders t _ found
    rw [n] at ran
    have placed := handler_231_placed current lone lead (Rows.initial mi) mi.sockets ran
    obtain ⟨uEq, esEq, _⟩ := completeSyscall_exits (exit_group_exits ran) completed
    rw [uEq, esEq]
    exact placed
  · obtain ⟨⟨_, ready, noRestore⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
    have rows := handler_pub inv mi call pending (childListed _ (nrIn_of_mi mi call)) group ran
    exact placed_of_rows (completeSyscall_pub rows ready noRestore completed) _ _

private theorem current_childEdge {s u : KernelState} {answers es} {tid : Tid}
    (current : s.external.current = some tid) :
    (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid
      (Edge.mk s (.reply answers) u es) = true := by
  change (_ || (_ && _)) = true
  simp [current]

end ExitPub

open ExitPub in
/-- `Frame.exitProvenance.replyCurrent`, with the per-state fields as a premise. -/
theorem exit_reply_current (fields : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w ∧ MachineInv s)
    (hist : List Edge) (s : KernelState) (u : KernelState)
    (es : List Event) (reach : Reached installed hist s) (w : Cursor)
    (inv : Invariant installed hist s w) (mi : MachineInv s) (answers : List Syscalls.Answer)
    (step : Engine.step P s (Decision.reply answers) = Step.Result.next u es)
    (calls : Contracts.Attempt.PermittedCalls installed (hist ++ [(Edge.mk s (Decision.reply answers) u es)]))
    (tid : Tid) (current : s.external.current = some tid) :
    NewExitPublication (Edge.mk s (Decision.reply answers) u es) := by
  have rs : Ranged s.external := ranged_reached resumeBodies replyRanged fields reach
    (fun e mem => calls e (List.mem_append_left _ mem))
  have ru : Ranged u.external := ranged_step resumeBodies replyRanged inv mi
    (fun c call => calls _ (List.mem_append_right _ (List.mem_singleton_self _)) c call) step rs
  have placed : Placed s.external tid.toProcessId u.external es := by
    rcases reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨t, cur, branch⟩
    · rw [current] at idle; cases idle
    · obtain rfl : t = tid := Option.some.inj (cur.symm.trans current)
      rcases branch with ⟨call, r, pending, ran, completed⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
          ⟨task, r, found, phase, _, _⟩ | ⟨task, ctx, addr, r, found, phase, ran, done_⟩
      · exact handler_placed inv mi cur call pending ran completed
      · exact exit_stage_placed mi cur found phase ran done_
      · exact (ChildCases.noExecPhase mi found phase).elim
      · exact placed_of_rows (start_pub mi found phase ran done_) _ _
  intro q p st found status fresh
  have range : Contracts.Attempt.StatusRange st := by
    unfold Process.exitStatus at status
    obtain ⟨ns, leader, rfl⟩ := Option.map_eq_some_iff.mp status
    cases g : p.groupExit with
    | none => simp only [Option.getD_none]; exact ru.leader _ p ns found leader
    | some x => simp only [Option.getD_some]; exact ru.group _ p x found g
  obtain ⟨same, report⟩ := placed q.toProcessId st
    (Option.bind_eq_some_iff.mpr ⟨p, found, status⟩) fresh
  have qEq : q = tid := congrArg ProcessId.leaderTid same
  subst qEq
  refine ⟨range, ?_⟩
  rcases report with ev | ⟨idle, queued⟩
  · exact .inr ⟨ev, current_childEdge current⟩
  · exact .inl ⟨idle, queued⟩

end ProvableZdr.Gate.Proof.KfSigkill
