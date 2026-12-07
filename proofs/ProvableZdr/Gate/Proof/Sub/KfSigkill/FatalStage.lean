import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentExitGroup
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # The child's statuses through its own exit stages (`ExitStageFamily`)

The caller of an exit stage is the child (PID 1 is settled; the domain has the one child). One
stage of `Exit.advance`, the walk of `ReplyCurrentExit.lean` (copied, `ConditionalStep L tid base` in place
of `ResumeKillStep tid base`):

* cleanup: stores and futex wakes keep the fields; the next work keeps the status or takes the
  group's committed one (`ConditionalStep.thenExit`, the status good by `Good` at the source);
* release: the move to notify, then `releaseDeparted` keeps the tables;
* notify: the child's row leaves; the last task marks `groupExit.getD status` (`mark_good`), then
  the group stays, is erased or is reaped (`prepare_good`).

Events (the walks of `ReplyCurrentExitGroup.lean`, copied): cleanup keeps them, release appends no
exit, notify appends at most the exit of `finishProcess`, whose status is the one it marks; it is
published unless the group was erased or reaped there (`finish_pub`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

/-! ## Kernel steps -/

namespace ConditionalStep
variable {L : ExitConditions} {tid : Tid}

/-- A group update that keeps its statuses and its shared queue. -/
theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (group : ∀ p, (f p).groupExit = p.groupExit) (leader : ∀ p, (f p).leaderExitStatus = p.leaderExitStatus)
    (shared : ∀ p, (f p).sharedPending = p.sharedPending) : ConditionalStep L tid k (k.modifyProcess pid f) := by
  refine ConditionalStep.of_views (fun p hit => ?_) (fun t hit => ⟨t, hit, rfl, fun _ m => .inl m⟩)
  rcases process?_modifyProcess k pid _ f hit with same | ⟨g0, was, rfl⟩
  · exact ⟨p, same, rfl, rfl, fun _ m => .inl m⟩
  · exact ⟨g0, was, (group g0).symm, (leader g0).symm, fun _ m => .inl ((shared g0) ▸ m)⟩

/-- The exiting child moves to other exit work, unselected; the new status is good from a good
source. -/
theorem thenExit {base mid : KernelData} (prior : ConditionalStep L tid base mid) (w : Task.ExitWork)
    (origin : Good L tid base → ConditionalStatus L w.status) :
    ConditionalStep L tid base {mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} := by
  have taskAt : ∀ t, ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
      KernelData).task? tid = some t → ∃ x, mid.task? tid = some x ∧ t = {x with phase := .exiting w} := by
    intro t hit
    change (mid.modifyTask tid _).task? tid = some t at hit
    rw [task?_modifyTask] at hit
    simp only [ite_true] at hit
    obtain ⟨x, was, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨x, was, rfl⟩
  have taskNone : mid.task? tid = none →
      ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
        KernelData).task? tid = none := by
    intro none_
    cases hit : ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
        KernelData).task? tid with
    | none => rfl
    | some t =>
      obtain ⟨x, was, _⟩ := taskAt t hit
      rw [none_] at was
      cases was
  have procs : ({mid.modifyTask tid (fun x => {x with phase := .exiting w}) with current := none} :
      KernelData).process? tid.toProcessId = mid.process? tid.toProcessId := rfl
  apply ConditionalStep.cond
  intro gb
  have gm := prior.good gb
  refine ⟨fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ st pub pres => ?_, fun _ pres => ?_,
    fun _ _ t hit => ?_, fun _ pres => ?_⟩
  · intro p s found ex
    exact gm.group p s (procs ▸ found) ex
  · intro p s found ex
    exact gm.leader p s (procs ▸ found) ex
  · intro t w' found ex
    obtain ⟨x, _, rfl⟩ := taskAt t found
    simp only [Task.exitWork, Option.some.injEq] at ex
    subst ex
    exact origin gb
  · intro t found i mem
    obtain ⟨x, was, rfl⟩ := taskAt t found
    exact gm.pending x was i mem
  · intro p found i mem
    exact gm.shared p (procs ▸ found) i mem
  · intro p s found ex
    exact taskNone (gm.zombie p s (procs ▸ found) ex)
  · rw [procs] at pres ⊢
    exact prior.published gb st pub pres
  · rw [procs] at pres
    exact prior.group gb pres
  · obtain ⟨x, _, rfl⟩ := taskAt t hit
    exact ⟨w, rfl⟩
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp pres
    obtain ⟨x, was, _⟩ := taskAt t ht
    exact prior.task gb (by rw [was]; rfl)

end ConditionalStep

theorem wakeWaiter_good {L : ExitConditions} {tid : Tid} (k : KernelData) (q : Tid) :
    ConditionalStep L tid k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k q) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine ConditionalStep.modify k _ (fun t => ?_) (fun t => ?_)
  · split
    · rename_i ph
      simp [Task.exitWork, ph]
    · rfl
  · split <;> rfl

instance (L : ExitConditions) (tid : Tid) (base : KernelData) :
    Quiet.ExitCleanup.Operations (ConditionalStep L tid base) where
  stores old edits := old.trans (ConditionalStep.memory (Procs.MemoryFrame.of_stores edits))
  wake q old := old.trans (wakeWaiter_good _ q)

/-- The exiting child's own status is good at a good source. -/
theorem own_good {L : ExitConditions} {tid : Tid} {k : KernelData} {task : Task} {work : Task.ExitWork}
    (found : k.task? tid = some task) (phase : task.phase = .exiting work) :
    Good L tid k → ConditionalStatus L work.status :=
  fun g => g.work task work found (work_of_exiting phase)

/-- The group's committed status, or the child's own, is good at a good source. -/
theorem group_good {L : ExitConditions} {tid : Tid} {k : KernelData} {task : Task} {work : Task.ExitWork}
    (found : k.task? tid = some task) (phase : task.phase = .exiting work)
    (lead : task.process = tid.toProcessId) :
    Good L tid k → ConditionalStatus L (((k.process? task.process).bind fun x => x.groupExit).getD work.status) := by
  intro g
  cases hp : k.process? task.process with
  | none => exact own_good found phase g
  | some p =>
    have e : ((some p).bind fun x : Process => x.groupExit) = p.groupExit := rfl
    rw [e]
    cases hg : p.groupExit with
    | none => exact own_good found phase g
    | some st => exact g.group p st (by rw [← lead]; exact hp) hg

/-! ## Cleanup and release -/

private theorem cleanup_good {L : ExitConditions} {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (lead : task.process = tid.toProcessId)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ConditionalStep L tid ctx.kernel last.kernel := by
  have own := own_good (L := L) owner phase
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
    exact (ConditionalStep.memory frame).thenExit _ own
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact (ConditionalStep.refl _).thenExit _ (group_good owner phase lead)
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      have first := Quiet.ExitCleanup.cleanup (I := ConditionalStep L tid _) _ _ _ (ConditionalStep.refl _) cleaned
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact first.thenExit _ own

private theorem release_good {L : ExitConditions} {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ConditionalStep L tid ctx.kernel last.kernel := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  have own := own_good (L := L) (k := k) owner phase
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok next =>
    -- lean-x86: `releaseDeparted` returns the kernel alone (as `MTruncate.SurviveExit.release`).
    rw [released] at raw
    cases raw
    obtain ⟨tasks, groups⟩ := MaskSteps.releaseDeparted (k := VM.finishExitStage k tid work .notify)
      sockets (KernelData.releaseDepartedE_of_ok released)
    exact ((ConditionalStep.refl k).thenExit {work with stage := .notify} own).trans
      (ConditionalStep.tables tasks groups)

/-! ## Notify -/

theorem retire_good {L : ExitConditions} {tid : Tid} (k : KernelData) (q : Tid) (pid : ProcessId) :
    ConditionalStep L tid k (VM.retireExitTask k q pid) := by
  have signal : ConditionalStep L tid k (k.retireSignalTarget pid q) := by
    unfold KernelData.retireSignalTarget
    split
    · exact .refl _
    · exact ConditionalStep.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have leader (v : KernelData) : ConditionalStep L tid v (v.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split
    · exact ConditionalStep.modifyProcess _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · exact .refl _
  have erase (v : KernelData) : ConditionalStep L tid v { v with
      current := none, tasks := v.tasks.erase q
      time := { v.time with observations := v.time.observations.erase (.threadCpu q) } } := by
    refine ConditionalStep.of_views (fun p found => ⟨p, found, rfl, rfl, fun _ m => .inl m⟩) (fun t found => ?_)
    have lookup : (v.tasks.erase q)[tid]? = if compare q tid = .eq then none else v.tasks[tid]? :=
      Std.TreeMap.getElem?_erase
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup] at found
    split at found
    · cases found
    · exact ⟨t, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found, rfl,
        fun _ m => .inl m⟩
  dsimp only [VM.retireExitTask]
  split
  · exact (signal.trans (leader _)).trans (erase _)
  · exact signal.trans (erase _)

/-- The retired task's row is gone. -/
theorem retire_gone (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (VM.retireExitTask k tid pid).task? tid = none := by
  have gone (v : KernelData) : ({ v with
      current := none, tasks := v.tasks.erase tid
      time := { v.time with observations := v.time.observations.erase (.threadCpu tid) } } :
        KernelData).task? tid = none := by
    have lookup : (v.tasks.erase tid)[tid]? = if compare tid tid = .eq then none else v.tasks[tid]? :=
      Std.TreeMap.getElem?_erase
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, lookup]
    split
    · rfl
    · rename_i ne
      exact absurd (Std.ReflCmp.compare_self (cmp := compare)) ne
  dsimp only [VM.retireExitTask]
  split
  · exact gone _
  · exact gone _

theorem eraseProcess_good {L : ExitConditions} {tid : Tid} (k : KernelData) (pid : ProcessId) :
    ConditionalStep L tid k {k with processes := k.processes.erase pid} := by
  refine ConditionalStep.of_views (fun p found => ⟨p, ?_, rfl, rfl, fun _ m => .inl m⟩)
    (fun t found => ⟨t, found, rfl, fun _ m => .inl m⟩)
  have look : ({k with processes := k.processes.erase pid} : KernelData).process? tid.toProcessId =
      if compare pid tid.toProcessId = .eq then none else k.process? tid.toProcessId := by
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  rw [look] at found
  split at found
  · cases found
  · exact found

theorem reap_good {L : ExitConditions} {tid : Tid} (k : KernelData) (pid : ProcessId) :
    ConditionalStep L tid k (k.reapProcess pid) := by
  refine ConditionalStep.of_views (fun p hit => ⟨p, ?_, rfl, rfl, fun _ m => .inl m⟩) (fun t hit => ?_)
  · have look : (k.reapProcess pid).process? tid.toProcessId =
        if compare pid tid.toProcessId = .eq then none else k.process? tid.toProcessId := by
      simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_erase]
    rw [look] at hit
    split at hit
    · cases hit
    · exact hit
  · have eq := reap_task_signalView k pid tid
    rw [hit] at eq
    cases hk : k.task? tid with
    | none => simp [hk] at eq
    | some old =>
      have view : taskSignalView t = taskSignalView old := by simpa [hk] using eq
      have pend : t.pendingSignals = old.pendingSignals := congrArg (fun v => v.2.2.1) view
      exact ⟨old, rfl, (congrArg (fun v => v.2.1) view).symm, fun _ m => .inl (pend ▸ m)⟩

/-- `do_notify_parent`: unchanged, erased or reaped. -/
theorem prepare_good {L : ExitConditions} {tid : Tid} {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : ConditionalStep L tid k u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .refl _
        | exact eraseProcess_good _ _
        | (split <;> first | exact .refl _ | exact reap_good _ _))
    | split at ran

/-- `do_notify_parent` keeps the kernel or removes the group. -/
theorem prepare_cases {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : u = k ∨ u.process? pid = none := by
  have erased : ({k with processes := k.processes.erase pid} : KernelData).process? pid = none := by
    simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase_self]
  have reaped : (k.reapProcess pid).process? pid = none := by
    simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase_self]
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .inl rfl
        | exact .inr erased
        | (split <;> first | exact .inl rfl | exact .inr reaped))
    | split at ran

/-- Marking a group's exit with statuses good from a good source, once the child's task is gone
(while it was present at the source). -/
theorem mark_good {L : ExitConditions} {tid : Tid} {base k : KernelData} {pid : ProcessId} {st nt : ExitStatus}
    (prior : ConditionalStep L tid base k) (gone : k.task? tid = none)
    (present : (base.task? tid).isSome = true)
    (stG : Good L tid base → ConditionalStatus L st) (ntG : Good L tid base → ConditionalStatus L nt) :
    ConditionalStep L tid base
      (k.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nt}) := by
  have look := Procs.process?_modifyProcess k pid tid.toProcessId
    (fun p => {p with groupExit := some st, leaderExitStatus := some nt})
  have taskSame : (k.modifyProcess pid
      (fun p => {p with groupExit := some st, leaderExitStatus := some nt})).task? tid = k.task? tid := rfl
  have back : ∀ p, (k.modifyProcess pid
      (fun p => {p with groupExit := some st, leaderExitStatus := some nt})).process? tid.toProcessId =
        some p → ∃ old, k.process? tid.toProcessId = some old ∧ old.sharedPending = p.sharedPending ∧
          ((p.groupExit = some st ∧ p.leaderExitStatus = some nt) ∨
            (p.groupExit = old.groupExit ∧ p.leaderExitStatus = old.leaderExitStatus)) := by
    intro p hit
    rw [look] at hit
    split at hit
    · rename_i eq
      subst eq
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨old, was, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨p, hit, rfl, .inr ⟨rfl, rfl⟩⟩
  apply ConditionalStep.cond
  intro gb
  have gk := prior.good gb
  refine ⟨fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ st0 pub _ => ?_, fun _ pres => ?_,
    fun _ _ t hit => ?_, fun _ pres => ?_⟩
  · intro p s found ex
    obtain ⟨old, was, _, h | ⟨g, _⟩⟩ := back p found
    · rw [h.1] at ex
      cases ex
      exact stG gb
    · exact gk.group old s was (g ▸ ex)
  · intro p s found ex
    obtain ⟨old, was, _, h | ⟨_, l⟩⟩ := back p found
    · rw [h.2] at ex
      cases ex
      exact ntG gb
    · exact gk.leader old s was (l ▸ ex)
  · intro t w found
    rw [taskSame, gone] at found
    cases found
  · intro t found
    rw [taskSame, gone] at found
    cases found
  · intro p found i mem
    obtain ⟨old, was, sh, _⟩ := back p found
    exact gk.shared old was i (sh ▸ mem)
  · intro p s found ex
    rw [taskSame]
    exact gone
  · exfalso
    cases hp : base.process? tid.toProcessId with
    | none => rw [hp] at pub; cases pub
    | some p =>
      rw [hp] at pub
      simp only [Option.bind_some, Process.exitStatus] at pub
      obtain ⟨l, hl, _⟩ := Option.map_eq_some_iff.mp pub
      rw [gb.zombie p l hp hl] at present
      cases present
  · apply prior.group gb
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp pres
    obtain ⟨old, was, _⟩ := back p hp
    rw [was]
    rfl
  · rw [taskSame, gone] at hit
    cases hit
  · rw [taskSame, gone] at pres
    cases pres

/-- Publishing a group's exit: `mark_good`, then `do_notify_parent`. -/
theorem finish_good {L : ExitConditions} {tid : Tid} {base k u : KernelData} {pid : ProcessId}
    {st nt : ExitStatus} {es : List Event} (prior : ConditionalStep L tid base k) (gone : k.task? tid = none)
    (present : (base.task? tid).isSome = true) (ran : k.finishProcess pid st nt = .ok (u, es))
    (stG : Good L tid base → ConditionalStatus L st) (ntG : Good L tid base → ConditionalStatus L nt) :
    ConditionalStep L tid base u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  let marked := k.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nt}
  have mark : ConditionalStep L tid base marked := mark_good prior gone present stG ntG
  cases prepared : marked.prepareParentNotification pid with
  | error e => rw [prepared] at ran; cases ran
  | ok pair =>
    rw [prepared] at ran
    obtain ⟨s', queue⟩ := pair
    have prep : ConditionalStep L tid marked s' := prepare_good prepared
    rw [show ∀ (x : KernelData × Bool) (g : KernelData × Bool → Except String (KernelData × List Event)),
      (Except.ok x >>= g) = g x from fun _ _ => rfl] at ran
    dsimp only at ran
    split at ran
    · cases ran
      exact (mark.trans prep).trans (ConditionalStep.tables rfl rfl)
    · cases ran
      exact mark.trans prep

/-- An exit reported by `finishProcess` is published unless the group is gone. -/
theorem finish_pub {s u : KernelData} {pid : ProcessId} {st nt : ExitStatus} {es : List Event}
    (ran : s.finishProcess pid st nt = .ok (u, es)) (emitted : es ≠ []) :
    (u.process? pid).isSome = true → (u.process? pid).bind Process.exitStatus = some st := by
  intro pres
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  let marked := s.modifyProcess pid fun p => {p with groupExit := some st, leaderExitStatus := some nt}
  cases prepared : marked.prepareParentNotification pid with
  | error e => rw [prepared] at ran; cases ran
  | ok pair =>
    rw [prepared] at ran
    obtain ⟨s', queue⟩ := pair
    rw [show ∀ (x : KernelData × Bool) (g : KernelData × Bool → Except String (KernelData × List Event)),
      (Except.ok x >>= g) = g x from fun _ _ => rfl] at ran
    dsimp only at ran
    split at ran
    · cases ran
      exact (emitted rfl).elim
    · cases ran
      rcases prepare_cases prepared with same | none_
      · subst same
        have look := Procs.process?_modifyProcess s pid pid
          (fun p => {p with groupExit := some st, leaderExitStatus := some nt})
        simp only [if_true] at look
        change (marked.process? pid).isSome = true at pres
        change (marked.process? pid).bind Process.exitStatus = some st
        rw [look] at pres ⊢
        cases hp : s.process? pid with
        | none => rw [hp] at pres; cases pres
        | some p => simp [Process.exitStatus]
      · rw [none_] at pres
        cases pres

/-! ## Events -/

namespace StageEv

local macro "ev_step" : tactic => `(tactic| first
  | apply keepPure
  | apply keepThrow
  | apply keepGet
  | apply keepAnswer
  | (apply keepModify; intro; rfl)
  | (refine keepBind ?_ (fun _ => ?_))
  | (dsimp only)
  | split)

private theorem keepSetKernel (k : KernelData) : KeepsEvents (setKernel k) := by
  unfold setKernel; apply keepModify; intro; rfl

private theorem keepModifyKernel (f : KernelData → KernelData) : KeepsEvents (modifyKernel f) := by
  unfold modifyKernel
  exact keepBind keepGet (fun _ => keepSetKernel _)

private theorem keepWrite32 (a : BitVec 64) (v : BitVec 32) : KeepsEvents (writeUser32 a v) := by
  unfold writeUser32; unfold_writeUserScalar; unfold readSucceedsOr Syscalls.failStore
  repeat' first | with_reducible apply keepAccess | with_reducible apply keepSetKernel | with_reducible apply keepModifyKernel | ev_step

private theorem keepCheck (k : KernelData) (pid : ProcessId) :
    KeepsEvents ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) k pid) := by
  rw [Files.check_init_exit_eq]
  unfold liftRequire
  split <;> ev_step

private theorem liftM_ctx {α : Type} {x : Except String α} {ctx last : Context} {v : α}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .ok (v, last)) : last = ctx := by
  cases x with
  | error err => cases ran
  | ok a => cases ran; rfl

/-- Copy of `RcExitGroup.cleanup_ev`. -/
theorem cleanup {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    last.events = ctx.events := by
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
    have same := keepWrite32 _ _ copied
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact same
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      rfl
    · obtain ⟨_, mid, cleaned, raw⟩ := run_bind_ok raw
      have same := RcExitGroup.keepCleanup _ _ _ cleaned
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact same

/-- Copy of `RcExitGroup.release_ev`. -/
theorem release {ctx last : Context} {v : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    ∃ more, last.events = ctx.events ++ more ∧ NoExits more := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error reason => rw [released] at raw; contradiction
  | ok next =>
    -- lean-x86: the release installs `next` with `setReleased`, emitting `releaseOutputs`.
    rw [released] at raw
    dsimp only at raw
    rw [Syscalls.setReleased_run] at raw
    first
      | cases raw
      | (simp only [Except.map] at raw; cases raw)
    exact ⟨KernelData.releaseOutputs k next, rfl, RcExitGroup.release_outputs_noExit _ _⟩

end StageEv

/-! ## One stage -/

/-- One exit stage of the child from `ctx`: its fields, and an exit it reports has a status good from a
good start, published unless the group is gone. -/
def StageOk (L : ExitConditions) (tid : Tid) (ctx last : Context) : Prop :=
  ConditionalStep L tid ctx.kernel last.kernel ∧ ∃ es, last.events = ctx.events ++ es ∧
    ∀ st, Event.exit tid.toProcessId st ∈ es → (Good L tid ctx.kernel → ConditionalStatus L st) ∧
      ((last.kernel.process? tid.toProcessId).isSome = true →
        (last.kernel.process? tid.toProcessId).bind Process.exitStatus = some st)

private theorem notify_ok {L : ExitConditions} {ctx last : Context} {out : Outcome} {work : Task.ExitWork}
    {clear : Option Bool} {tid : Tid} {task : Task}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (lead : task.process = tid.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some tid)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    StageOk L tid ctx last := by
  have own := own_good (L := L) found phase
  have present : (ctx.kernel.task? tid).isSome = true := by rw [found]; rfl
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
  have retire : ConditionalStep L tid ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) :=
    retire_good ctx.kernel tid task.process
  have gone := retire_gone ctx.kernel tid task.process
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
    exact ⟨retire, [], (List.append_nil _).symm, fun _ mem => by cases mem⟩
  · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    have same4 := StageEv.keepCheck _ _ checked
    split at more
    · rename_i grp hgrp
      obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      have same5 := StageEv.liftM_ctx finished
      subst same5
      have waitG : Good L tid ctx.kernel → ConditionalStatus L (grp.groupExit.getD work.status) := by
        intro gb
        cases g : grp.groupExit with
        | none => exact own gb
        | some x => exact (retire.good gb).group grp x (by rw [← lead]; exact hgrp) g
      refine ⟨finish_good retire gone present done waitG
        (fun gb => by split <;> first | exact own gb | exact waitG gb), events, ?_, ?_⟩
      · exact congrArg (· ++ events) same4
      · intro st mem
        have eqSt := RcExitGroup.finish_events done _ st mem
        subst eqSt
        refine ⟨waitG, ?_⟩
        rw [← lead]
        exact finish_pub done (List.ne_nil_of_mem mem)
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- One exit stage of the selected child. -/
theorem advance_ok {L : ExitConditions} {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool}
    {out : Outcome} {t : Tid} {task : Task} (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some t) (found : ctx.kernel.task? t = some task)
    (phase : task.phase = .exiting work) (lead : task.process = t.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, ctx.kernel.process? pid = some g → g.parentThread ≠ some t)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) : StageOk L t ctx last := by
  cases st : work.stage with
  | cleanup =>
    refine ⟨cleanup_good current found phase lead st ran, [], ?_, fun _ mem => by cases mem⟩
    rw [StageEv.cleanup current found st ran, List.append_nil]
  | release =>
    obtain ⟨more, eq, quiet⟩ := StageEv.release current found st ran
    exact ⟨release_good sockets current found phase st ran, more, eq,
      fun st' mem => absurd mem (quiet _ st')⟩
  | notify => exact notify_ok current found phase lead group parents st ran

/-! ## The exiting reply -/

/-- Stack-growth retries over a kernel invariant and an events invariant (a copy of
`RcExitGroup.retry_ctx`). -/
private theorem retry_ctx {α : Type} {P : KernelData → Prop} {E : List Event → Prop}
    {Q : KernelData → List Event → Prop} {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → E ctx.events → body.run ctx = .ok (v, last) →
      Q last.kernel last.events)
    {ctx last : Context} {v : α} (holds : P ctx.kernel) (old : E ctx.events)
    (ran : (growingStacks body).run ctx = .ok (v, last)) : Q last.kernel last.events := by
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

/-- An accepted `runOutcome` with its events (`runOutcome_ok`). -/
theorem runOutcome_events {k : KernelData} {answers cpu r} {body : SysM Outcome}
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

/-- The exiting reply of the child: one stage under stack growth. -/
theorem exiting_reply_good {L : ExitConditions} {k : KernelData} {answers : List Answer} {cpu : CpuInfo}
    {r : Result} {work : Task.ExitWork} {t : Tid} {task : Task} (sockets : OnlyVsockSockets k)
    (current : k.current = some t) (found : k.task? t = some task)
    (phase : task.phase = .exiting work) (lead : task.process = t.toProcessId)
    (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, k.process? pid = some g → g.parentThread ≠ some t)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    ConditionalStep L t k r.kernel ∧
    (∀ st, Event.exit t.toProcessId st ∈ r.events → (Good L t k → ConditionalStatus L st) ∧
      ((r.kernel.process? t.toProcessId).isSome = true →
        (r.kernel.process? t.toProcessId).bind Process.exitStatus = some st)) := by
  obtain ⟨last, body, kEq, eEq⟩ := runOutcome_events ran
  rw [kEq, eEq]
  unfold Syscalls.advanceExit at body
  exact retry_ctx
    (P := fun u => u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.current = k.current ∧
      u.sockets = k.sockets)
    (E := fun es => es = [])
    (Q := fun u es => ConditionalStep L t k u ∧
      (∀ st, Event.exit t.toProcessId st ∈ es → (Good L t k → ConditionalStatus L st) ∧
        ((u.process? t.toProcessId).isSome = true →
          (u.process? t.toProcessId).bind Process.exitStatus = some st)))
    (fun _ _ _ _ _ _ old => by unfold StackGrowth.grow; split <;> exact old)
    (fun {c l v} same none_ run => by
      have entry : ConditionalStep L t k c.kernel := ConditionalStep.tables same.1 same.2.1
      obtain ⟨step, es, evs, rep⟩ := advance_ok (L := L) (fun id sock got => sockets id sock (by
          simpa only [KernelData.socket?, same.2.2.2] using got))
        (same.2.2.1.trans current) (by simpa only [KernelData.task?, same.1] using found) phase lead
        group (fun pid g got => parents pid g (by simpa only [KernelData.process?, same.2.1] using got))
        run
      refine ⟨entry.trans step, fun st mem => ?_⟩
      rw [evs, none_, List.nil_append] at mem
      obtain ⟨gs, pub⟩ := rep st mem
      exact ⟨fun g => gs (entry.good g), pub⟩)
    ⟨rfl, rfl, rfl, rfl⟩ rfl body

/-- The exit-stage family: the caller is the child (PID 1 is settled; the domain has the one
child), which leads its group outside namespace init, and every group's parent is PID 1 or none. -/
theorem exitStageFamily_when {voluntary} : ExitStageFamily voluntary := by
  intro h s w answers t task work tid L r inv src other gate dom current found phase ran
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  have exitW : task.exitWork = some work := by simp [Task.exitWork, phase]
  obtain rfl : t = tid := by
    rcases dom.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Option.isSome_of_eq_some found)) with one | child
    · subst one
      have idle := (mi.pid1.settled task found).idle
      rw [exitW] at idle
      cases idle
    · exact Option.some.inj child
  have outside : t.toProcessId ≠ .namespaceInit := fun eq => other (congrArg ProcessId.leaderTid eq)
  have lead : task.process = t.toProcessId := facts.leaders t task found
  have parents : ∀ pid g, s.external.process? pid = some g → g.parentThread ≠ some t := by
    intro pid g got same
    by_cases init : pid = .namespaceInit
    · subst init
      rw [facts.initParent g got] at same
      cases same
    · rw [facts.parents pid g got init] at same
      apply outside
      rw [← Option.some.inj same]
      rfl
  obtain ⟨step, rep⟩ := exiting_reply_good (L := ⟨L, voluntary⟩) mi.sockets current found phase lead
    (lead ▸ outside) parents ran
  exact ⟨step, fun st mem => ⟨rfl, rep st mem⟩⟩

theorem exitStageFamily : ExitStageFamily := exitStageFamily_when

namespace GoodStep
variable {L : Prop} {tid : Tid}

end GoodStep

end ProvableZdr.Gate.Proof.KfSigkill
