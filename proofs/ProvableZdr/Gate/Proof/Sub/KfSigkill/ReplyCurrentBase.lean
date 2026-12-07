import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReady
import ProvableZdr.Gate.Proof.Machine.Fields.MasksRows

/-! # The child's kill fields across a reply: the base

`ResumeKillStep` (from `ResumeKill`) carried across the pieces of a reply edge with a current task.

* `transition_of_killStep_gen`: `transition_of_killStep` for an edge that may be PID 1's `kill` of a
  child that is not alive, and that may emit an exit event of the child's group that is not a SIGKILL
  death (an `exit_group` of the child run to its notify stage inline).
* `KillReady tid o k`: a SIGKILL queued on the delivering task `o`, or on the child's group, while the
  group has no committed exit, means the child is already dying. The main proof's `MaskSteps.Rows`
  (`queue`) supplies it while `o` runs in its own group with no exit work.
* `staged_gen`: a copy of `ResumeKillStep.staged` (`ResumeKill`), with the SIGKILL case allowed when the child
  is already dying (`KillReady`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

set_option quotPrecheck false
local notation "KillCallR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "ExitsR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits
local notation "AliveR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
local notation "DyingR" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill

/-! ## The transition from kept fields -/

/-- While the child is alive at `k`, no exit event of its group in `es` reports a SIGKILL death. -/
def NoKillExit (tid : Tid) (k : KernelData) (es : List Event) : Prop :=
  aliveK tid k = true → ∀ st, Event.exit tid.toProcessId st ∈ es → killedSig st = false

theorem NoKillExit.of_noExits {tid : Tid} {k : KernelData} {es : List Event} (h : NoExits es) :
    NoKillExit tid k es :=
  fun _ st mem => absurd mem (h _ st)

theorem NoKillExit.of_eq {tid : Tid} {k : KernelData} {xs ys : List Event} (a : NoKillExit tid k xs)
    (eq : ys = xs) : NoKillExit tid k ys := eq ▸ a

/-- Kept kill fields give the child's transition when no observed kill meets a live child and no
exit event of a live child's group is a SIGKILL death. -/
theorem transition_of_killStep_gen {s u : KernelState} {d es} {tid : Tid} {p : Process}
    (present : u.external.process? tid.toProcessId = some p)
    (kill : ResumeKillStep tid s.external u.external)
    (noCall : KillCallR tid ⟨s,d,u,es⟩ = true → aliveK tid s.external = false)
    (noExit : NoKillExit tid s.external es) :
    ChildKillTransition tid ⟨s,d,u,es⟩ := by
  refine ⟨fun after => ?_, ?_, ?_, ?_⟩
  · have was : aliveK tid s.external = true := kill.alive after
    refine ⟨was, ?_⟩
    cases h : KillCallR tid ⟨s,d,u,es⟩ with
    | false => rfl
    | true => rw [noCall h] at was; cases was
  · intro after before
    have back : DyingR tid s = true := kill.dying after
    have was : DyingR tid s = false := before
    rw [was] at back
    cases back
  · intro delivery
    change (AliveR tid s && (DyingR tid u || (ExitsR tid ⟨s,d,u,es⟩).any (fun
      | .killed sig _ => sig == Signal.SIGKILL
      | _ => false))) = true at delivery
    simp only [Bool.and_eq_true, Bool.or_eq_true] at delivery
    obtain ⟨live, dying | exits⟩ := delivery
    · have hfalse : DyingR tid s = false :=
        (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.live_not_dying) live
      have back : DyingR tid s = true := kill.dying dying
      rw [hfalse] at back
      cases back
    · exfalso
      obtain ⟨st, mem, killed⟩ := List.any_eq_true.mp exits
      obtain ⟨ev, seen, sel⟩ := List.mem_filterMap.mp mem
      cases ev with
      | exit q st' =>
        by_cases same : q = tid.toProcessId
        · subst same
          simp only [beq_self_eq_true, ite_true, Option.some.injEq] at sel
          subst sel
          have clean := noExit live st' seen
          change killedSig st' = true at killed
          rw [clean] at killed
          cases killed
        · simp [same] at sel
      | _ => simp at sel
  · intro core commitment
    exact kill.persists core commitment (by rw [present]; rfl)

/-! ## Queued SIGKILL means dying -/

/-- A SIGKILL queued on the task `o` while it runs in the child's group, or on the child's group,
with no committed group exit, means the child is already dying. -/
def KillReady (tid o : Tid) (k : KernelData) : Prop :=
  ∀ t p, k.task? o = some t → t.process = tid.toProcessId → k.process? tid.toProcessId = some p →
    p.groupExit = none → ∀ i : Signal.Info, i ∈ t.pendingSignals ∨ i ∈ p.sharedPending →
    i.number = Signal.SIGKILL → dyingK tid k = true

/-- The child's task lives in the child's group. -/
def LeaderT (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → t.process = tid.toProcessId

/-- `MaskSteps.Rows` (its `queue` row) gives `KillReady` for a task in its own group with no exit work. -/
theorem KillReady.of_rows {tid o : Tid} {k : KernelData} (rows : MaskSteps.Rows k)
    (own : ∀ t, k.task? o = some t → t.process = o.toProcessId ∧ t.exitWork = none) :
    KillReady tid o k := by
  intro t p ht member hp fresh i queued num
  obtain ⟨lead, work⟩ := own t ht
  have same : o.toProcessId = tid.toProcessId := lead.symm.trans member
  have q := rows.queue o t p ht (same ▸ hp) work fresh i queued num
  unfold dyingK
  cases hs : p.exitStatus with
  | none => rw [hs] at q; cases q
  | some st =>
    rw [hs] at q
    have k1 : killedSig st = true := q
    simp [hp, hs, k1]

/-! ## The dequeue step -/

/-- `dequeueSignal` keeps every task's group and exit work and every group's exit fields; the queues
of the delivering task and of its group only lose entries. -/
theorem dequeue_views {k : KernelData} {o : Tid} {task : Task} (found : k.task? o = some task)
    (info : Signal.Info) :
    (∀ pid p', (dequeueSignal k o task info).process? pid = some p' → ∃ p, k.process? pid = some p ∧
      p.groupExit = p'.groupExit ∧ p.leaderExitStatus = p'.leaderExitStatus ∧
      ∀ i ∈ p'.sharedPending, i ∈ p.sharedPending) ∧
    (∀ q, ((dequeueSignal k o task info).task? q).map (fun t => (t.process, t.exitWork)) =
      (k.task? q).map (fun t => (t.process, t.exitWork))) ∧
    (∀ t', (dequeueSignal k o task info).task? o = some t' → ∀ i ∈ t'.pendingSignals, i ∈ task.pendingSignals) := by
  have mp : ∀ (pid : ProcessId) (g : Process → Process) q, (k.modifyProcess pid g).task? q = k.task? q :=
    fun _ _ _ => rfl
  unfold dequeueSignal
  split
  · refine ⟨fun pid p' hit => ⟨p', hit, rfl, rfl, fun _ m => m⟩, fun q => ?_, fun t' hit i mem => ?_⟩
    · change ((KernelData.modifyTask _ o _).task? q).map _ = _
      simp only [task?_modifyTask, task?_setTask]
      by_cases same : o = q
      · subst same; simp [found, Task.exitWork]
      · simp [same]
    · change (KernelData.modifyTask _ o _).task? o = _ at hit
      rw [task?_modifyTask, task?_setTask] at hit
      simp only [ite_true, Option.map_some, Option.some.injEq] at hit
      subst hit
      exact List.mem_of_mem_erase mem
  · refine ⟨fun pid p' hit => ?_, fun q => ?_, fun t' hit i mem => ?_⟩
    · change (KernelData.modifyProcess _ _ _).process? pid = _ at hit
      rw [SigStep.process?_modifyProcess'] at hit
      split at hit
      · rename_i eq
        subst eq
        obtain ⟨p, was, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨p, was, rfl, rfl, fun _ m => List.mem_of_mem_erase m⟩
      · exact ⟨p', hit, rfl, rfl, fun _ m => m⟩
    · change ((KernelData.modifyTask _ o _).task? q).map _ = _
      simp only [task?_modifyTask, mp]
      by_cases same : o = q
      · subst same
        simp [found, Task.exitWork]
      · simp only [same, ite_false]
    · change (KernelData.modifyTask _ o _).task? o = _ at hit
      simp only [task?_modifyTask, mp, ite_true, found, Option.map_some, Option.some.injEq] at hit
      subst hit
      exact mem

theorem dequeue_kill {tid o : Tid} {k : KernelData} {task : Task} (found : k.task? o = some task)
    (info : Signal.Info) : ResumeKillStep tid k (dequeueSignal k o task info) := by
  obtain ⟨procs, tasks, _⟩ := dequeue_views found info
  refine ResumeKillStep.of_views (fun p hit => ?_) (tasks tid)
  obtain ⟨old, was, g, l, _⟩ := procs _ p hit
  exact ⟨old, was, g, l⟩

theorem dequeue_dying {tid o : Tid} {s : KernelState} {task : Task} (found : s.external.task? o = some task)
    (info : Signal.Info) : dyingK tid (dequeueSignal s.external o task info) = dyingK tid s.external :=
  dequeue_dying_preserved s o tid task info found

theorem dequeue_ready {tid o : Tid} {k : KernelData} {task : Task} (found : k.task? o = some task)
    (info : Signal.Info) (ready : KillReady tid o k) : KillReady tid o (dequeueSignal k o task info) := by
  obtain ⟨procs, tasks, pend⟩ := dequeue_views found info
  intro t p ht member hp fresh i queued num
  rw [dequeue_dying (s := {(default : KernelState) with external := k}) found info]
  obtain ⟨old, was, g, _, sh⟩ := procs _ p hp
  have row := tasks o
  rw [ht, found] at row
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at row
  refine ready task old found (row.1 ▸ member) was (g ▸ fresh) i ?_ num
  rcases queued with a | b
  · exact .inl (pend t ht i a)
  · exact .inr (sh i b)

theorem dequeue_leader {tid o : Tid} {k : KernelData} {task : Task} (found : k.task? o = some task)
    (info : Signal.Info) (lead : LeaderT tid k) : LeaderT tid (dequeueSignal k o task info) := by
  intro t hit
  have row := (dequeue_views found info).2.1 tid
  rw [hit] at row
  cases hk : k.task? tid with
  | none => simp [hk] at row
  | some old =>
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at row
    rw [row.1]
    exact lead old hk

/-! ## A staged group exit -/

/-- Copy of `ResumeKillStep.staged` (`ResumeKill`): staging a group exit. A SIGKILL status is allowed when
the child is already dying while its group has no committed exit. -/
theorem staged_gen {tid : Tid} {k : KernelData} {pid : ProcessId} {proc : Process} {status : ExitStatus}
    (found : k.process? pid = some proc)
    (kready : pid = tid.toProcessId → proc.groupExit = none → killedSig status = true → dyingK tid k = true)
    (leader : ∀ t, k.task? tid = some t → t.process = tid.toProcessId) :
    ResumeKillStep tid k (startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  have frame := ScheduleRows.group_exit k pid proc status (k.threadsInOrder pid)
  have rowTask := frame.tasks tid
  have rowGroup := frame.groups tid.toProcessId
  have origin : ∀ work, ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind
      Task.exitWork = some work → (k.task? tid).bind Task.exitWork = some work ∨
        work.status = proc.groupExit.getD status :=
    fun _ seen => startGroupExit_work_origin k pid proc status _ tid seen
  have commits := startGroupExit_commits k found status (k.threadsInOrder pid)
  have other : compare pid tid.toProcessId ≠ .eq →
      (startGroupExitMembers k pid proc status (k.threadsInOrder pid)).process? tid.toProcessId =
        k.process? tid.toProcessId :=
    fun ne => (startGroupExit_other k pid tid.toProcessId proc status ne).1
  have notMember : compare pid tid.toProcessId ≠ .eq → ∀ x ∈ k.threadsInOrder pid, x.1 ≠ tid := by
    intro ne x mem eq
    obtain ⟨hit, proc'⟩ := InitSame.threadsInOrder_mem mem
    rw [eq] at hit
    have := leader _ hit
    rw [proc'] at this
    exact ne (by rw [this]; exact Std.ReflCmp.compare_self)
  have workOther : compare pid tid.toProcessId ≠ .eq →
      ((startGroupExitMembers k pid proc status (k.threadsInOrder pid)).task? tid).bind Task.exitWork =
        (k.task? tid).bind Task.exitWork :=
    fun ne => ResumeKillStep.staged_work_other (notMember ne)
  generalize startGroupExitMembers k pid proc status (k.threadsInOrder pid) = u at *
  have taskBack : ∀ t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧ old.process = t.process := by
    intro t hit
    rw [hit] at rowTask
    cases hk : k.task? tid with
    | none => simp [hk] at rowTask
    | some old =>
      simp only [hk, Option.map_some, Option.some.injEq, ScheduleRows.taskRow, Prod.mk.injEq] at rowTask
      exact ⟨old, rfl, rowTask.1.symm⟩
  have presentBack : (u.process? tid.toProcessId).isSome → (k.process? tid.toProcessId).isSome := by
    intro present
    cases hu : u.process? tid.toProcessId with
    | none => simp [hu] at present
    | some p => rw [hu] at rowGroup; cases hk : k.process? tid.toProcessId <;> simp_all
  by_cases same : compare pid tid.toProcessId = .eq
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare same
    refine ⟨presentBack, taskBack, ?_, ?_, ?_⟩
    · intro alive
      unfold aliveK at alive
      cases hu : u.process? tid.toProcessId with
      | none => simp [hu] at alive
      | some p =>
        have g : p.groupExit = some (proc.groupExit.getD status) := by simpa [hu] using commits
        simp [hu, g] at alive
    · intro dying
      by_cases kill0 : killedSig (proc.groupExit.getD status) = true
      · cases g0 : proc.groupExit with
        | none =>
          have ks : killedSig status = true := by simpa [g0] using kill0
          exact kready rfl g0 ks
        | some st0 =>
          have k0 : killedSig st0 = true := by simpa [g0] using kill0
          unfold dyingK
          simp [found, g0, k0]
      · have clean : killedSig (proc.groupExit.getD status) = false := by simpa using kill0
        unfold dyingK at dying
        rcases Bool.or_eq_true_iff.mp dying with procPart | taskPart
        · exfalso
          cases hu : u.process? tid.toProcessId with
          | none => simp [hu] at procPart
          | some p =>
            have g : p.groupExit = some (proc.groupExit.getD status) := by simpa [hu] using commits
            rw [hu] at procPart
            cases pub : p.leaderExitStatus <;> simp [Process.exitStatus, g, pub, clean] at procPart
        · cases hu : u.task? tid with
          | none => simp [hu] at taskPart
          | some t =>
            cases w : t.exitWork with
            | none => simp [hu, w] at taskPart
            | some work =>
              have kw : killedSig work.status = true := by simpa [hu, w] using taskPart
              rcases origin work (by simp [hu, w]) with old | new
              · cases prev : k.task? tid with
                | none => simp [prev] at old
                | some t0 =>
                  have w0 : t0.exitWork = some work := by simpa [prev] using old
                  unfold dyingK
                  simp [prev, w0, kw]
              · rw [new, clean] at kw; contradiction
    · intro core group present
      rw [found] at group
      have g0 : proc.groupExit = some (.killed Signal.SIGKILL core) := by simpa using group
      rw [commits, g0]; rfl
  · have procs := other same
    have work := workOther same
    refine ResumeKillStep.of_views (fun p hit => ⟨p, procs ▸ hit, rfl, rfl⟩) ?_
    cases hu : u.task? tid with
    | none =>
      have hk : k.task? tid = none := by
        rw [hu] at rowTask
        cases hk : k.task? tid <;> simp_all
      simp [hk]
    | some t =>
      obtain ⟨old, hk, proc0⟩ := taskBack t hu
      rw [hu, hk] at work
      simp only [Option.bind_some] at work
      simp [hk, proc0, work]

end ProvableZdr.Gate.Proof.KfSigkill
