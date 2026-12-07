import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWindows
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentWalk

/-! # The child's status fields across the pieces of an edge (`ConditionalStep`)

`ConditionalStep L tid k u` relates two kernels of one edge: `Good L tid` is kept, a published status of
the child's group stays while the group exists, no group or task appears for the child, and an
exiting child stays exiting. It composes (`ConditionalStep.trans`), so a handler is walked one update at a time:
`Gk L tid base op` says `op` keeps `ConditionalStep L tid base`. The walk is a copy of the parent's `Rk`
walk (`ReplyCurrentWalk.lean`) with `ConditionalStep L tid base` in place of `ResumeKillStep tid base`;
the combinators have the same names. A task update must also keep the pending signals. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

theorem exiting_of_work {t : Task} {w : Task.ExitWork} (h : t.exitWork = some w) :
    t.phase = .exiting w := by
  unfold Task.exitWork at h
  split at h <;> simp_all

theorem work_of_exiting {t : Task} {w : Task.ExitWork} (h : t.phase = .exiting w) :
    t.exitWork = some w := by
  simp [Task.exitWork, h]

/-- The child's status fields between two kernels of one edge. -/
structure ConditionalStep (L : ExitConditions) (tid : Tid) (k u : KernelData) : Prop where
  good : Good L tid k → Good L tid u
  published : Good L tid k → ∀ st, (k.process? tid.toProcessId).bind Process.exitStatus = some st →
    (u.process? tid.toProcessId).isSome = true →
    (u.process? tid.toProcessId).bind Process.exitStatus = some st
  group : Good L tid k → (u.process? tid.toProcessId).isSome = true →
    (k.process? tid.toProcessId).isSome = true
  exiting : Good L tid k → ChildInExitPhase k tid → ChildInExitPhase u tid
  task : Good L tid k → (u.task? tid).isSome = true → (k.task? tid).isSome = true

namespace ConditionalStep
variable {L : ExitConditions} {tid : Tid}

theorem refl (k : KernelData) : ConditionalStep L tid k k :=
  ⟨id, fun _ _ h _ => h, fun _ => id, fun _ => id, fun _ => id⟩

theorem trans {a b c : KernelData} (ab : ConditionalStep L tid a b) (bc : ConditionalStep L tid b c) :
    ConditionalStep L tid a c :=
  ⟨fun g => bc.good (ab.good g),
    fun g st h hc => bc.published (ab.good g) st (ab.published g st h (bc.group (ab.good g) hc)) hc,
    fun g h => ab.group g (bc.group (ab.good g) h), fun g e => bc.exiting (ab.good g) (ab.exiting g e),
    fun g h => ab.task g (bc.task (ab.good g) h)⟩

/-- A step that keeps the fields from a good source is a `ConditionalStep`. -/
theorem cond {k u : KernelData} (h : Good L tid k → ConditionalStep L tid k u) : ConditionalStep L tid k u :=
  ⟨fun g => (h g).good g, fun g => (h g).published g, fun g => (h g).group g,
    fun g => (h g).exiting g, fun g => (h g).task g⟩

/-- The child's group keeps its statuses and gains only SIGKILL in its queue; its task keeps its
exit work and gains only SIGKILL. -/
theorem of_views {k u : KernelData}
    (procs : ∀ p, u.process? tid.toProcessId = some p → ∃ old, k.process? tid.toProcessId = some old ∧
      old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus ∧
      ∀ i ∈ p.sharedPending, i ∈ old.sharedPending ∨ i.number = Signal.SIGKILL)
    (tasks : ∀ t, u.task? tid = some t → ∃ old, k.task? tid = some old ∧ old.exitWork = t.exitWork ∧
      ∀ i ∈ t.pendingSignals, i ∈ old.pendingSignals ∨ i.number = Signal.SIGKILL) :
    ConditionalStep L tid k u := by
  refine ⟨fun g => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, ?_, ?_, ?_⟩
  · intro p st found ex
    obtain ⟨old, was, group, _, _⟩ := procs p found
    exact g.group old st was (group.trans ex)
  · intro p st found ex
    obtain ⟨old, was, _, leader, _⟩ := procs p found
    exact g.leader old st was (leader.trans ex)
  · intro t w found ex
    obtain ⟨old, was, work, _⟩ := tasks t found
    exact g.work old w was (work.trans ex)
  · intro t found i mem
    obtain ⟨old, was, _, pend⟩ := tasks t found
    rcases pend i mem with m | kill
    · exact g.pending old was i m
    · exact kill
  · intro p found i mem
    obtain ⟨old, was, _, _, sh⟩ := procs p found
    rcases sh i mem with m | kill
    · exact g.shared old was i m
    · exact kill
  · intro p st found ex
    obtain ⟨old, was, _, leader, _⟩ := procs p found
    have gone := g.zombie old st was (leader.trans ex)
    cases hu : u.task? tid with
    | none => rfl
    | some t =>
      obtain ⟨old', was', _⟩ := tasks t hu
      rw [gone] at was'
      cases was'
  · intro st pub present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, group, leader, _⟩ := procs p hp
    simp only [hp, was, Option.bind_some] at pub ⊢
    unfold Process.exitStatus at pub ⊢
    rw [← group, ← leader]
    exact pub
  · intro _ present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, _⟩ := procs p hp
    simp [was]
  · intro _ ex t found
    obtain ⟨old, was, work, _⟩ := tasks t found
    obtain ⟨w, ph⟩ := ex old was
    exact ⟨w, exiting_of_work (work.symm.trans (work_of_exiting ph))⟩
  · intro _ present
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, _⟩ := tasks t ht
    simp [was]

theorem tables {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    ConditionalStep L tid k u :=
  of_views (fun p hit => ⟨p, by simpa only [KernelData.process?, procs] using hit, rfl, rfl,
      fun _ m => .inl m⟩)
    (fun t hit => ⟨t, by simpa only [KernelData.task?, tasks] using hit, rfl, fun _ m => .inl m⟩)

theorem setter {k u : KernelData} (fr : SetterFrame k u) : ConditionalStep L tid k u := by
  apply of_views
  · intro p hit
    obtain ⟨old, was, sh, group, leader⟩ := fr.retained hit
    exact ⟨old, was, group, leader, fun _ m => .inl (sh ▸ m)⟩
  · intro t hit
    have same := fr.tasks tid
    rw [hit] at same
    cases hk : k.task? tid with
    | none => simp [hk] at same
    | some old =>
      have view : taskSignalView t = taskSignalView old := by simpa [hk] using same
      have work : t.exitWork = old.exitWork := congrArg (fun v => v.2.1) view
      have pend : t.pendingSignals = old.pendingSignals := congrArg (fun v => v.2.2.1) view
      exact ⟨old, rfl, work.symm, fun _ m => .inl (pend ▸ m)⟩

theorem set {k : KernelData} {q : Tid} {t : Task} (hit : k.task? q = some t) (next : Task)
    (work : next.exitWork = t.exitWork) (pend : next.pendingSignals = t.pendingSignals) :
    ConditionalStep L tid k (k.setTask q next) := by
  refine of_views (fun p found => ⟨p, found, rfl, rfl, fun _ m => .inl m⟩) ?_
  intro x found
  rw [task?_setTask] at found
  by_cases same : q = tid
  · subst same
    simp only [if_true, Option.some.injEq] at found
    subst found
    exact ⟨t, hit, work.symm, fun _ m => .inl (pend ▸ m)⟩
  · simp only [same, if_false] at found
    exact ⟨x, found, rfl, fun _ m => .inl m⟩

theorem memory {k u : KernelData} (frame : Procs.MemoryFrame k u) : ConditionalStep L tid k u := by
  cases frame <;> exact tables rfl rfl

end ConditionalStep

/-- `op` keeps `ConditionalStep L tid base`. -/
abbrev Gk (L : ExitConditions) (tid : Tid) (base : KernelData) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (ConditionalStep L tid base) op

namespace Gk
variable {L : ExitConditions} {tid : Tid} {base : KernelData}

theorem read {α : Type} {op : SysM α} (reads : Reads op) : Gk L tid base op :=
  fun h ran => reads ran ▸ h

theorem grow {k : KernelData} (h : ConditionalStep L tid base k) (id start count perm kind) :
    ConditionalStep L tid base (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact h.trans (.tables rfl rfl)

theorem memory {k u : KernelData} (h : ConditionalStep L tid base k) (frame : Procs.MemoryFrame k u) :
    ConditionalStep L tid base u :=
  h.trans (.memory frame)

theorem dispatch_when {k : KernelData} {nr raw answers cpu r handler} (old : ConditionalStep L tid base k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      ConditionalStep L tid base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ConditionalStep L tid base r.kernel :=
  (dispatch_rel (R := ConditionalStep L tid base) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.trans (.tables q.tasks q.processes)) ran).1

theorem returning {k : KernelData} {nr raw answers cpu r} (old : ConditionalStep L tid base k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      ConditionalStep L tid base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ConditionalStep L tid base r.kernel := by
  apply dispatch_when old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

theorem growing {α : Type} {op : SysM α} (body : Gk L tid base op) : Gk L tid base (growingStacks op) :=
  fun m run => Contracts.Sink.growing_stacks_preserves op (ConditionalStep L tid base) (ConditionalStep L tid base)
    (fun _ _ _ old r => body old r) (fun _ a b c d e old => grow old a b c d e) m run

theorem currentTask (f : Task → Task) (work : ∀ t, (f t).exitWork = t.exitWork)
    (pend : ∀ t, (f t).pendingSignals = t.pendingSignals) : Gk L tid base (modifyCurrentTask f) := by
  intro c last out m ran
  obtain ⟨_,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact m.trans (.set row _ (work t) (pend t))

theorem block (reason : Wait) : Gk L tid base (Syscalls.block reason) := by
  intro c last out h ran
  obtain ⟨_, _, t, e, _, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact h.trans (.set found _ (by simp only [Task.exitWork, phase]) rfl)

theorem process (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) :
    Gk L tid base (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ m ⟨⟩
  apply m.trans (.setter _)
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · subst q; cases c.kernel.process? pid <;> simp [same]
  · rfl

theorem mapped {α β : Type} (f : α → β) {a : SysM α} (h : Gk L tid base a) : Gk L tid base (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

theorem loop {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, Gk L tid base (f x a)) :
    Gk L tid base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := ConditionalStep L tid base) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := ConditionalStep L tid base) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, Gk L tid base (f i a)) :
    Gk L tid base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

/-- `wait4`'s scan (`Procs.WaitCall.scan`): unchanged, parked, or a reap of a zombie child. -/
theorem wait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    Gk L tid base ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) := by
  intro c last out prior ran
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact same ▸ prior
  | parked blockRun => exact block _ prior blockRun
  | reaped v caller pid g account _ _ _ _ copies =>
    let accounted := (c.kernel.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add account})
    have kept : ConditionalStep L tid c.kernel accounted := by
      apply ConditionalStep.of_views
      · intro p hit
        obtain ⟨old,was,sh,group,leader⟩ := wait4_retained_signals _ _ _ _ _ hit
        exact ⟨old,was,group,leader,fun _ m => .inl (sh ▸ m)⟩
      · intro t hit
        have eq := reap_task_signalView c.kernel pid tid
        have same : accounted.task? tid = (c.kernel.reapProcess pid).task? tid := rfl
        rw [same] at hit
        rw [hit] at eq
        cases hk : c.kernel.task? tid with
        | none => simp [hk] at eq
        | some old =>
          have view : taskSignalView t = taskSignalView old := by simpa [hk] using eq
          have pend : t.pendingSignals = old.pendingSignals := congrArg (fun v => v.2.2.1) view
          exact ⟨old, rfl, (congrArg (fun v => v.2.1) view).symm, fun _ m => .inl (pend ▸ m)⟩
    exact memory (prior.trans kept) copies

end Gk

/-- The structural steps of a handler walk for `Gk`. -/
macro "gk_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Gk.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Gk.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Gk.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Gk.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Gk.range _ _ _ (fun _ _ => ?_)
  | split)

namespace Gk
variable {L : ExitConditions} {tid : Tid} {base : KernelData}

theorem setTidAddress (a : BitVec 64) : Gk L tid base (SetTidAddress.execute a) := by
  have current : Gk L tid base getCurrent := by
    intro c l v m r
    obtain ⟨rfl,_⟩ := run_getCurrent r
    exact m
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact current
    | with_reducible exact currentTask _ (fun _ => rfl) (fun _ => rfl)
    | gk_walk

theorem waitCall (raw : RawArguments) : Gk L tid base (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | with_reducible exact wait .. | gk_walk

end Gk

namespace GoodStep
variable {L : Prop} {tid : Tid}

end GoodStep

namespace Gk
variable {L : Prop} {tid : Tid} {base : KernelData}

end Gk

end ProvableZdr.Gate.Proof.KfSigkill
