import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentBase

/-! # Walking handler bodies with `ResumeKillStep`

`Rk tid base op`: the action `op` keeps `ResumeKillStep tid base`. Copy of `PubWalk.lean` (the
parent's `Pub` walk for `Frame.Publication.Rows`) with `ResumeKillStep tid base` in place of
`Rows base`; the combinators have the same names. A task update must also keep the exit work. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- `op` keeps `ResumeKillStep tid base`. -/
abbrev Rk (tid : Tid) (base : KernelData) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (ResumeKillStep tid base) op

namespace Rk
variable {tid : Tid} {base : KernelData}

theorem read {α : Type} {op : SysM α} (reads : Reads op) : Rk tid base op :=
  fun h ran => reads ran ▸ h

theorem grow {k : KernelData} (h : ResumeKillStep tid base k) (id start count perm kind) :
    ResumeKillStep tid base (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact h.trans (.tables rfl rfl)

theorem memory {k u : KernelData} (h : ResumeKillStep tid base k) (frame : Procs.MemoryFrame k u) :
    ResumeKillStep tid base u := by
  cases frame <;> exact h.trans (.tables rfl rfl)

theorem dispatch {k : KernelData} {nr raw answers cpu r handler} (old : ResumeKillStep tid base k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      ResumeKillStep tid base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel :=
  (dispatch_rel (R := ResumeKillStep tid base) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.trans (.tables q.tasks q.processes)) ran).1

theorem returning {k : KernelData} {nr raw answers cpu r} (old : ResumeKillStep tid base k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      ResumeKillStep tid base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

theorem growing {α : Type} {op : SysM α} (body : Rk tid base op) : Rk tid base (growingStacks op) :=
  fun m run => Contracts.Sink.growing_stacks_preserves op (ResumeKillStep tid base) (ResumeKillStep tid base)
    (fun _ _ _ old r => body old r) (fun _ a b c d e old => grow old a b c d e) m run

theorem currentTask (f : Task → Task) (same : ∀ t, (f t).process = t.process)
    (work : ∀ t, (f t).exitWork = t.exitWork) : Rk tid base (modifyCurrentTask f) := by
  intro c last out m ran
  obtain ⟨_,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact m.trans (.set row _ (same t) (work t))

theorem block (reason : Wait) : Rk tid base (Syscalls.block reason) := by
  intro c last out h ran
  obtain ⟨_, _, t, e, _, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact h.trans (.set found _ rfl (by simp only [Task.exitWork, phase]))

theorem process (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) :
    Rk tid base (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ m ⟨⟩
  apply m.trans (.setter _)
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · subst q; cases c.kernel.process? pid <;> simp [same]
  · rfl

theorem mapped {α β : Type} (f : α → β) {a : SysM α} (h : Rk tid base a) : Rk tid base (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

theorem loop {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, Rk tid base (f x a)) : Rk tid base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := ResumeKillStep tid base) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := ResumeKillStep tid base) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, Rk tid base (f i a)) : Rk tid base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

/-- `wait4`'s scan (`Procs.WaitCall.scan`): unchanged, parked, or a reap of a zombie child. -/
theorem wait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    Rk tid base ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) := by
  intro c last out prior ran
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact same ▸ prior
  | parked blockRun => exact block _ prior blockRun
  | reaped v caller pid g account _ _ _ _ copies =>
    let accounted := (c.kernel.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add account})
    have kept : ResumeKillStep tid c.kernel accounted := by
      apply ResumeKillStep.of_views
      · intro p hit
        obtain ⟨old,was,_,group,leader⟩ := wait4_retained_signals _ _ _ _ _ hit
        exact ⟨old,was,group,leader⟩
      · have eq := congrArg (Option.map (fun v => (v.1, v.2.1))) (reap_task_signalView c.kernel pid tid)
        have same : accounted.task? tid = (c.kernel.reapProcess pid).task? tid := rfl
        rw [same]
        simpa only [Option.map_map,Function.comp_def,taskSignalView] using eq
    exact memory (prior.trans kept) copies

end Rk

/-- The structural steps of a handler walk for `Rk`. -/
macro "rk_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Rk.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Rk.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Rk.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Rk.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Rk.range _ _ _ (fun _ _ => ?_)
  | split)

namespace Rk
variable {tid : Tid} {base : KernelData}

theorem setTidAddress (a : BitVec 64) : Rk tid base (SetTidAddress.execute a) := by
  have current : Rk tid base getCurrent := by
    intro c l v m r
    obtain ⟨rfl,_⟩ := run_getCurrent r
    exact m
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact current
    | with_reducible exact currentTask _ (fun _ => rfl) (fun _ => rfl)
    | rk_walk

theorem waitCall (raw : RawArguments) : Rk tid base (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | with_reducible exact wait .. | rk_walk

end Rk

end ProvableZdr.Gate.Proof.KfSigkill
