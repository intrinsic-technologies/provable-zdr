import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubDeliver
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReply
import ProvableZdr.Gate.Proof.Faithful.ResumePublication

/-! # Walking handler bodies with `Frame.Publication.Rows`

`Pub base op`: the action `op` keeps `Rows base`. The combinators follow `MaskSteps.Masked`
(`MasksReplySimple.lean`, `MasksWait.lean`, `MasksReplyDevices.lean`). `PubReady base op` pairs the
rows with `MaskSteps.ReadyRows`, for actions that may stage a fatal SIGPIPE (`Rows.fatal` needs
`Files.DeliveryReady`), as `Faithful/PublicationTransfer.lean` does for retries. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Frame.Publication

/-- `op` keeps `Rows base`. -/
abbrev Pub (base : KernelData) {α : Type} (op : SysM α) :=
  Files.WriteActions.KernelKeeps (Rows base) op

namespace Pub

theorem read {base : KernelData} {α : Type} {op : SysM α} (reads : Reads op) : Pub base op :=
  fun h ran => reads ran ▸ h

theorem grow {base k : KernelData} (h : Rows base k) (id start count perm kind) :
    Rows base (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact h.tables rfl rfl

theorem memory {base k u : KernelData} (h : Rows base k) (frame : Procs.MemoryFrame k u) : Rows base u := by
  cases frame; exact h.tables rfl rfl

theorem dispatch {base k : KernelData} {nr raw answers cpu r handler} (old : Rows base k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      Rows base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows base r.kernel :=
  (dispatch_rel (R := Rows base) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.tables q.tasks q.processes) ran).1

theorem returning {base k : KernelData} {nr raw answers cpu r} (old : Rows base k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) →
      Rows base last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows base r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted

theorem growing {base : KernelData} {α : Type} {op : SysM α} (body : Pub base op) :
    Pub base (growingStacks op) :=
  fun m run => Contracts.Sink.growing_stacks_preserves op (Rows base) (Rows base)
    (fun _ _ _ old r => body old r) (fun _ a b c d e old => grow old a b c d e) m run

theorem currentTask {base : KernelData} (f : Task → Task) (same : ∀ t, (f t).process = t.process) :
    Pub base (modifyCurrentTask f) := by
  intro c last out m ran
  obtain ⟨tid,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact m.set row _ (same t)

theorem block {base : KernelData} (reason : Wait) : Pub base (Syscalls.block reason) := by
  intro c last out h ran
  obtain ⟨_, tid, t, e, _, found, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact h.set found _ rfl

theorem process {base : KernelData} (pid : ProcessId) (f : Process → Process)
    (same : ∀ p, processSignalView (f p) = processSignalView p) :
    Pub base (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ m ⟨⟩
  apply m.setter
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [Procs.process?_modifyProcess]
  split
  · subst q; cases c.kernel.process? pid <;> simp [same]
  · rfl

theorem mapped {base : KernelData} {α β : Type} (f : α → β) {a : SysM α} (h : Pub base a) :
    Pub base (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

theorem loop {base : KernelData} {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, Pub base (f x a)) : Pub base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := Rows base) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := Rows base) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {base : KernelData} {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, Pub base (f i a)) : Pub base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

/-- `wait4`'s scan (`Procs.WaitCall.scan`): unchanged, parked, or a reap of a zombie child. -/
theorem wait {base : KernelData} (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    Pub base ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) := by
  intro c last out prior ran
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact same ▸ prior
  | parked blockRun => exact block _ prior blockRun
  | reaped v caller pid g account _ _ _ _ copies =>
    let accounted := (c.kernel.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add account})
    have kept : Rows base accounted := by
      apply prior.of_views
      · intro id
        have eq := congrArg (Option.map Prod.fst) (reap_task_signalView c.kernel pid id)
        have same : accounted.task? id = (c.kernel.reapProcess pid).task? id := rfl
        rw [same]
        simpa only [Option.map_map,Function.comp_def,taskSignalView] using eq
      · intro q p hit
        obtain ⟨old,was,_,group,leader⟩ := wait4_retained_signals _ _ _ _ _ hit
        exact ⟨old,was,group,leader⟩
    exact memory kept copies

end Pub

/-- The structural steps of a handler walk for `Pub`. -/
macro "pub_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Pub.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Pub.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Pub.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Pub.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Pub.range _ _ _ (fun _ _ => ?_)
  | split)

namespace Pub

theorem setTidAddress {base : KernelData} (a : BitVec 64) : Pub base (SetTidAddress.execute a) := by
  have current : Pub base getCurrent := by
    intro c l v m r
    obtain ⟨rfl,_⟩ := run_getCurrent r
    exact m
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact current
    | with_reducible exact currentTask _ (fun _ => rfl)
    | pub_walk

theorem waitCall {base : KernelData} (raw : RawArguments) : Pub base (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | with_reducible exact wait .. | pub_walk

end Pub

end ProvableZdr.Gate.Proof.KfSigkill
