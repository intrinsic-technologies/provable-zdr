import ProvableZdr.Gate.Proof.Machine.Quiet.ExitNotifyFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitCleanupFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyControl
import ProvableZdr.Gate.Proof.Machine.Quiet.TaskRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Files.FatalStep

namespace ProvableZdr.Gate.Proof.Quiet.TtyExit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Files.WriteActions KernelFrame

private def Table (base k : KernelData) : Prop := k.ttys = base.ttys

abbrev Keeps (base : KernelData) {α} (body : SysM α) :=
  KernelKeeps (Table base) body

private instance (base : KernelData) : ExitCleanup.Operations (Table base) where
  stores same h := (memory_ttys (Procs.MemoryFrame.of_stores h)).trans same
  wake _ same := same

private theorem loop {base : KernelData} {α β : Type} (xs : List α) (b : β)
    {f : α → β → SysM (ForInStep β)} (each : ∀ a y, Keeps base (f a y)) :
    Keeps base (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact KernelKeeps.ret (base := Table base) _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine KernelKeeps.seq (base := Table base) (each x b) ?_
    rintro (y | y)
    · exact KernelKeeps.ret (base := Table base) _
    · exact ih _

private theorem grow {base : KernelData} {α : Type} {body : SysM α} (h : Keeps base body) :
    Keeps base (growingStacks body) := by
  intro c last v held ran
  apply Contracts.Sink.growing_stacks_post body (fun k => k.ttys = base.ttys) (fun _ k => k.ttys = base.ttys)
    (fun _ _ _ => h) _ held ran
  intro k id start count perm kind same
  unfold StackGrowth.grow
  split <;> exact same

private theorem inspect {base : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, c.kernel.ttys = base.ttys → Keeps base (f c)) : Keeps base (get >>= f) :=
  fun {ctx _ _} prior ran => rest ctx prior prior (Transfers.run_get_bind ran)

private theorem read {base : KernelData} {α} {op : SysM α} (r : Walk.Reads op) : Keeps base op :=
  fun prior ran => r ran ▸ prior

private theorem put {base u : KernelData} (held : u.ttys = base.ttys) : Keeps base (setKernel u) := by
  rintro _ _ _ _ ⟨⟩
  exact held

private theorem store {base : KernelData} (addr value) : Keeps base (writeUser32 addr value) :=
  fun prior ran => (memory_ttys (Procs.MemoryFrame.of_stores (KernelFrame.StoreEdits.write32 ran))).trans prior

private theorem modify {base : KernelData} (f : KernelData → KernelData) (keep : ∀ k, (f k).ttys = k.ttys) :
    Keeps base (modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩
  exact (keep ctx.kernel).trans prior

/-- Exit's `.release` stage and exec install `setReleased (← liftM …)` of a release. -/
private theorem released {base : KernelData} {x : Except String KernelData} {β : Type} {g : SysM β}
    (held : ∀ k, x = .ok k → k.ttys = base.ttys) (rest : Keeps base g) :
    Keeps base (liftM (Except.mapError Stop.gap x) >>= fun k => setReleased k >>= fun _ => g) := by
  intro c last v _ ran
  obtain ⟨k, c1, lifted, ran⟩ := run_bind_ok ran
  obtain ⟨_, c2, set, ran⟩ := run_bind_ok ran
  rw [setReleased_run] at set; cases set
  exact rest (by exact held k (Walk.run_liftM_gap lifted)) ran

private theorem reads_discard {α : Type} {op : SysM α} (h : Walk.Reads op) : Walk.Reads (discard op) := by
  intro ctx last v ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error _ => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact h inner

theorem reads_readIfNext (a : Answer) : Walk.Reads (readIfNext a) := by
  unfold readIfNext peekAnswer?
  repeat' first | with_reducible exact reads_discard Walk.Reads.answer | reads_step

local macro "exit_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.current
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply store
  | with_reducible apply ExitCleanup.cleanup
  | (with_reducible refine modify _ (fun _ => rfl))
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem retired (k : KernelData) (tid pid) : (VM.retireExitTask k tid pid).ttys = k.ttys := by
  unfold VM.retireExitTask KernelData.retireSignalTarget KernelData.rememberLeader
  dsimp only [Id.run]
  repeat first | rfl | split

theorem advance (base : KernelData) (work : Task.ExitWork) (clear : Option Bool) : Keeps base (Exit.advance work clear) := by
  unfold Exit.advance
  refine KernelKeeps.seq (base := Table base) KernelKeeps.current fun tid => ?_
  refine KernelKeeps.seq (base := Table base) KernelKeeps.task fun t => ?_
  apply inspect
  intro ctx prior
  dsimp +zetaHave only
  cases stage : work.stage with
  | cleanup => dsimp +zetaHave only; repeat' exit_step
  | release =>
    refine released (fun last run => ?_) (KernelKeeps.ret (base := Table base) _)
    exact (released_task_ttys (KernelData.releaseDepartedE_of_ok run)).trans prior
  | notify =>
    intro c last out _ ran
    obtain ⟨v, mid, reparented, rest⟩ := run_bind_ok ran
    have rep := congrArg Prod.fst (ExitNotify.reparent reparented)
    have h : v.ttys = base.ttys := (rep.trans (retired ctx.kernel tid t.process)).trans prior
    split at rest
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok rest
      cases set; cases done_; exact h
    · obtain ⟨_,_,_,rest⟩ := run_bind_ok rest
      split at rest
      · obtain ⟨⟨k,es⟩,_,finished,rest⟩ := run_bind_ok rest
        obtain ⟨_, _, update, done_⟩ := run_bind_ok rest
        cases update; cases done_
        have frame := ExitNotify.finished (base := v) rfl (Walk.run_liftM_gap finished)
        exact (congrArg Prod.fst frame).trans h
      · obtain ⟨_,_,bad,_⟩ := run_bind_ok rest; cases bad

theorem stages (base : KernelData) (tid : Tid) (stages : List Task.ExitStage) (clear : Option Bool) :
    Keeps base (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  dsimp +zetaHave only
  refine KernelKeeps.seq (base := Table base) (loop _ _ (fun _ _ => ?_)) fun _ => KernelKeeps.ret (base := Table base) _
  apply inspect
  intro c held
  repeat' first
    | with_reducible apply advance
    | (with_reducible apply put; exact held)
    | exit_step

local macro "exitFn%" nm:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ nm.getId.eraseMacroScopes)))

private theorem checked (base k : KernelData) (pid : ProcessId) : Keeps base ((exitFn% checkInitExit) k pid) := by
  rw [Files.check_init_exit_eq]
  unfold liftRequire
  cases pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace <;> rintro _ _ _ held ⟨⟩ <;> exact held

private theorem commitGroup (base : KernelData) (pid : ProcessId) (status : ExitStatus) :
    Keeps base ((exitFn% commitGroup) pid status) := by
  intro c last value prior ran
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases found : c.kernel.process? pid with
  | none => rw [found] at ran; contradiction
  | some group =>
    simp only [found] at ran
    cases ran
    have all (v : KernelData) (xs : List (Tid × Task)) (st) (initial : v.ttys = base.ttys) :
        (xs.foldl (fun k p => Exit.beginThread k p.1 p.2 st false) v).ttys = base.ttys := by
      apply List.foldlRecOn (motive := fun k : KernelData => k.ttys = base.ttys) _ _ initial
      rintro k prev ⟨tid,t⟩ _
      exact (beginThread_ttys k tid t _ false).trans prev
    exact all _ _ _ prior

theorem fatal (base : KernelData) (pid : ProcessId) (status : ExitStatus) : Keeps base (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  repeat' first
    | with_reducible apply checked
    | with_reducible apply commitGroup
    | with_reducible apply stages
    | with_reducible refine loop _ _ (fun _ _ => ?_)
    | exit_step

theorem fatalTtys : FatalTtys := by
  intro base s pid status es forced old
  rw [Files.fatal_delivery_eq]
  let first := if forced then s.external.clearUnkillable pid else s.external
  have safe : first.ttys = base.ttys := by
    unfold first KernelData.clearUnkillable
    repeat first | exact old | split
  change Signals.ViewPost _ (match Syscalls.runOutcome first [] (Exit.fatal pid status) with
    | .ok r => .next {s with external := r.kernel} (es ++ r.events)
    | .error stop => .ofStop .unsupportedForm stop)
  cases accepted : Syscalls.runOutcome first [] (Exit.fatal pid status) with
  | error stop => cases stop <;> trivial
  | ok r =>
    obtain ⟨c, body, kernel⟩ := Walk.runOutcome_ok accepted
    change r.kernel.ttys = base.ttys
    rw [kernel]
    exact fatal base pid status (ctx := {kernel := first, answers := [], cpu := {}}) safe body

theorem advanceExit (base : KernelData) (work : Task.ExitWork) : Keeps base (Syscalls.advanceExit work) :=
  grow (advance base work none)

expose_eqn LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal as exec_fatal_eq

private theorem execFatal (base : KernelData) (file : FileId) :
    Keeps base ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  rw [exec_fatal_eq]
  refine KernelKeeps.seq (base := Table base) KernelKeeps.task fun t => ?_
  refine KernelKeeps.seq (base := Table base) (by rintro _ _ _ held ⟨⟩; exact held) fun _ => ?_
  refine KernelKeeps.seq (base := Table base) (modify _ ?_) fun _ => fatal base _ _
  intro k
  unfold KernelData.clearUnkillable
  split <;> rfl

private theorem changeTask (base : KernelData) (f : Task → Task) : Keeps base (modifyCurrentTask f) := by
  intro c last v held ran
  obtain ⟨_, _, _, _, changed⟩ := run_modifyCurrentTask ran
  rw [changed]
  exact held

private theorem reparentChildren (k : KernelData) (kids : List ProcessId) (parent : Option Tid) :
    (k.reparentChildren kids parent).ttys = k.ttys := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := fun u : KernelData => u.ttys = k.ttys) _ _ rfl
  exact fun _ held _ _ => held

/-- Exec can reparent a nonleader, drain its robust list and release close-on-exec descriptions. -/
theorem execComplete (base : KernelData) (work : PendingExec) : Keeps base (Execve.complete work) := by
  unfold Execve.complete
  refine KernelKeeps.seq (base := Table base) KernelKeeps.current fun tid => ?_
  refine KernelKeeps.seq (base := Table base) KernelKeeps.task fun t => ?_
  apply inspect
  intro ctx held
  dsimp +zetaHave only
  split
  · exact KernelKeeps.stop (base := Table base) _
  · refine KernelKeeps.seq (base := Table base) (put ?_) fun _ => ?_
    · have rep : (if tid == t.process.leaderTid then ctx.kernel else
          ctx.kernel.reparentChildren (ctx.kernel.childrenOf tid) (some t.process.leaderTid)).ttys = base.ttys := by
        split
        · exact held
        · exact (reparentChildren ..).trans held
      exact rep
    refine KernelKeeps.seq (base := Table base) (ExitCleanup.cleanup (I := Table base) _ _ _) fun _ => ?_
    refine KernelKeeps.seq (base := Table base) (changeTask base _) fun _ => ?_
    cases work with
    | killed file _ => exact execFatal base file
    | install file executable input choice layout stackLimit interpreter =>
      refine KernelKeeps.seq (base := Table base) (read (reads_readIfNext _)) fun failed => ?_
      split
      · exact execFatal base file
      · apply inspect
        intro next saved
        refine KernelKeeps.seq (base := Table base) (read Walk.Reads.table) fun files => ?_
        refine KernelKeeps.seq (base := Table base) KernelKeeps.process fun process => ?_
        refine KernelKeeps.seq (base := Table base) KernelKeeps.task fun current => ?_
        refine released (fun k rd => ?_) (KernelKeeps.ret _)
        exact (released_task_ttys (KernelData.releaseDepartedE_of_ok rd)).trans saved

theorem finishExec (base : KernelData) : Keeps base Syscalls.finishExec := by
  unfold Syscalls.finishExec
  apply grow
  refine KernelKeeps.seq (base := Table base) KernelKeeps.getState fun _ => ?_
  refine KernelKeeps.seq (base := Table base) KernelKeeps.current fun _ => ?_
  split
  · exact execComplete base _
  · exact KernelKeeps.stop (base := Table base) _

end ProvableZdr.Gate.Proof.Quiet.TtyExit
