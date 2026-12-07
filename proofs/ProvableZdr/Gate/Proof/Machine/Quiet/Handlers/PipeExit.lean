import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyExit
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitEffects

/-! # Exit, fatal signals and exec completion keep the pipe bytes

Releasing a departing task only drops
pipes (`PipesSub.releaseDeparted`); every other kernel update of an exit stage, a fatal signal or
an exec completion keeps the pipe table. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeExit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Files.WriteActions KernelFrame
open ProvableZdr.Gate.Proof.Quiet.Handlers

/-- Releasing a departing task can drop pipes whose last description it held. -/
theorem _root_.ProvableZdr.Gate.Proof.Quiet.Handlers.PipesSub.releaseDeparted {k u : KernelData} {task es}
    (ran : k.releaseDepartedE [task] = .ok (u,es)) : PipesSub k u := by
  apply KernelFrame.release_fold (A := fun g => PipesSub k g) (old := PipesSub.refl k) (ran := ran)
  refine ⟨fun same _ _ => same, ?_, ?_, ?_, ?_⟩
  · rintro v same time last (rfl | rfl)
    · exact same
    · rw [Files.retainBacking_eq]
      exact same
  · rintro v fd same ⟨last, events⟩ result
    exact same.trans (PipesSub.releaseOpenFileChecked result)
  · rintro v fd same ⟨last, events⟩ result
    exact same.trans (PipesSub.releaseOpenFile result)
  · intro v same t sp ft fs _ _ _
    exact same

theorem resources_pipes {k u : KernelData} (h : ExitNotify.resources u = ExitNotify.resources k) :
    u.pipes = k.pipes :=
  congrArg (fun r => r.2.2.2.2.1) h

namespace Rows

private def Table (base k : KernelData) : Prop := PipesSub base k

abbrev Keeps (base : KernelData) {α} (body : SysM α) :=
  KernelKeeps (Table base) body

private theorem stored {k u : KernelData} (h : StoreEdits k u) : PipesSub k u := by
  cases Procs.MemoryFrame.of_stores h
  exact PipesSub.of_eq

private instance (base : KernelData) : ExitCleanup.Operations (Table base) where
  stores same h := PipesSub.trans same (stored h)
  wake _ same := PipesSub.trans same (PipesSub.of_eq rfl)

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
  apply Contracts.Sink.growing_stacks_post body (fun k => PipesSub base k) (fun _ k => PipesSub base k)
    (fun _ _ _ => h) _ held ran
  intro k id start count perm kind same
  unfold StackGrowth.grow
  split
  · exact same
  · exact PipesSub.trans same (PipesSub.of_eq rfl)

private theorem inspect {base : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, PipesSub base c.kernel → Keeps base (f c)) : Keeps base (get >>= f) :=
  fun {ctx _ _} prior ran => rest ctx prior prior (Transfers.run_get_bind ran)

private theorem read {base : KernelData} {α} {op : SysM α} (r : Walk.Reads op) : Keeps base op :=
  fun prior ran => r ran ▸ prior

private theorem put {base u : KernelData} (held : PipesSub base u) : Keeps base (setKernel u) := by
  rintro _ _ _ _ ⟨⟩
  exact held

private theorem store {base : KernelData} (addr value) : Keeps base (writeUser32 addr value) :=
  fun prior ran => PipesSub.trans prior (stored (KernelFrame.StoreEdits.write32 ran))

private theorem modify {base : KernelData} (f : KernelData → KernelData) (keep : ∀ k, (f k).pipes = k.pipes) :
    Keeps base (modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩
  exact PipesSub.trans prior (PipesSub.of_eq (keep ctx.kernel))

/-- Exit's `.release` stage and exec install `setReleased (← liftM …)` of a release. -/
private theorem released {base : KernelData} {x : Except String KernelData} {β : Type} {g : SysM β}
    (held : ∀ k, x = .ok k → PipesSub base k) (rest : Keeps base g) :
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

private theorem reads_dite {α : Type} (c : Prop) [Decidable c] (yes : c → SysM α) (no : ¬c → SysM α)
    (left : ∀ h, Walk.Reads (yes h)) (right : ∀ h, Walk.Reads (no h)) : Walk.Reads (dite c yes no) := by
  by_cases h : c
  · rw [dif_pos h]; exact left h
  · rw [dif_neg h]; exact right h

local macro "rx_step" : tactic => `(tactic| first
  | with_reducible exact reads_discard Walk.Reads.answer
  | with_reducible refine reads_dite _ _ _ (fun _ => ?_) (fun _ => ?_)
  | reads_step)

private theorem reads_yieldChoice : Walk.Reads Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read readIfNext peekAnswer?; repeat' rx_step

private theorem reads_lastHolderChoice (external : Bool) (holders : List Tid) :
    Walk.Reads (Exit.LastHolderChoice.read external holders) := by
  unfold Exit.LastHolderChoice.read; repeat' rx_step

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

private theorem retired (k : KernelData) (tid pid) : (VM.retireExitTask k tid pid).pipes = k.pipes := by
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
    have r := PipesSub.releaseDeparted (KernelData.releaseDepartedE_of_ok run)
    exact PipesSub.trans prior (PipesSub.trans (PipesSub.of_eq rfl) r)
  | notify =>
    intro c last out _ ran
    obtain ⟨v, mid, reparented, rest⟩ := run_bind_ok ran
    have rep := resources_pipes (ExitNotify.reparent reparented)
    have h : PipesSub base v :=
      PipesSub.trans prior (PipesSub.of_eq (rep.trans (retired ctx.kernel tid t.process)))
    split at rest
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok rest
      cases set; cases done_; exact h
    · obtain ⟨_,_,_,rest⟩ := run_bind_ok rest
      split at rest
      · obtain ⟨⟨k,es⟩,_,finished,rest⟩ := run_bind_ok rest
        obtain ⟨_, _, update, done_⟩ := run_bind_ok rest
        cases update; cases done_
        have frame := ExitNotify.finished (base := v) rfl (Walk.run_liftM_gap finished)
        exact PipesSub.trans h (PipesSub.of_eq (resources_pipes frame))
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
    | (with_reducible apply put; exact PipesSub.trans held (PipesSub.of_eq rfl))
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
    have all (v : KernelData) (xs : List (Tid × Task)) (st) (initial : PipesSub base v) :
        PipesSub base (xs.foldl (fun k p => Exit.beginThread k p.1 p.2 st false) v) := by
      apply List.foldlRecOn (motive := fun k : KernelData => PipesSub base k) _ _ initial
      rintro k prev ⟨tid,t⟩ _
      exact PipesSub.trans prev (PipesSub.of_eq (resources_pipes (ExitEffects.beginThread k tid t _ false)))
    exact all _ _ _ (PipesSub.trans prior (PipesSub.of_eq rfl))

theorem fatal (base : KernelData) (pid : ProcessId) (status : ExitStatus) : Keeps base (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  repeat' first
    | with_reducible apply checked
    | with_reducible apply commitGroup
    | with_reducible apply stages
    | with_reducible refine loop _ _ (fun _ _ => ?_)
    | exit_step

private theorem yielded (base : KernelData) : Keeps base Exit.YieldChoice.read := read reads_yieldChoice

private theorem lastHolder (base : KernelData) (external : Bool) (holders : List Tid) :
    Keeps base (Exit.LastHolderChoice.read external holders) := read (reads_lastHolderChoice _ _)

/-- `exit_group`: commit the group exit, then run every member's exit stages. -/
theorem group (base : KernelData) (status : BitVec 32) : Keeps base (Exit.group status) := by
  unfold Exit.group
  dsimp +zetaHave only
  repeat' first
    | with_reducible apply yielded
    | with_reducible apply lastHolder
    | with_reducible apply checked
    | with_reducible apply commitGroup
    | with_reducible apply stages
    | with_reducible refine loop _ _ (fun _ _ => ?_)
    | exit_step

theorem advanceExit (base : KernelData) (work : Task.ExitWork) : Keeps base (Syscalls.advanceExit work) :=
  grow (advance base work none)

private theorem execFatal (base : KernelData) (file : FileId) :
    Keeps base ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  rw [TtyExit.exec_fatal_eq]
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
  exact PipesSub.trans held (PipesSub.of_eq rfl)

private theorem reparentChildren (k : KernelData) (kids : List ProcessId) (parent : Option Tid) :
    (k.reparentChildren kids parent).pipes = k.pipes := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := fun u : KernelData => u.pipes = k.pipes) _ _ rfl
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
    · refine PipesSub.trans held (PipesSub.of_eq ?_)
      split
      · rfl
      · exact reparentChildren ..
    refine KernelKeeps.seq (base := Table base) (ExitCleanup.cleanup (I := Table base) _ _ _) fun _ => ?_
    refine KernelKeeps.seq (base := Table base) (changeTask base _) fun _ => ?_
    cases work with
    | killed file _ => exact execFatal base file
    | install file executable input choice layout stackLimit interpreter =>
      refine KernelKeeps.seq (base := Table base) (read (TtyExit.reads_readIfNext _)) fun failed => ?_
      split
      · exact execFatal base file
      · apply inspect
        intro next saved
        refine KernelKeeps.seq (base := Table base) (read Walk.Reads.table) fun files => ?_
        refine KernelKeeps.seq (base := Table base) KernelKeeps.process fun process => ?_
        refine KernelKeeps.seq (base := Table base) KernelKeeps.task fun current => ?_
        refine released (fun k rd => ?_) (KernelKeeps.ret _)
        have r := PipesSub.releaseDeparted (KernelData.releaseDepartedE_of_ok rd)
        exact PipesSub.trans saved (PipesSub.trans (PipesSub.of_eq rfl) r)

theorem finishExec (base : KernelData) : Keeps base Syscalls.finishExec := by
  unfold Syscalls.finishExec
  apply grow
  refine KernelKeeps.seq (base := Table base) KernelKeeps.getState fun _ => ?_
  refine KernelKeeps.seq (base := Table base) KernelKeeps.current fun _ => ?_
  split
  · exact execComplete base _
  · exact KernelKeeps.stop (base := Table base) _

end Rows

private def Table (base k : KernelData) : Prop := PipeKept base k

abbrev Keeps (base : KernelData) {α} (body : SysM α) :=
  KernelKeeps (Table base) body


private theorem of_rows {α : Type} {base : KernelData} {op : SysM α} (h : ∀ k, Rows.Keeps k op) :
    Keeps base op :=
  fun {ctx _ _} prior ran => prior.trans ((h ctx.kernel (PipesSub.refl _) ran).kept)

theorem fatal (base : KernelData) (pid : ProcessId) (status : ExitStatus) :
    Keeps base (Exit.fatal pid status) := of_rows fun k => Rows.fatal k pid status

theorem group (base : KernelData) (status : BitVec 32) :
    Keeps base (Exit.group status) := of_rows fun k => Rows.group k status

theorem advanceExit (base : KernelData) (work : Task.ExitWork) :
    Keeps base (Syscalls.advanceExit work) := of_rows fun k => Rows.advanceExit k work

theorem finishExec (base : KernelData) : Keeps base Syscalls.finishExec := of_rows Rows.finishExec

/-! ## The walker's view -/

theorem act_of_keeps {α : Type} {op : SysM α} (h : ∀ base, Keeps base op) : Walk.Act PipeKept op :=
  fun {ctx _ _} ran => h ctx.kernel (ctx := ctx) (PipeKept.refl _) ran

theorem fatal_act (pid status) : Walk.Act PipeKept (Exit.fatal pid status) :=
  act_of_keeps fun base => fatal base pid status
theorem group_act (status) : Walk.Act PipeKept (Exit.group status) :=
  act_of_keeps fun base => group base status

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeExit
