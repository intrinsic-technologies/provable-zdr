import ProvableZdr.Gate.Proof.Machine.Quiet.TtyExit

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContextExit
open Quiet
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Files.WriteActions KernelFrame

/-- Exit can store the robust-list and child-TID words, release the departing thread's
resources, and change its task or process accounting. Exec completion also installs a
loader image in a fresh space, on fresh backing; `loaded` is the image's file and ELF
interpreter. -/
inductive Edit : KernelData → KernelData → Prop where
  | tables {k u} : FsContextNotify.resources u = FsContextNotify.resources k → Edit k u
  | stores {k u} : StoreEdits k u → Edit k u
  | release {k u : KernelData} {t es} : k.releaseDepartedE [t] = .ok (u,es) → Edit k u
  | install {k u : KernelData} (layout : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
      (choice : Loader.Choice) (loaded : Option FileId × Option Loader.Interpreter) (sid : AddressSpaceId) :
      u.fileSystem = k.fileSystem →
      u.backing = (layout.image exe input choice k.backing loaded.1 loaded.2).backing →
      u.spaces = k.spaces.insert sid (layout.image exe input choice k.backing loaded.1 loaded.2).space →
      u.openFiles = k.openFiles → u.drivers.kvm = k.drivers.kvm → u.pipes = k.pipes →
      u.fsContexts = k.fsContexts → u.sockets = k.sockets → Edit k u
  | trans {k m u} : Edit k m → Edit m u → Edit k u

abbrev Keeps (base : KernelData) {α} (body : SysM α) := KernelKeeps (Edit base) body

private instance (base : KernelData) : ExitCleanup.Operations (Edit base) where
  stores old h := old.trans (.stores h)
  wake _ old := old.trans (.tables rfl)

theorem retarget (k : KernelData) (tid t mask) :
    FsContextNotify.resources (k.retargetSignals tid t mask) = FsContextNotify.resources k := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => FsContextNotify.resources b.2)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; rfl
      · simp only [ite_eq_right wake]; rfl

theorem beginThread (k : KernelData) (tid task status pf) :
    FsContextNotify.resources (Exit.beginThread k tid task status pf) = FsContextNotify.resources k := by
  unfold Exit.beginThread
  dsimp only [Id.run,bind,pure]
  split
  · rfl
  · have same := retarget k tid task (~~~task.blockedSignals)
    repeat first | exact same | split

private theorem loop {base : KernelData} {α β : Type} (xs : List α) (b : β)
    {f : α → β → SysM (ForInStep β)} (each : ∀ a y, Keeps base (f a y)) :
    Keeps base (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact KernelKeeps.ret (base := Edit base) _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine KernelKeeps.seq (base := Edit base) (each x b) ?_
    rintro (y | y)
    · exact KernelKeeps.ret (base := Edit base) _
    · exact ih _

private theorem inspect {base : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, Edit base c.kernel → Keeps base (f c)) : Keeps base (get >>= f) :=
  fun {ctx _ _} prior ran => rest ctx prior prior (Transfers.run_get_bind ran)

private theorem put {base u : KernelData} (held : Edit base u) : Keeps base (setKernel u) := by
  rintro _ _ _ _ ⟨⟩
  exact held

private theorem store {base : KernelData} (addr value) : Keeps base (writeUser32 addr value) :=
  fun prior ran => prior.trans (.stores (StoreEdits.write32 ran))

private theorem modify {base : KernelData} (f : KernelData → KernelData) (keep : ∀ k, FsContextNotify.resources (f k) = FsContextNotify.resources k) :
    Keeps base (modifyKernel f) := by
  rintro ctx _ _ prior ⟨⟩
  exact prior.trans (.tables (keep ctx.kernel))

/-- Exit's `.release` stage and exec install `setReleased (← liftM …)` of a release. -/
private theorem released {base : KernelData} {x : Except String KernelData} {β : Type} {g : SysM β}
    (held : ∀ k, x = .ok k → Edit base k) (rest : Keeps base g) :
    Keeps base (liftM (Except.mapError Stop.gap x) >>= fun k => setReleased k >>= fun _ => g) := by
  intro c last v _ ran
  obtain ⟨k, c1, lifted, ran⟩ := run_bind_ok ran
  obtain ⟨_, c2, set, ran⟩ := run_bind_ok ran
  rw [setReleased_run] at set; cases set
  exact rest (held k (Walk.run_liftM_gap lifted)) ran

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

private theorem reads_readIfNext (a : Answer) : Walk.Reads (readIfNext a) := by
  unfold readIfNext peekAnswer?; repeat' rx_step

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

private theorem retired (k : KernelData) (tid pid) : FsContextNotify.resources (VM.retireExitTask k tid pid) = FsContextNotify.resources k := by
  unfold VM.retireExitTask KernelData.retireSignalTarget KernelData.rememberLeader
  dsimp only [Id.run]
  repeat first | rfl | split

theorem advance (base : KernelData) (work : Task.ExitWork) (clear : Option Bool) : Keeps base (Exit.advance work clear) := by
  unfold Exit.advance
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.current fun tid => ?_
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.task fun t => ?_
  apply inspect
  intro ctx prior
  dsimp +zetaHave only
  cases stage : work.stage with
  | cleanup => dsimp +zetaHave only; repeat' exit_step
  | release =>
    refine released (fun last run => ?_) (KernelKeeps.ret (base := Edit base) _)
    have released := Edit.release (KernelData.releaseDepartedE_of_ok run)
    have extend {m : KernelData} (h : Edit m last) (same : FsContextNotify.resources m = FsContextNotify.resources ctx.kernel) := prior.trans ((Edit.tables same).trans h)
    exact extend released rfl
  | notify =>
    intro c last out _ ran
    obtain ⟨v, mid, reparented, rest⟩ := run_bind_ok ran
    have rep := FsContextNotify.reparent reparented
    have h : Edit base v := prior.trans (.tables (rep.trans (retired ctx.kernel tid t.process)))
    split at rest
    · obtain ⟨_,_,set,done_⟩ := run_bind_ok rest
      cases set; cases done_; exact h
    · obtain ⟨_,_,_,rest⟩ := run_bind_ok rest
      split at rest
      · obtain ⟨⟨k,es⟩,_,finished,rest⟩ := run_bind_ok rest
        obtain ⟨_, _, update, done_⟩ := run_bind_ok rest
        cases update; cases done_
        have frame := FsContextNotify.finished (base := v) rfl (Walk.run_liftM_gap finished)
        exact h.trans (.tables frame)
      · obtain ⟨_,_,bad,_⟩ := run_bind_ok rest; cases bad

theorem stages (base : KernelData) (tid : Tid) (stages : List Task.ExitStage) (clear : Option Bool) :
    Keeps base (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  dsimp +zetaHave only
  refine KernelKeeps.seq (base := Edit base) (loop _ _ (fun _ _ => ?_)) fun _ => KernelKeeps.ret (base := Edit base) _
  apply inspect
  intro c held
  repeat' first
    | with_reducible apply advance
    | (with_reducible apply put; exact held.trans (.tables rfl))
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
    have all (v : KernelData) (xs : List (Tid × Task)) (st) (initial : Edit base v) :
        Edit base (xs.foldl (fun k p => Exit.beginThread k p.1 p.2 st false) v) := by
      apply List.foldlRecOn (motive := fun k : KernelData => Edit base k) _ _ initial
      rintro k prev ⟨tid,t⟩ _
      exact prev.trans (.tables (beginThread k tid t _ false))
    exact all _ _ _ (prior.trans (.tables rfl))

theorem fatal (base : KernelData) (pid : ProcessId) (status : ExitStatus) : Keeps base (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  repeat' first
    | with_reducible apply checked
    | with_reducible apply commitGroup
    | with_reducible apply stages
    | with_reducible refine loop _ _ (fun _ _ => ?_)
    | exit_step

private theorem read {base : KernelData} {α} {op : SysM α} (r : Walk.Reads op) : Keeps base op :=
  fun h ran => r ran ▸ h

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

private theorem reparentChildren (k : KernelData) (kids : List ProcessId) (parent : Option Tid) :
    FsContextNotify.resources (k.reparentChildren kids parent) = FsContextNotify.resources k := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := fun u : KernelData => FsContextNotify.resources u = FsContextNotify.resources k) _ _ rfl
  exact fun _ held _ _ => held

private theorem execFatal (base : KernelData) (file : FileId) :
    Keeps base ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  rw [TtyExit.exec_fatal_eq]
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.task fun t => ?_
  refine KernelKeeps.seq (base := Edit base) (by rintro _ _ _ held ⟨⟩; exact held) fun _ => ?_
  refine KernelKeeps.seq (base := Edit base) (modify _ ?_) fun _ => fatal base _ _
  intro k
  unfold KernelData.clearUnkillable
  split <;> rfl

private theorem changeTask (base : KernelData) (f : Task → Task) : Keeps base (modifyCurrentTask f) := by
  intro c last v held ran
  obtain ⟨_, _, _, _, changed⟩ := run_modifyCurrentTask ran
  rw [changed]
  exact held.trans (.tables rfl)

/-- Exec completion: reparenting, exit cleanup, then a loader death or the image install and
the release of the old memory. -/
theorem execComplete (base : KernelData) (work : PendingExec) : Keeps base (Execve.complete work) := by
  unfold Execve.complete
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.current fun tid => ?_
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.task fun t => ?_
  apply inspect
  intro ctx held
  dsimp +zetaHave only
  split
  · exact KernelKeeps.stop (base := Edit base) _
  · refine KernelKeeps.seq (base := Edit base) (put ?_) fun _ => ?_
    · have rep : FsContextNotify.resources (if tid == t.process.leaderTid then ctx.kernel else
          ctx.kernel.reparentChildren (ctx.kernel.childrenOf tid) (some t.process.leaderTid)) =
          FsContextNotify.resources ctx.kernel := by
        split
        · rfl
        · exact reparentChildren ..
      exact held.trans (.tables rep)
    refine KernelKeeps.seq (base := Edit base) (ExitCleanup.cleanup (I := Edit base) _ _ _) fun _ => ?_
    refine KernelKeeps.seq (base := Edit base) (changeTask base _) fun _ => ?_
    cases work with
    | killed file _ => exact execFatal base file
    | install file executable input choice layout stackLimit interpreter =>
      refine KernelKeeps.seq (base := Edit base) (read (reads_readIfNext _)) fun failed => ?_
      split
      · exact execFatal base file
      · apply inspect
        intro next saved
        refine KernelKeeps.seq (base := Edit base) (read Walk.Reads.table) fun files => ?_
        refine KernelKeeps.seq (base := Edit base) KernelKeeps.process fun process => ?_
        refine KernelKeeps.seq (base := Edit base) KernelKeeps.task fun current => ?_
        refine released (fun k rd => ?_) (KernelKeeps.ret _)
        refine saved.trans (Edit.trans ?_ (.release (KernelData.releaseDepartedE_of_ok rd)))
        exact Edit.install layout executable input choice (some file, interpreter) _ rfl rfl rfl rfl rfl rfl rfl rfl

/-- `finishExec` is stack growth around the exec completion of the pending exec. -/
theorem finishExec : ∃ body : SysM Outcome, Syscalls.finishExec = growingStacks body ∧ ∀ base, Keeps base body := by
  refine ⟨_, rfl, fun base => ?_⟩
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.getState fun _ => ?_
  refine KernelKeeps.seq (base := Edit base) KernelKeeps.current fun _ => ?_
  split
  · exact execComplete base _
  · exact KernelKeeps.stop (base := Edit base) _

end ProvableZdr.Gate.Proof.Pid1Entries.FsContextExit
