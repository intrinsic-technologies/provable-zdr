import ProvableZdr.Gate.Contracts.Socket.Keeps.LowCommon
import ProvableZdr.Gate.LinuxLemmas.Execve

namespace ProvableZdr.Gate.Proof.SocketReply.High
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls Files SocketKeep Low.IO

theorem retry {α} {op : SysM α} (safe : KeepsAct op) : KeepsAct (growingStacks op) := by
  intro ctx val last old ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = k at ran old
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · apply ih _ _ _ ran
        unfold StackGrowth.grow
        split <;> exact old
      · contradiction
    · rename_i v mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact safe (next := mid) old ok
    · contradiction

theorem returning {n : Nat} {body : RawArguments → SysM (BitVec 64)}
    (which : catalog.lookup (BitVec.ofNat 64 n) = some (Handler.returning body))
    (keep : ∀ raw, KeepsAct (body raw)) : ExecuteKeeps n :=
  Low.IO.dispatch which (fun raw => finalMap (keep raw))

theorem currentTask (f : Task → Task) : KeepsAct (modifyCurrentTask f) := by
  unfold modifyCurrentTask
  repeat' first | (apply sameUpdate <;> intro k <;> rfl) | io_step

theorem setTid (a) : KeepsAct (SetTidAddress.execute a) := by
  unfold SetTidAddress.execute
  repeat' first | with_reducible apply currentTask | io_step

macro "high_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Low.IO.read Low.readProcess
  | with_reducible apply Low.IO.read (Walk.Reads.readBytes ..)
  | with_reducible apply Low.IO.copyBytes
  | with_reducible apply Low.IO.copiedCount
  | with_reducible apply Low.IO.readTime
  | with_reducible apply Low.IO.required
  | with_reducible apply Low.IO.returns
  | with_reducible apply currentTask
  | (apply SocketKeep.KeepsAct.modifyKernel; intro k old; exact old)
  | (apply SocketKeep.KeepsAct.modifyKernel; intro k old; exact old.modifyProcess _ _ (fun _ => rfl))
  | with_reducible refine SocketKeep.KeepsAct.forIn_list _ _ _ (fun _ _ => ?_)
  | io_step)

theorem clockBody (a) : KeepsAct (Time.ClockGettime.execute a) := by
  have clock (id) : KeepsAct ((privconst% LinuxUser.Syscalls.Time.ClockGettime
      LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
    repeat' high_step
  have choice (c) : KeepsAct (Time.ClockGettime.Choice.read c) := by
    unfold Time.ClockGettime.Choice.read; repeat' high_step
  unfold Time.ClockGettime.execute
  repeat' first | with_reducible apply clock | with_reducible apply choice | high_step

theorem sleepBody (a) : Final (Time.Nanosleep.execute a) := by
  unfold Time.Nanosleep.execute Time.deadlineIn readUserTimeSpec
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' high_step

set_option maxHeartbeats 1000000 in
/-- `Exit.group` (lean-x86) reads a `YieldChoice` and the last resource holder
(`LastHolderChoice`) from the answers before it runs the members' stages. -/
theorem groupBody (status) : Final (Exit.group status) := by
  have yielded : KeepsAct Exit.YieldChoice.read := by
    unfold Exit.YieldChoice.read; repeat' high_step
  have holder (external holders) : KeepsAct (Exit.LastHolderChoice.read external holders) := by
    unfold Exit.LastHolderChoice.read; repeat' high_step
  unfold Exit.group
  repeat' first
    | with_reducible apply checkInit
    | with_reducible apply commitGroup
    | with_reducible apply runStages
    | with_reducible exact yielded
    | with_reducible apply holder
    | exact finalPure .exits ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    | high_step

theorem pipeBody (addr flags) : KeepsAct (Pipe.create addr flags) := by
  have reserve (t n c m) : KeepsAct (LinuxUser.Syscalls.Files.DescriptorReservationChoice.read t n c m) := by
    unfold LinuxUser.Syscalls.Files.DescriptorReservationChoice.read
    repeat' high_step
  have allocation : KeepsAct Pipe.Allocation.read := by
    unfold Pipe.Allocation.read; repeat' high_step
  unfold Pipe.create
  repeat' first
    | with_reducible apply reserve
    | with_reducible exact allocation
    | with_reducible apply Low.IO.limit
    | high_step


set_option maxHeartbeats 1100000 in
theorem killBody (raw) : Final (Kill.execute raw) := by
  have discardStop (pid sig) : KeepsAct (SendSignal.discardInitStop pid sig) := by
    unfold SendSignal.discardInitStop
    repeat' high_step
    rename_i ctx old
    apply KeepsAct.setKernel
    exact old.modifyProcess pid (fun p => {p with sharedPending := p.sharedPending.filter (fun info => info.number != Signal.SIGCONT)}) (fun _ => rfl)
  have external (signal known capable) : KeepsAct (Kill.ExternalChoice.read? signal known capable) := by
    unfold Kill.ExternalChoice.read?; repeat' high_step
  unfold Kill.execute SendSignal.action SendSignal.ignored SendSignal.queueEntry SendSignal.killCaller
  repeat' first
    | with_reducible apply external
    | (apply KeepsAct.setKernel; apply Kept.modifyProcess
       · apply Kept.wakeForSignal; assumption
       · intro p; rfl)
    | with_reducible apply Low.IO.fatal
    | with_reducible apply discardStop
    | high_step


set_option maxHeartbeats 1400000 in
theorem limitBody (a) : KeepsAct (Prlimit64.execute a) := by
  have choice (args target newRead) : KeepsAct (Prlimit64.Choice.read args target newRead) := by
    unfold Prlimit64.Choice.read; repeat' high_step
  have fault (n bound) : KeepsAct (checkShortCopyFault n bound) := by
    unfold checkShortCopyFault
    repeat' high_step
  have stored (k : KernelData) (addr pair count) (old : Kept k) :
      KeepsAct (Prlimit64.storePair k addr pair count) := by
    unfold Prlimit64.storePair
    repeat' first
      | (apply effect; exact old)
      | (apply effect; apply copy old; assumption)
      | exact KeepsAct.setKernel _ old
      | with_reducible apply fault
      | high_step
  unfold Prlimit64.execute
  repeat' first
    | (apply effect; first | assumption | exact Kept.modifyProcess (by assumption) _ _ (fun _ => rfl))
    | (apply stored; first | assumption | exact Kept.modifyProcess (by assumption) _ _ (fun _ => rfl))
    | with_reducible apply choice
    | high_step

set_option maxHeartbeats 1300000 in
theorem waitBody (raw) : Final (Wait4.execute raw) := by
  have usage : KeepsAct (LinuxUser.Syscalls.Wait4.UsageChoice.read) := by
    unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
    extract_lets counter
    have safe : KeepsAct counter := by unfold counter; repeat' high_step
    repeat' first | exact safe | with_reducible refine KeepsAct.bind ?_ (fun _ => ?_) | with_reducible apply KeepsAct.pure
  have dump : KeepsAct LinuxUser.Syscalls.Wait4.DumpChoice.read := by
    unfold LinuxUser.Syscalls.Wait4.DumpChoice.read
    repeat' high_step
  have status (c s) : KeepsAct ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) c s) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
    repeat' first | with_reducible exact dump | high_step
  unfold Wait4.execute
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  repeat' first
    | with_reducible apply Low.IO.selectChildKept
    | with_reducible apply Low.IO.store32
    | with_reducible exact usage
    | with_reducible apply status
    | (apply KeepsAct.setKernel; apply Kept.modifyProcess
       · apply Kept.reapProcess; assumption
       · intro p; rfl)
    | high_step

theorem archBody (option arg) : KeepsAct (ArchPrctl.execute option arg) := by
  have failed (addr n) : KeepsAct (failStore addr n) :=
    sameUpdate _ (fun k => (Files.failed_store_frame k _ _).sockets)
      (fun k => (Quiet.failedStore k _ _).processes)
  have put (addr value) : KeepsAct (putUser addr value) := by
    unfold putUser
    repeat' first
      | (apply KeepsAct.setKernel; apply copy <;> assumption)
      | with_reducible apply failed
      | high_step
  have storeChoice : KeepsAct ArchPrctl.StoreChoice.read := by
    unfold ArchPrctl.StoreChoice.read; repeat' high_step
  have store (addr value) : KeepsAct (ArchPrctl.store addr value) := by
    unfold ArchPrctl.store
    repeat' first
      | with_reducible apply put
      | with_reducible apply failed
      | with_reducible exact storeChoice
      | high_step
  have shstk (opt val) : KeepsAct (ArchPrctl.shstkPrctl opt val) := by
    unfold ArchPrctl.shstkPrctl
    repeat' first | with_reducible apply store | high_step
  have entry : KeepsAct getEntryContext := by
    unfold getEntryContext getSyscallEntry
    repeat' high_step
  have changeEntry (f) : KeepsAct (modifyEntryContext f) := by
    unfold modifyEntryContext
    refine KeepsAct.bind entry (fun old => KeepsAct.bind ?_ (fun _ => currentTask _))
    intro ctx v next kept ran
    cases eq : f old with
    | error e => rw [eq] at ran; cases ran
    | ok c => rw [eq] at ran; cases ran; exact kept
  unfold ArchPrctl.execute ArchPrctl.getBase
  repeat' first
    | with_reducible apply changeEntry
    | with_reducible exact entry
    | with_reducible apply store
    | with_reducible apply shstk
    | high_step

def Admissible (p : Process) : Prop := ∀ sig,
  (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN

theorem insertGroup {k u : KernelData} {id p} (old : Kept k) (action : Admissible p)
    (sockets : u.sockets = k.sockets) (table : u.processes = k.processes.insert id p) : Kept u := by
  refine ⟨protocols_of_sockets old.1 sockets, fun pid proc found => ?_⟩
  change u.processes[pid]? = some proc at found
  rw [table, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact action
  · exact old.2 pid proc found

private theorem processActions : Low.IO.Post Admissible getProcess := by
  intro ctx last val old ran
  unfold getProcess at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> try contradiction
  rename_i p found
  cases ran
  obtain ⟨t, _, hp⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨old, old.2 t.process _ hp⟩

set_option maxHeartbeats 1200000 in
theorem forkBody : KeepsAct Fork.execute := by
  let a : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change KeepsAct (Clone.execute a)
  have flag (f : BitVec 32) (h : BitVec.ofNat 32 Signal.SIGCHLD &&& f = 0) :
      a.has f = false := by simp [a, Clone.Arguments.has, h]
  simp only [Clone.execute, show a.isFork = true by decide, show (a.flags &&& ~~~Clone.modeledFlags != 0) = false by decide,
    show (a.stack != 0) = false by decide, flag Clone.CLONE_THREAD (by decide),
    flag Clone.CLONE_SIGHAND (by decide), flag Clone.CLONE_PARENT (by decide),
    flag Clone.CLONE_SETTLS (by decide), flag Clone.CLONE_PARENT_SETTID (by decide),
    flag Clone.CLONE_VM (by decide), flag Clone.CLONE_FILES (by decide), flag Clone.CLONE_FS (by decide),
    flag Clone.CLONE_CHILD_SETTID (by decide), flag Clone.CLONE_CHILD_CLEARTID (by decide),
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  have fs : KeepsAct getFsContext := by unfold getFsContext; repeat' high_step
  have entry : KeepsAct getSyscallEntry := by unfold getSyscallEntry; repeat' high_step
  have choice (k a files) : KeepsAct (Clone.Choice.read k a files) := by
    unfold Clone.Choice.read; repeat' high_step
  repeat' first
    | with_reducible refine afterPost processActions (fun p valid => ?_)
    | with_reducible exact fs
    | with_reducible exact entry
    | with_reducible apply choice
    | (intro ctx v last kept ran; cases ran; exact kept)
    | high_step
  -- The fork installs the new group over the kernel of the latest `get`, the latest `Kept`.
  all_goals
    apply KeepsAct.setKernel
    have kept := ‹Kept _›
    refine insertGroup kept ?_ rfl rfl
    exact valid

private abbrev ExecPost := Low.IO.Post (fun out : Outcome => ∀ context fp, out ≠ .restores context fp)

private theorem execGet (f : Context → SysM Outcome) (next : ∀ ctx, Kept ctx.kernel → ExecPost (f ctx)) :
    ExecPost (get >>= f) := fun {ctx _ _} old ran =>
  next ctx old old (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem execFinal {act} (safe : Final act) : ExecPost act := by
  intro ctx last val old ran
  obtain ⟨kept, head, _⟩ := safe old ran
  exact ⟨kept, head⟩

private theorem execDeath (file) : ExecPost ((privconst% LinuxUser.Syscalls.Execve
    LinuxUser.Syscalls.Execve.fatal) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  apply execFinal
  repeat' first
    | with_reducible apply Low.IO.fatal
    | (apply KeepsAct.modify; intro ctx old; exact old)
    | (apply KeepsAct.modifyKernel; intro k old; unfold KernelData.clearUnkillable; split
       · exact old.modifyProcess _ _ (fun _ => rfl)
       · exact old)
    | high_step

private theorem readsKeeps {α : Type} {op : SysM α} (reads : LinuxLemmas.Execve.Reads op) : KeepsAct op :=
  fun kept ran => reads ran ▸ kept

set_option maxHeartbeats 1000000 in
/-- `setresuid`/`setresgid` (lean-x86) read the ID map (`require`), the pending allocation error
(`peekError?`) and an error answer before they install the credentials on the caller. -/
theorem setresid (kind raw) : KeepsAct (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> repeat' first
    | with_reducible exact readsKeeps LinuxLemmas.Execve.Reads.peekError
    | high_step

/-- `Execve.PeerOrderChoice.readFrom` (private) only reads answers. -/
private theorem peerOrderFrom (peers : List Tid) (count : Nat) : ∀ ordered remaining permutes,
    LinuxLemmas.Execve.Reads ((privconst% LinuxUser.Syscalls.Execve
      LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom) peers count ordered remaining permutes) := by
  induction count with
  | zero =>
    intro ordered remaining permutes
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom))))
    exact LinuxLemmas.Execve.Reads.ret _
  | succ count ih =>
    intro ordered remaining permutes
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.PeerOrderChoice.readFrom))))
    refine LinuxLemmas.Execve.Reads.bind LinuxLemmas.Execve.Reads.answer (fun a => ?_)
    repeat' first
      | exact ih _ _ _
      | exact LinuxLemmas.Execve.Reads.stop _
      | split
      | dsimp only

/-- The peer order of an exec's de-threading only reads answers. -/
private theorem peerOrderReads (peers : List Tid) :
    LinuxLemmas.Execve.Reads (Execve.PeerOrderChoice.read peers) := by
  unfold Execve.PeerOrderChoice.read
  exact peerOrderFrom peers _ _ _ _

private theorem peerSchedule (caller peers) : KeepsAct ((privconst% LinuxUser.Syscalls.Execve
    LinuxUser.Syscalls.Execve.runPeerSchedule) caller peers) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.runPeerSchedule))))
  repeat' first
    | with_reducible exact readsKeeps (LinuxLemmas.Execve.Reads.map _ (peerOrderReads _))
    | with_reducible apply Low.IO.runStages
    | high_step

private theorem departPeers (peers : List (Tid × Task)) (k : KernelData) (old : Kept k) :
    Kept (peers.foldl (fun u (tid, t) => Exit.beginThread u tid t (.exited 0) false) k) := by
  induction peers generalizing k with
  | nil => exact old
  | cons item peers ih => exact ih _ (beginThread k _ _ _ _ old)

/-- Exec's install releases the departed caller with `setReleased` (lean-x86): from a
kept kernel the released one is kept. -/
private theorem execInstall {β : Type} {P : β → Prop} (k : KernelData) (departed : List Task)
    (old : Kept k) {f : Unit → SysM β} (next : ∀ a, Low.IO.Post P (f a)) :
    Low.IO.Post P (liftM ((k.releaseDeparted departed).mapError Stop.gap) >>= fun released =>
      setReleased released >>= f) := by
  intro _ _ _ held ran
  rw [← bind_assoc] at ran
  exact postAct (releaseEmit k departed old) next held ran

set_option maxHeartbeats 1400000 in
private theorem execComplete (work) : ExecPost (Execve.complete work) := by
  have assign (k : KernelData) (caller leader : Tid) (pid : ProcessId) (old : Kept k) :
      Kept ((if caller == leader then k else k.reparentChildren (k.childrenOf caller) (some leader)).modifyProcess
        pid (fun p => {p with exitedLeader := none, signalTarget := none})) := by
    refine Kept.modifyProcess ?_ pid (fun p => {p with exitedLeader := none, signalTarget := none}) (fun _ => rfl)
    split
    · exact old
    · exact old.reparentChildren _ _ _
  unfold Execve.complete
  repeat' first
    | with_reducible apply execDeath
    | with_reducible refine postBind (execDeath _) (fun _ h => postPure _ h)
    | with_reducible refine execInstall _ _ ?_ (fun _ => ?_)
    | (apply postPure; intro context fp eq; cases eq)
    | with_reducible apply postThrow
    | with_reducible refine execGet _ (fun ctx kept => ?_)
    | with_reducible apply postBranch
    | with_reducible refine postAct ?_ (fun _ => ?_)
    | with_reducible apply Low.IO.cleanup
    | with_reducible exact readsKeeps (LinuxLemmas.Execve.Reads.readIfNext _)
    | (apply KeepsAct.setKernel; exact assign _ _ _ _ (by assumption))
    | high_step
  all_goals
    refine insertGroup kept ?_ rfl rfl
    intro sig
    exact Files.after_exec_actions {} _ sig
/-- `ExecPost` read as `LinuxLemmas.Execve.Outcomes`: from a kept kernel, a successful run ends kept in
an outcome that restores no frame. -/
private abbrev ExecT : Outcome → KernelData → Prop :=
  fun out k => Kept k ∧ ∀ context fp, out ≠ .restores context fp

private theorem execRet {out : Outcome} (safe : ∀ context fp, out ≠ .restores context fp) :
    LinuxLemmas.Execve.Outcomes Kept ExecT (pure out) := by
  rintro ctx _ _ held ⟨⟩
  exact ⟨held, safe⟩

private theorem execAct {α : Type} {x : SysM α} {f : α → SysM Outcome} (one : KeepsAct x)
    (next : ∀ a, LinuxLemmas.Execve.Outcomes Kept ExecT (f a)) :
    LinuxLemmas.Execve.Outcomes Kept ExecT (x >>= f) :=
  postAct (P := fun out : Outcome => ∀ context fp, out ≠ .restores context fp) one next

private theorem execRefuse (failure : Loader.Failure) :
    LinuxLemmas.Execve.Outcomes Kept ExecT (LinuxLemmas.Execve.refuse failure) := by
  intro ctx last out held ran
  exact LinuxLemmas.Execve.Outcomes.refuse_at (T := ExecT) (k := ctx.kernel)
    (fun _ => ⟨held, fun _ _ => nofun⟩) failure rfl ran

private theorem execCompleteAt (work) : LinuxLemmas.Execve.Outcomes Kept ExecT (Execve.complete work) :=
  execComplete work

private theorem execPrepare (peers : List (Tid × Task)) (caller item) : KeepsAct (modifyKernel (fun k =>
    let changed := peers.foldl (fun k (tid, t) => Exit.beginThread k tid t (.exited 0) false) k
    { changed with pendingExecs := changed.pendingExecs.insert caller item })) := by
  apply KeepsAct.modifyKernel
  intro k old
  exact (departPeers peers k old).same rfl rfl

set_option maxHeartbeats 8000000 in
/-- The new `Execve.execute` (lean-x86) walked step by step for any caller: its reads keep the
kernel, its task writes and the peers' departure keep `Kept`, and `complete` is `execComplete`. -/
private theorem execBody (raw) : ExecPost (Execve.execute raw) := by
  have walk : LinuxLemmas.Execve.Outcomes Kept ExecT (Execve.execute raw) := by
    unfold Execve.execute
    repeat' first
      | ((with_reducible refine execRet ?_); intro context fp eq; cases eq)
      | with_reducible apply LinuxLemmas.Execve.Outcomes.stop
      | with_reducible apply LinuxLemmas.Execve.Outcomes.stop_bind
      | with_reducible exact execCompleteAt _
      | execve_jp
      | execve_let
      | with_reducible exact execRefuse _
      | with_reducible refine execAct (currentTask _) (fun _ => ?_)
      | with_reducible refine execAct (execPrepare _ _ _) (fun _ => ?_)
      | with_reducible refine execAct (peerSchedule _ _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.task (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.current (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.peekError (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.pathAllocation (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.checkUserString ..) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.space (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.process (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.require ..) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.ret _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.reads_openExecutable _ _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.reads_input ..) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.discard (LinuxLemmas.Execve.Reads.requireThat ..)) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.readIfNext _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.interpreterOpenFailure (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind (LinuxLemmas.Execve.Reads.choice _) (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.reads_bind LinuxLemmas.Execve.Reads.yieldChoice (fun _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.getContext _ (fun _ _ => ?_)
      | with_reducible refine LinuxLemmas.Execve.Outcomes.branch _ _ _ (fun _ => ?_) (fun _ => ?_)
      | (try dsimp (config := { zeta := false }) only) <;> split
  intro ctx last val old ran
  exact walk old ran

theorem execve (raw) : Low.IO.Post (fun out : Outcome => ∀ ctx fp, out ≠ .restores ctx fp)
    (growingStacks (Execve.execute raw)) := by
  intro ctx last out old ran
  refine Contracts.Attempt.growing_stacks_post (Execve.execute raw) Kept
    (fun o k => Kept k ∧ ∀ ctx fp, o ≠ .restores ctx fp)
    (fun _ _ _ kept body => execBody raw kept body) ?_ old ran
  intro k id start count perm kind kept
  unfold StackGrowth.grow
  split <;> exact kept

end ProvableZdr.Gate.Proof.SocketReply.High
