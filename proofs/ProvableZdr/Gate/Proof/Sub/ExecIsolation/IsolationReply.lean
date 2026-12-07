import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationPlain
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationStep
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidDevices
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.HandlerStorage
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentOpen
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

/-! # `Pid1ReplyIsolation`: a reply to PID 1 keeps `KernelFrame.ParentIsolation`

Used inside the induction (an `InvariantExtra` field): no `Machine.Invariant`,
`Invariant.sourceFacts` or `Row.holds` in this file or its imports. The `Invariant` hypothesis of
the statement is used only through `inv.endpoint` (the kill target and the fork's call record).

Why a walk instead of reusing rows and `catalogHandlerFrames`: the catalog frames
(`Machine/Quiet/HandlerFrame.lean`) state only `TtyKept` and the handler tables, and the region
rows 10/11/12 are for calls PID 1 never makes; no frame states where PID 1's page-table entries
come from. So each of PID 1's handlers is walked with the property `IsoKeep`
(`IsolationPlain.lean`): the isolation, its page bounds, and a space 0 without file regions. No
new walk is written: the walks are the generic ones, instantiated at `IsoKeep`:

* `read`/`write` (0, 1): `ExactIO.dispatch`;
* `connect`, `wait4`, `clock_gettime`, `clock_nanosleep`, `getrandom` (42, 61, 228, 230, 318):
  The `RetryWalk` lemmas, through the dispatcher adapted from
  `Sub/KfFields/SpaceValidAdmin.lean:12-186`;
* `open`, `ioctl`, `kill`, `pipe2` (2, 16, 62, 293): adapted from
  `Sub/KfFields/SpaceValidDevices.lean:20-141`;
* `close`, `pause`, `socket` (3, 34, 41): `SameMemory.handler`;
* `mmap` (9): the measured arguments (`Pid1MmapArguments`) probe above the user range and the
  kernel is unchanged (adapted from `Sub/ChildExecPath/ParentMmap.lean`);
* `fork` (57): a negative return keeps the kernel; a positive one is the call record the statement
  excludes.

The completion of the call keeps the spaces, the files and the backing (`Stored`) and the task
spaces (`Completion.child`), adapted from `Sub/ChildExecPath/ParentRows.lean:8-23`. PID 1 is never
exiting or starting (`MachineInv`'s saved context and settled phase). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls Files.WriteActions.KernelKeeps Sub.ChildExecPath

local notation "IState" => Sub.KfFields.RetryWalk.State IsoKeep
local notation "IKeeps" => Sub.KfFields.RetryWalk.Keeps IsoKeep

/-! ## The retry state at `IsoKeep`

Adapted from `Sub/KfFields/SpaceValidAdmin.lean:12-35` (`start`, `growth`, `growing`, `task`). -/

theorem start {s : KernelState} (mi : MachineInv s) (old : IsoKeep s.external) : IState s.external :=
  ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩

theorem growth {k u : KernelData} (g : Grows k u) (h : IState k) : IState u :=
  g.induct_state h fun _ id a n r hit prev => by
    refine ⟨prev.1.grow hit, ?_⟩
    unfold StackGrowth.grow; split <;>
      exact ⟨⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩

theorem growing {α : Type} {op : SysM α} (keep : IKeeps op) : IKeeps (growingStacks op) :=
  fun h ran => stack_retries (Q := fun _ k => IState k) (fun grew inner => keep (growth grew h) inner) ran

private theorem task (f : Task → Task) (sid : ∀ t, (f t).space = t.space)
    (group : ∀ t, (f t).process = t.process) : IKeeps (modifyCurrentTask f) := by
  intro c last v held ran
  obtain ⟨id, t, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  refine ⟨held.1.setTask row (sid t), ⟨held.2.1.root,?_,held.2.1.actions⟩,
    ⟨held.2.2.1.files,held.2.2.1.vms⟩,held.2.2.2⟩
  rw [task?_setTask]
  split
  · subst id; simpa only [row, Option.map_some, group] using held.2.1.init
  · exact held.2.1.init

/-! ## connect, wait4, getrandom, clock_gettime

Adapted from `Sub/KfFields/SpaceValidAdmin.lean:37-106`. -/

private theorem wait (raw : RawArguments) : IKeeps (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact Sub.KfFields.RetryWalk.doWait (F := IsoKeep) _ _ _ _
    | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := IState)
    | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := IState)
    | with_reducible refine seq (stop _) (fun _ => ?_)
    | split

private theorem connect (args : Socket.Connect.Arguments) : IKeeps (Socket.Connect.execute args) := by
  intro c last out held ran
  apply Procs.ConnectCall.body_preserves (S := IState) (Q := fun _ k => IState k)
    (fun _ {_} h => h) _ (fun _ => Sub.KfFields.RetryWalk.block (F := IsoKeep) _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op
  exact Sub.KfFields.RetryWalk.tables (F := IsoKeep) h (sock := sock)

private theorem randomEffect {k : KernelData} {args bs result} (h : IState k)
    (ran : Getrandom.complete k args bs = some result) : IState result.kernel := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have ready : IState u := by unfold u; split <;> exact Sub.KfFields.RetryWalk.tables (F := IsoKeep) h
  unfold Getrandom.complete at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ran
  obtain ⟨_, _, rest⟩ := ran
  split at rest <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  · obtain ⟨_, _, rfl⟩ := rest
    exact ready
  · obtain ⟨next, copied, rfl⟩ := rest
    exact Sub.KfFields.RetryWalk.stores (F := IsoKeep) ready (.copy copied)

private theorem random (args : Getrandom.Arguments) : IKeeps (Getrandom.execute args) := by
  unfold Getrandom.execute
  repeat' first
    | (with_reducible apply effect; exact randomEffect (by assumption) (by assumption))
    | ((try dsimp only) <;> first
      | with_reducible exact Sub.KfFields.RetryWalk.read (F := IsoKeep) Walk.Reads.space
      | with_reducible exact Sub.KfFields.RetryWalk.read (F := IsoKeep) (Walk.Reads.fault ..)
      -- lean-x86: `readBytes` and `Choice.read` keep any kernel property (ProcessRandom).
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.ProcessRandom ProvableZdr.Gate.Proof.Procs.random_bytes) _
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.ProcessRandom ProvableZdr.Gate.Proof.Procs.random_choice) _ _
      | with_reducible apply Files.WriteActions.KernelKeeps.access (base := IState)
      | with_reducible refine Procs.action_inspect _ (fun _ saved => ?_)
      | with_reducible exact answer
      | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := IState)
      | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := IState)
      | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := IState)
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split)

private theorem clock (args : Time.ClockGettime.Arguments) : IKeeps (Time.ClockGettime.execute args) := by
  have readTime (cl : Clock) : IKeeps (Time.readTime cl) := by
    intro ctx last v h ran
    obtain ⟨_, eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]; exact Sub.KfFields.RetryWalk.tables (F := IsoKeep) h
  have write (addr bytes full) : IKeeps (writeUserBytes addr bytes full) :=
    fun h ran => Sub.KfFields.RetryWalk.write (F := IsoKeep) ran h
  have clockRead (id : Nat) : IKeeps
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    Sub.KfFields.RetryWalk.read (F := IsoKeep)
      ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) id)
  have account (pid : ProcessId) (f : Process → Process) (actions : ∀ p, (f p).signalActions = p.signalActions) :
      IKeeps (modifyKernel fun k => k.modifyProcess pid f) := by
    rintro _ _ _ h ⟨⟩
    exact ⟨h.1.tables rfl rfl rfl rfl, (Handled.modifyProcess _ pid f actions).ready h.2.1,
      ⟨h.2.2.1.files, h.2.2.1.vms⟩, h.2.2.2⟩
  have sample (v : Option Nat) : IKeeps (modifyCurrentTask fun t => {t with processCpuSample := v}) :=
    task (fun t => {t with processCpuSample := v}) (fun _ => rfl) (fun _ => rfl)
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`
  -- (as SpaceValidAdmin's `clock`).
  have choice (cl : Clock) : IKeeps (Time.ClockGettime.Choice.read cl) := by
    have discardAnswer : IKeeps (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | ((try dsimp only) <;> first
        | with_reducible exact getState
        | with_reducible exact answer
        | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := IState)
        | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := IState)
        | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := IState)
        | with_reducible refine seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' (try dsimp only) <;> first
    | with_reducible apply readTime | with_reducible apply clockRead | with_reducible apply choice
    | with_reducible apply write
    | with_reducible exact sample _
    | (with_reducible apply account; intro; rfl)
    | with_reducible exact Files.WriteActions.KernelKeeps.task
    | with_reducible exact process | with_reducible exact getState | with_reducible exact answer
    | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := IState)
    | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := IState)
    | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := IState)
    | with_reducible refine seq ?_ (fun _ => ?_) | split

/-! ## open, ioctl, kill, pipe2

Adapted from `Sub/KfFields/SpaceValidDevices.lean:11-84`; the open effect's cases follow
`Machine/Quiet/Handlers/SealOpen.lean:100-170` (`SealKept.createRegular`, `SealKept.openEffect`). -/

private theorem install_free {k : KernelData} (old : VM.NoKvm k) (table fd f flag)
    (safe : ∀ o, f.target ≠ .driver (.kvm o)) : VM.NoKvm (k.installOpenFile table fd f flag) := by
  refine ⟨?_,old.vms⟩
  intro id opened got
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got; exact safe
  · exact old.files _ _ got

theorem IsoKeep.install {k : KernelData} (h : IsoKeep k) (table fd f flag) :
    IsoKeep (k.installOpenFile table fd f flag) :=
  h.tables rfl rfl rfl rfl

theorem IsoKeep.createRegular {k : KernelData} (h : IsoKeep k) (parent : FileId) (name : List UInt8)
    (md : FileMetadata) (file : FileId) :
    IsoKeep { k with fileSystem := k.fileSystem.createRegular parent name md file } :=
  h.step (ParentFileMemory.createRegular k parent name md file).pages rfl

private theorem openEffect {k rs req} (h : IsoKeep k) (choice : Syscalls.Files.Open.Choice k rs req) :
    IsoKeep (Syscalls.Files.Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res path cop file md hlookup hafter target openedK hopen =>
    obtain rfl := Files.open_target_kernel hopen
    simp only [Syscalls.Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact (h.truncateFile _ _ _).install _ _ _ _
    · exact h.install _ _ _ _
  | created res path cop parent name pmd hlookup inode hfresh =>
    simp only [Syscalls.Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    exact (h.createRegular _ _ _ _).install _ _ _ _
  | failed err why =>
    simp only [Syscalls.Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.kernelAfterFailure))))
    cases why with
    | createdAfterLookup _ _ _ parent name pmd _ inode _ _ _ =>
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
      exact h.createRegular _ _ _ _
    | truncation _ _ _ file _ _ _ _ _ st =>
      cases st with
      | unchanged => exact h
      | sizeChanged => exact h.truncateFileContents file 0
    | _ => exact h

private theorem opened {s : KernelState} {raw answers r} (mi : MachineInv s) (old : IsoKeep s.external)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) : IsoKeep r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Syscalls.Files.Open.execute (.decode a))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  apply stack_retries (Q := fun _ k => IsoKeep k) _ body
  intro ctx l v grew inner
  obtain ⟨rs, choice, _,actual,_⟩ := Files.open_run_effect (request := (Syscalls.Files.Open.Arguments.decode raw).toRequest) inner
  rw [actual]; exact openEffect (grew.induct_state old fun _ _ _ _ _ hit prev => prev.grow hit) choice

private theorem nsm (command addr : BitVec 64) : IKeeps (Nsm.ioctl command addr) := by
  have record (request) : IKeeps
      (modifyKernel fun k => {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) := by
    rintro _ _ _ h ⟨⟩; exact Sub.KfFields.RetryWalk.tables (F := IsoKeep) h
  have wr (p bytes full) : IKeeps (writeUserBytes p bytes full) :=
    fun h ran => Sub.KfFields.RetryWalk.write (F := IsoKeep) ran h
  have rd (a n) : IKeeps (readUserBytes a n) :=
    Sub.KfFields.RetryWalk.read (F := IsoKeep) (Walk.Reads.readBytes a n)
  -- lean-x86: ioctl reads the device's response as an `Nsm.Choice` (as ProcessIoctl).
  have choice (capacity) : IKeeps (Nsm.Choice.read capacity) := by
    unfold Nsm.Choice.read
    repeat' (try dsimp only) <;> first
      | with_reducible exact answer
      | with_reducible apply ret (base := IState)
      | with_reducible apply stop (base := IState)
      | with_reducible apply branch (base := IState)
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split
  unfold Nsm.ioctl
  repeat' (try dsimp only) <;> first
    | with_reducible exact choice _
    | with_reducible exact rd _ _
    | with_reducible exact wr _ _ _
    | with_reducible exact record _
    | with_reducible exact answer
    | with_reducible apply ret (base := IState)
    | with_reducible apply stop (base := IState)
    | with_reducible apply branch (base := IState)
    | with_reducible refine seq ?_ (fun _ => ?_)
    | split

private abbrev KillState (k : KernelData) := IsoKeep k ∧ VM.NoKvm k

private theorem kill {k u : KernelData} {group tid} (old : KillState k)
    (changed : Contracts.Sink.ChildKillEffect k group tid u) : KillState u := by
  have process {a : KernelData} (h : KillState a) (id : ProcessId) (f : Process → Process) :
      KillState (a.modifyProcess id f) :=
    ⟨h.1.step (PageStep.modifyProcess _ _ _) rfl, h.2.files, h.2.vms⟩
  have task {a : KernelData} (h : KillState a) (id : Tid) :
      KillState (a.modifyTask id fun t => {t with sharedSignalWake := true}) :=
    ⟨h.1.step (PageStep.modifyTask _ _ _ (fun _ => rfl)) rfl, h.2.files, h.2.vms⟩
  have wake : KillState (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact old
    split
    · exact task old _
    · split <;> try exact old
      exact task (process old _ _) _
  cases changed with
  | unchanged => exact old
  | queued => exact process wake _ _
  | committed => exact process (process wake _ _) _ _

/-! ## The handlers -/

/-- PID 1's call numbers outside `close`, `pause`, `socket`. -/
private theorem pid1_numbers {n : Nat} (allowed : n ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318])
    (admin : n ∉ [3,33,34,41,117,119]) : n ∈ [0,1,2,9,16,42,57,61,62,228,230,293,318] := by
  revert admin
  exact (by decide : ∀ n ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat),
    n ∉ [3,33,34,41,117,119] → n ∈ [0,1,2,9,16,42,57,61,62,228,230,293,318]) _ allowed

/-- Every handler PID 1 runs keeps `IsoKeep`, except a fork that creates a child, which the call
record shows. -/
theorem pid1_handler {h s w answers u es r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (margs : Sub.PhaseWindows.Pid1MmapArguments s.external) (old : IsoKeep s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (noFork : ∀ args (tid : Tid), (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩ → ¬ 1 < tid.val)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    IsoKeep r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have source := start mi old
  have free {k} (g : IState k) := g.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row phase
  have allowed := regs.1.allowed
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33,34,41,117,119]
  · obtain ⟨same, pages⟩ := SameMemory.handler mi call admin ran
    exact old.step pages (by change r.kernel.spaces.get? ⟨0⟩ = s.external.spaces.get? ⟨0⟩; rw [same.spaces])
  have cases_ := pid1_numbers allowed admin
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases_
  rcases cases_ with n|n|n|n|n|n|n|n|n|n|n|n|n
  · exact Sub.PhaseWindows.ExactIO.dispatch (F := IsoKeep) mi old call (by rw [n]; decide) ran
  · exact Sub.PhaseWindows.ExactIO.dispatch (F := IsoKeep) mi old call (by rw [n]; decide) ran
  · exact opened mi old ((BitVec.eq_of_toNat_eq n : Engine.syscallNumber call.entry.context = 2) ▸ ran)
  · -- mmap: adapted from `Sub/ChildExecPath/ParentMmap.lean:9-24`
    have nr : Engine.syscallNumber call.entry.context = 9 := BitVec.eq_of_toNat_eq n
    have args := margs call pending nr
    rw [nr] at ran
    suffices same : r.kernel = s.external by rw [same]; exact old
    apply Walk.dispatch_noKvm (R := fun k => k = s.external) (fun eq => eq ▸ mi.pid1.noKvm)
      (handler := Handler.returning fun a => Memory.Mmap.execute (.decode a)) rfl _ ran
    intro last out body
    obtain ⟨_,raw',_⟩ := Walk.returning_run body
    change (Memory.Mmap.execute (Memory.Mmap.Arguments.decode (Engine.syscallArguments call.entry.context))).run _ = _ at raw'
    rw [args] at raw'
    exact gate_mmap_body raw'
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := ioctlSite mi call nr
    rw [nr] at ran
    suffices frame : IState r.kernel from frame.1
    apply Walk.dispatch_noKvm (fun h : IState _ => h.2.2.1)
      (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
    intro last out body
    apply stack_retries (Q := fun _ k => IState k) _ body
    intro c last out grew raw'
    have atFd := grew.induct_state site (fun _ id a n m _ h => h.grow id a n m.permissions m.kind)
    obtain ⟨v,rfl,same | ⟨ctx,eq,inner⟩⟩ := Transfers.ioctl_result _ atFd raw'
    · exact same ▸ growth grew source
    · exact nsm _ _ (eq ▸ growth grew source) inner
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : IState r.kernel from frame.1
    apply Walk.dispatch_noKvm free (handler := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl _ ran
    exact fun body => growing (connect _) source body
  · -- fork
    have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq n
    obtain ⟨v₁, last₁, _, raw₁, seen, bounds, _⟩ := Extra.ChildTrack.fork_return_state inv mi pending nr step
    rcases bounds with neg | ⟨pos, _⟩
    · have keeps := fork_nonpositive_keeps_kernel call.selected (Int.le_of_lt neg) raw₁
      rw [nr] at ran
      have present : last₁.kernel.currentTask?.isSome = true := by
        rw [keeps]
        simp only [KernelData.currentTask?, call.selected, Option.bind_some]
        exact call.present
      have referenced : last₁.kernel.allKvmReferenced = true := keeps ▸ mi.pid1.noKvm.allKvmReferenced
      rw [(fork_dispatch_kernel raw₁ referenced present ran).2, keeps]
      exact old
    · exfalso
      have hv : Int.ofNat v₁.toInt.toNat = v₁.toInt := Int.toNat_of_nonneg (by omega)
      exact noFork _ ⟨v₁.toInt.toNat⟩
        (by simpa only [hv] using seen)
        (by show 1 < v₁.toInt.toNat; omega)
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : IState r.kernel from frame.1
    apply Walk.dispatch_noKvm free (handler := fun a => growingStacks (Wait4.execute a)) rfl _ ran
    exact fun body => growing (wait _) source body
  · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    suffices frame : KillState r.kernel from frame.1
    apply Walk.dispatch_noKvm (R := KillState) (fun h => h.2) (handler := Kill.execute) rfl _ ran
    intro last out body
    obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv call nr body
    exact kill ⟨old, mi.pid1.noKvm⟩ effect
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : IState r.kernel from frame.1
    exact Walk.returning_noKvm source free (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock _)) ran
  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : IState r.kernel from frame.1
    apply Walk.dispatch_noKvm free (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    have keep : IKeeps (Time.Nanosleep.execute (.decode raw)) :=
      Files.NanosleepReturn.body_preserves (S := IState) (.decode raw) (Sub.KfFields.RetryWalk.block (F := IsoKeep))
        (task (fun t => {t with restartBlock := none}) (fun _ => rfl) (fun _ => rfl))
        (fun h _ => Sub.KfFields.RetryWalk.tables (F := IsoKeep) h)
    intro last out body
    exact growing keep source body
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : IState r.kernel from frame.1
    apply Walk.returning_noKvm source free
      (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ ran
    apply growing
    refine Procs.pipe_body_preserves (S := IState) (owns := fun _ => True) _ _ (fun _ _ => trivial) ?_ ?_ ?_
    · intro ptr bytes full ctx last value h ran; exact Sub.KfFields.RetryWalk.write (F := IsoKeep) ran h
    · rintro table _ fd id status flag _ _ _ h ⟨⟩
      exact Sub.KfFields.RetryWalk.tables (F := IsoKeep) h (free := install_free h.2.2.1 _ _ _ _ (fun _ eq => nomatch eq))
    · rintro id _ _ _ h ⟨⟩
      exact Sub.KfFields.RetryWalk.tables (F := IsoKeep) h
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    suffices frame : IState r.kernel from frame.1
    exact Walk.returning_noKvm source free (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random _)) ran

/-! ## The completion and the claim -/

/-- A reply to PID 1 outside a successful child-creating fork preserves parent isolation. -/
theorem pid1ReplyIsolation : Sub.PhaseWindows.Pid1ReplyIsolation := by
  intro h s w answers u es inv mi pk margs cur iso step noFork
  have old : IsoKeep s.external := ⟨⟨iso, mi.peerPages.2⟩, .of_prefix pk⟩
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ after =>
    obtain rfl := Option.some.inj ((pendingSyscall_lookup call).1.symm.trans cur)
    have handler := pid1_handler inv mi margs old step noFork call pending ran
    exact ((Sub.CatalogFrames.PageRows.completion_keeps stored after.child).apply handler.1).1
  | exit _ current found phase =>
    obtain rfl := Option.some.inj (current.symm.trans cur)
    have saved := mi.pid1Ctx.2 _ found
    have settled := (mi.pid1.settled _ found).phase
    rw [phase] at saved settled
    first | exact saved.elim | exact settled.elim
  | start _ found phase => exact (pk.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
