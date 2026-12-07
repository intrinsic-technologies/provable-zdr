import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun
import ProvableZdr.Gate.Proof.Machine.ChildHandlers
import ProvableZdr.Gate.Proof.Machine.HandlerTasks
import ProvableZdr.Gate.Proof.Files.WriteActions
import ProvableZdr.Gate.Proof.Files.OpenExecution
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Proof.Files.Connect

/-! # The sink's bytes across `open`, `connect` and `kill`

- `open` (2) keeps the pipe table: its lasting effect is `Open.effect`, which creates or truncates
  a regular file and installs a description (`open_row`).
- `connect` (42) keeps the pipe table when every socket is AF_VSOCK: the socket of the descriptor
  is then a vsock socket, whose connect only edits that socket (`connect_row`).
- `kill` (62) keeps the pipe table in a kernel ready for signal delivery (`Files.DeliveryReady`):
  a fatal signal to the caller's own group then only starts the group's exit (`kill_row`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkDispatch (KeepB CurrentKept)
open Files.WriteActions (KernelKeeps)

set_option maxRecDepth 8000

/-! ## `open` -/

private theorem fill_pipes (k : KernelData) (file indices) : (k.fillHoles file indices).pipes = k.pipes := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun (u : KernelData) => u.pipes = k.pipes) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem sync_pipes (k : KernelData) (file) : (k.syncFile file).pipes = k.pipes := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill_pipes k file _

private theorem contents_pipes (k : KernelData) (file sz) : (k.truncateFileContents file sz).pipes = k.pipes := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync_pipes _ file

private theorem trunc_pipes (k : KernelData) (file sz c) : (k.truncateFile file sz c).pipes = k.pipes := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact contents_pipes k file sz

private theorem effect_pipes {k rs req} (choice : Files.Open.Choice k rs req) :
    (Files.Open.effect k rs req choice).kernel.pipes = k.pipes := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | rfl | exact trunc_pipes _ file 0 rs.credentials
  | created => rfl
  | failed err why =>
    cases why <;> try rfl
    case truncation st => cases st <;> first | rfl | exact contents_pipes k _ 0

/-- `open` keeps the pipe table. -/
theorem open_act (a : Files.Open.Arguments) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Files.Open.execute a) := by
  intro ctx last v ran
  obtain ⟨rs, choice, _, kernel, _⟩ := Files.open_run_effect (request := a.toRequest) ran
  show last.kernel.pipes = ctx.kernel.pipes
  rw [kernel]
  exact effect_pipes choice

theorem open_row (sink : PipeId) (raw : RawArguments) {ctx last : Context} {v : BitVec 64}
    (ran : (growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))).run ctx = .ok (v, last)) :
    KeepB sink ctx.kernel last.kernel :=
  KeepB.of_eq (pipes_growing (open_act _) ran)

/-! ## `connect` -/

/-- From a kernel whose sockets are all AF_VSOCK, a run keeps the pipe table. -/
private def OnV {α : Type} (body : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, OnlyVsockSockets ctx.kernel → body.run ctx = .ok (v, last) →
    PipesEq ctx.kernel last.kernel

private theorem always {α : Type} {op : SysM α}
    (h : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq op) : OnV op :=
  fun _ ran => h ran

private theorem before {α β : Type} {op : SysM α} {f : α → SysM β}
    (frame : ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq op)
    (protocol : Files.PreservesProtocols op) (rest : ∀ x, OnV (f x)) : OnV (op >>= f) := by
  intro ctx last v old ran
  obtain ⟨x, mid, read, ending⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran
  exact ProvableZdr.Gate.Proof.Quiet.Handlers.Pre.trans (frame read) (rest x (protocol old read) ending)

private theorem socket_case {α : Type} (file : OpenFile)
    {f : Except Errno (SocketId × LinuxUser.Socket) → SysM α}
    (bad : ∀ err, OnV (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → OnV (f (.ok (id, sock)))) :
    OnV (Socket.socketFromFile file >>= f) := by
  intro ctx last value prior ran
  rw [StateT.run_bind] at ran
  unfold Socket.socketFromFile at ran
  -- lean-x86: the target is classified by `OpenTarget.testSocket`.
  cases test : file.target.testSocket with
  | is id =>
    simp only [test, StateT.run_bind, StateT.run_get, pure_bind] at ran
    cases lookup : ctx.kernel.socket? id with
    | none =>
      simp only [lookup] at ran
      first | contradiction | cases ran | simp at ran
    | some sock =>
      simp only [lookup, StateT.run_pure, pure_bind] at ran
      obtain ⟨st, kind⟩ := prior id sock lookup
      exact good id sock st kind prior ran
  | unknown =>
    simp only [test] at ran
    first | contradiction | cases ran | simp at ran
  | isNot =>
    simp only [test, StateT.run_pure, pure_bind] at ran
    exact bad _ prior ran

private theorem pe_ret {α : Type} (x : α) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem pe_stop {α : Type} (e : Stop) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (throw e : SysM α) := by
  rintro _ _ _ ⟨⟩

set_option maxHeartbeats 8000000 in
private theorem pe_description (fd : BitVec 32) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Files.openDescription? fd) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
private theorem pe_bytes (addr : BitVec 64) (n : Nat) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (readUserBytes addr n) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
private theorem pe_errors (errors : List Errno) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (readErrorAnswer? errors) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
private theorem pe_vconnect (file id sock st bytes nonblocking) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (Socket.Vsock.connect file id sock st bytes nonblocking) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

private theorem description_protocol (fd) : Files.PreservesProtocols (LinuxUser.Syscalls.Files.openDescription? fd) :=
  (privconst% ProvableZdr.Gate.Proof.Files.Connect ProvableZdr.Gate.Proof.Files.open_description) fd

private theorem optional_bytes (c : Prop) [Decidable c] (addr : BitVec 64) (n : Nat) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (if c then pure (some []) else readUserBytes addr n) ∧
    Files.PreservesProtocols (if c then pure (some []) else readUserBytes addr n) := by
  split
  · exact ⟨pe_ret _, Files.PreservesProtocols.pure _⟩
  · exact ⟨pe_bytes _ _, Files.read_bytes _ _⟩

set_option maxHeartbeats 4000000 in
private theorem connect_body (args : Socket.Connect.Arguments) : OnV (Socket.Connect.execute args) := by
  unfold Socket.Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact always (pe_vconnect ..)
    | with_reducible apply always (pe_ret _)
    | with_reducible apply always (pe_stop _)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine before (pe_description _) (description_protocol _) (fun _ => ?_)
    | with_reducible refine before (pe_bytes _ _) (Files.read_bytes _ _) (fun _ => ?_)
    | with_reducible refine before (optional_bytes _ _ _).1 (optional_bytes _ _ _).2 (fun _ => ?_)
    | with_reducible refine before (pe_errors _) (Files.PreservesProtocols.readError _) (fun _ => ?_)
    | split

private theorem grow_sockets {k : KernelData} (old : OnlyVsockSockets k) (id start count perm kind) :
    OnlyVsockSockets (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow; split <;> exact old

private theorem growing {α : Type} {body : SysM α} (hb : OnV body) : OnV (growingStacks body) := by
  intro ctx last v vs ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran vs ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  revert vs
  induction fuel generalizing state answers with
  | zero => intro _; contradiction
  | succ fuel ih =>
    intro vs
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ProvableZdr.Gate.Proof.Quiet.Handlers.Pre.trans (R := PipesEq) (PipesEq.grow ..)
          (ih _ _ ran (grow_sockets vs _ _ _ _ _))
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact hb (last := mid) vs ok
    · contradiction

theorem connect_row (sink : PipeId) (raw : RawArguments) {ctx last : Context} {out : Syscalls.Outcome}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode raw))).run ctx = .ok (out, last)) :
    KeepB sink ctx.kernel last.kernel :=
  KeepB.of_eq (growing (connect_body _) sockets ran)

/-! ## `kill` -/

namespace KillRow

private abbrev Good (k0 k : KernelData) : Prop := k.pipes = k0.pipes ∧ Files.DeliveryReady k

private theorem inspect {k0 : KernelData} {α : Type} {f : Context → SysM α}
    (next : ∀ c, Good k0 c.kernel → KernelKeeps (Good k0) (f c)) : KernelKeeps (Good k0) (get >>= f) := by
  intro c last v h ran
  have ran' : (f c).run c = .ok (v, last) := by
    simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran
  exact next c h h ran'

private theorem wake_pipes (k : KernelData) (pid t sig) : (k.wakeForSignal pid t sig).1.pipes = k.pipes := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | split

private theorem edit {k0 k : KernelData} (h : Good k0 k) (pid) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions) : Good k0 (k.modifyProcess pid f) :=
  ⟨h.1, (Handled.modifyProcess k pid f actions).ready h.2⟩

private theorem queued {k0 : KernelData} (c : Context) (prior : Good k0 c.kernel) (pid t sig)
    (queue : List Signal.Info) :
    KernelKeeps (Good k0) (setKernel ((c.kernel.wakeForSignal pid t sig).1.modifyProcess pid
      fun p => {p with sharedPending := queue})) := by
  rintro _ _ _ _ ⟨⟩
  exact edit ⟨(wake_pipes _ _ _ _).trans prior.1, (Handled.wake _ pid t sig).ready prior.2⟩ _ _ (fun _ => rfl)

set_option maxHeartbeats 8000000 in
private theorem pe_discard (pid : ProcessId) (sig : Nat) :
    ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act PipesEq (SendSignal.discardInitStop pid sig) :=
  ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.Act.of_from fun _ => by repeat' hwalk

private theorem discard {k0 : KernelData} (pid sig) : KernelKeeps (Good k0) (SendSignal.discardInitStop pid sig) := by
  intro c last v h ran
  exact ⟨(pe_discard pid sig ran).trans h.1, (Handlers.discardStop pid sig ran).ready h.2⟩

/-- A fatal signal in a kernel ready for delivery keeps the pipe table: it fails for init and
otherwise starts the group's exit. -/
private theorem fatal_pipes {ctx last : Context} {pid status value} (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) : last.kernel.pipes = ctx.kernel.pipes := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have permitted : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases group : ctx.kernel.process? pid with
  | some g =>
    obtain ⟨t, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads found (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) permitted] at ran
    cases ran
    exact SinkRun.groupExit_pipes _ _ _ _ _
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, permitted,
      liftRequire, StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction

private theorem fatal {k0 : KernelData} (pid sig) : KernelKeeps (Good k0) (SendSignal.killCaller pid sig) := by
  intro c last v h ran
  change (Exit.fatal pid _).run c = _ at ran
  exact ⟨(fatal_pipes h.2 ran).trans h.1, (Handled.fatal h.2 ran).1.ready h.2⟩

local macro "kill_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.required
  | with_reducible apply KernelKeeps.succeeds
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine inspect (fun c held => ?_)
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

set_option maxHeartbeats 3000000 in
private theorem raw_keeps {k0 : KernelData} (args : RawArguments) : KernelKeeps (Good k0) (Kill.execute args) := by
  have act (p s) : KernelKeeps (Good k0) (SendSignal.action p s) := by
    unfold SendSignal.action; repeat' kill_step
  have ign (k p b a s) : KernelKeeps (Good k0) (SendSignal.ignored k p b a s) := by
    unfold SendSignal.ignored; repeat' kill_step
  -- lean-x86: the queue allocation and kill's external-PID answer are read by choice readers.
  have alloc : KernelKeeps (Good k0) SendSignal.QueueAllocation.read := by
    unfold SendSignal.QueueAllocation.read; repeat' kill_step
  have ext (sig known capable) : KernelKeeps (Good k0) (Kill.ExternalChoice.read? sig known capable) := by
    unfold Kill.ExternalChoice.read?
    repeat' first
      | with_reducible exact KernelKeeps.peek
      | (with_reducible apply KernelKeeps.discarded; exact KernelKeeps.answer)
      | kill_step
  have entry (t p g u s c) : KernelKeeps (Good k0) (SendSignal.queueEntry t p g u s c) := by
    unfold SendSignal.queueEntry; repeat' first | with_reducible exact alloc | kill_step
  unfold Kill.execute
  repeat' first
    | with_reducible apply ext
    | (with_reducible apply queued; assumption)
    | (change KernelKeeps _ (modifyKernel _); rintro _ _ _ prior ⟨⟩; exact edit prior _ _ (fun _ => rfl))
    | with_reducible apply fatal
    | with_reducible apply discard
    | with_reducible apply act
    | with_reducible apply ign
    | with_reducible apply entry
    | kill_step

end KillRow

/-- `kill` keeps the pipe table in a kernel ready for signal delivery. -/
theorem kill_row (sink : PipeId) (raw : RawArguments) {ctx last : Context} {out : Syscalls.Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Kill.execute raw).run ctx = .ok (out, last)) : KeepB sink ctx.kernel last.kernel :=
  KeepB.of_eq (KillRow.raw_keeps (k0 := ctx.kernel) raw ⟨rfl, ready⟩ ran).1

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
