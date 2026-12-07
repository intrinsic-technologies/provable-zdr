import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.Sub.ChildFit.Pieces
import ProvableZdr.Gate.Proof.Sub.ChildFit.Release
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.MachineProcs

/-!
# Piece D: a child's `write` to a pipe end

`write_piece : FatalCalm → DispatchCalm → FitAt → WritePiece`. The handler of a child's `write`
whose descriptor names a pipe end (`ChildWritesPipe`) runs `Pipe.writePass`. Every step of the pass
is `Calm` except the `SIGPIPE` of a pipe without a reader, whose fatal delivery runs
`Exit.fatal` of the caller's thread group (`FatalCalm`): that group is not PID 1's
(`Procs.TaskLeaders`). So the walk carries, besides `Fit`, two facts about the kernel the handler
starts from: the selected task's group is not PID 1's (`OwnGroup`), and the call's descriptor names
a pipe (`FdPipe`). Both survive the reads before the pass and the stack growths of
`growingStacks` (`growing_if`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open Sub.ChildFit
open ProvableZdr.Gate.Proof.Extra.EngineReplay (QuietResult)

set_option quotPrecheck false
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyReaders" =>
  privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "NotifyWriters" =>
  privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters
local notation "NotifyAfterWrite" =>
  privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf as pipeOf_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe as setPipe_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders as notifyReaders_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters as notifyWriters_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite as notifyAfterWrite_def

variable {T : FileTableId}

/-! ## Calm steps of a pipe write -/

/-- A step that keeps the kernel and the events is calm. -/
theorem calm_of_reads {α : Type} {op : SysM α} (reads : Walk.Reads op)
    (events : Contracts.Reply.HandlerEvents.KeepsEvents op) : Calm T op := by
  intro ctx v last fit ran
  have same := reads ran
  exact ⟨same ▸ fit, same ▸ Keeps.refl _, Emits.of_eq (events ran)⟩

theorem calm_pipeOf (id : PipeId) : Calm T (PipeOf id) := by
  rw [pipeOf_def]
  repeat' calm_step

/-- A change of the pipe table only. -/
theorem calm_setPipe (id : PipeId) (p : LinuxUser.Pipe) : Calm T (SetPipe id p) := by
  rw [setPipe_def]
  apply Calm.update_same
  · intro _; rfl
  · intro k _; exact Keeps.of_eq rfl rfl rfl rfl rfl

theorem calm_notifyReaders (id : PipeId) : Calm T (NotifyReaders id) := by
  rw [notifyReaders_def]
  apply Calm.update_same
  · intro _; rfl
  · intro k _; exact Keeps.notifyPipeReaders k id _

theorem calm_notifyWriters (id : PipeId) : Calm T (NotifyWriters id) := by
  rw [notifyWriters_def]
  apply Calm.update_same
  · intro _; rfl
  · intro k _; exact Keeps.notifyPipeWriters k id _

theorem calm_notifyAfterWrite (id : PipeId) (first : Bool) : Calm T (NotifyAfterWrite id first) := by
  rw [notifyAfterWrite_def]
  repeat' first
    | with_reducible exact calm_notifyReaders id
    | with_reducible exact calm_notifyWriters id
    | calm_step

theorem calm_access (a : AddressSpace.Access) (addr count : Nat) :
    Calm T (checkUserAccess a addr count) :=
  calm_of_reads (Walk.Reads.access a addr count) (Contracts.Reply.HandlerEvents.keepAccess a addr count)

theorem calm_readBuffers (buffers : List UserBuffer) (count : Nat) (fault : Option Nat) :
    Calm T (Files.readBuffers buffers count fault) := by
  unfold Files.readBuffers
  repeat' first
    | with_reducible exact calm_access _ _ _
    | with_reducible exact Calm.space
    | (with_reducible apply Calm.loop; intro _ _ _)
    | calm_step

/-! ## `SIGPIPE` -/

/-- The selected task's thread group is not PID 1's. -/
theorem calm_discardAnswer : Calm T (discard readAnswer) := by
  rintro ⟨k, ans, events, failed, cpu⟩ _ _ fit ran
  cases ans <;> cases ran; exact ⟨fit, .refl _, .refl _⟩

/-- The pass's `WriteChoice` (lean-x86): peeks and discarded answers only. -/
theorem calm_writeChoice (n : Nat) : Calm T (Pipe.WriteChoice.read n) := by
  have peek (m : Nat) : Calm T (peekAnswers m) := by unfold peekAnswers; repeat' calm_step
  unfold Pipe.WriteChoice.read
  repeat' first
    | with_reducible exact peek _
    | with_reducible exact calm_discardAnswer
    | calm_step

def OwnGroup (k : KernelData) : Prop :=
  ∀ tid t t1, k.current = some tid → k.task? tid = some t → k.task? pid1 = some t1 →
    t1.process ≠ t.process

/-- The preparation of `SIGPIPE` (the walk of `PipeSignalEvents.prepare`). -/
theorem calm_prepare (tid : Tid) (t : Task) :
    Calm T (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER) := by
  have dropped (p) : SendSignal.discardInitStop p Signal.SIGPIPE = pure false := by rfl
  have ignore (k pid blocked act) :
      Calm T (SendSignal.ignored k pid blocked act Signal.SIGPIPE) := by
    unfold SendSignal.ignored
    simp only [show (Signal.SIGPIPE == Signal.SIGKILL) = false by decide, Bool.and_false,
      Bool.false_eq_true, ite_false]
    repeat' calm_step
  have info (sender id proc user) :
      Calm T (SendSignal.queueEntry sender id proc user Signal.SIGPIPE Signal.SI_USER) := by
    -- lean-x86: the queue allocation answer is `SendSignal.QueueAllocation.read`.
    unfold SendSignal.queueEntry SendSignal.QueueAllocation.read readSucceedsOr
    repeat' calm_step
  have action (p) : Calm T (SendSignal.action p Signal.SIGPIPE) := by
    unfold SendSignal.action
    repeat' calm_step
  unfold SendSignal.prepare
  simp only [dropped]
  repeat' first
    | with_reducible exact Calm.task
    | with_reducible exact Calm.process
    | with_reducible apply ignore
    | with_reducible apply info
    | with_reducible apply action
    | calm_step

theorem calm_queue (target : Tid) (info : Signal.Info) : Calm T (SendSignal.queue target info) := by
  unfold SendSignal.queue
  apply Calm.update_same
  · intro _; rfl
  · intro k _; exact Keeps.modifyTask k target _ (fun _ => rfl)

/-- `SIGPIPE` to the caller: dropped, queued, or the fatal exit of the caller's group, which is
not PID 1's. -/
theorem sigpipe_calm (fatal : FatalCalm) {target : Tid} {receiver : Task} {ctx last : Context}
    {v : Outcome} (fit : Fit T ctx.kernel) (own : OwnGroup ctx.kernel)
    (ran : (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER).run ctx = .ok (v, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have same : mid.kernel = ctx.kernel :=
    io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER ctx mid delivery prep
  have p1 := calm_prepare (T := T) target receiver fit prep
  cases delivery with
  | dropped r =>
    cases tail
    exact p1
  | queued info =>
    obtain ⟨_, next, queued, done⟩ := run_bind_ok tail
    have p2 := calm_queue (T := T) target info p1.1 queued
    cases done
    exact ⟨p2.1, p1.2.1.trans p2.2.1, p1.2.2.trans p2.2.2⟩
  | fatal =>
    obtain ⟨caller, next, read, fatalRun⟩ := run_bind_ok tail
    obtain ⟨rfl, found⟩ := run_getCurrentTask read
    obtain ⟨tid, cur, row⟩ := Option.bind_eq_some_iff.mp found
    have procs : ∀ t, next.kernel.task? pid1 = some t → t.process ≠ caller.process := by
      intro t1 init
      rw [same] at cur row init
      exact own tid caller t1 cur row init
    have p2 := fatal T caller.process _ p1.1 procs fatalRun
    exact ⟨p2.1, p1.2.1.trans p2.2.1, p1.2.2.trans p2.2.2⟩

/-! ## A write pass -/

theorem pipeOf_run {id : PipeId} {c m : Context} {p : LinuxUser.Pipe}
    (ran : (PipeOf id).run c = .ok (p, m)) : m = c ∧ c.kernel.pipe? id = some p := by
  rw [pipeOf_def] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · rename_i q found
    cases ran
    exact ⟨rfl, found⟩
  · cases ran

set_option maxHeartbeats 4000000 in
/-- A pass of `anon_pipe_write` from a kernel whose selected group is not PID 1's. -/
theorem writePass_calm (fatal : FatalCalm) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) {ctx last : Context}
    {v : Outcome} (fit : Fit T ctx.kernel) (own : OwnGroup ctx.kernel)
    (ran : (WritePass file opened id buffers count written first).run ctx = .ok (v, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  rw [Contracts.Reply.pipe_write_pass_def] at ran
  obtain ⟨pipe, c1, got, ran1⟩ := run_bind_ok ran
  clear ran
  obtain ⟨rfl, _⟩ := pipeOf_run got
  have ran2 := Transfers.run_get_bind ran1
  clear ran1
  change (ite ((!c1.kernel.pipeHasReader id) = true) _ _ : SysM Outcome).run c1 = .ok (v, last) at ran2
  by_cases missing : (!c1.kernel.pipeHasReader id) = true
  · simp only [missing, ↓reduceIte] at ran2
    obtain ⟨who, c2, select, ran3⟩ := run_bind_ok ran2
    clear ran2
    obtain ⟨rfl, _⟩ := run_getCurrent select
    obtain ⟨task, c3, read, ran4⟩ := run_bind_ok ran3
    clear ran3
    obtain ⟨rfl, _⟩ := run_getCurrentTask read
    obtain ⟨sent, c4, signal, ran5⟩ := run_bind_ok ran4
    have s1 := sigpipe_calm fatal fit own signal
    obtain ⟨_, c5, notify, finish⟩ := run_bind_ok ran5
    have s2 := calm_notifyAfterWrite (T := T) id first s1.1 notify
    have s3 : Fit T last.kernel ∧ Keeps T c5.kernel last.kernel ∧ Emits c5 last := by
      split at finish <;> cases finish <;> exact ⟨s2.1, .refl _, .refl _⟩
    exact ⟨s3.1, s1.2.1.trans (s2.2.1.trans s3.2.1), s1.2.2.trans (s2.2.2.trans s3.2.2)⟩
  · have reader : c1.kernel.pipeHasReader id = true := by simpa using missing
    simp only [reader, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran2
    have keep : ∀ {α : Type} {op : SysM α} {x : α}, Calm T op → op.run c1 = .ok (x, last) →
        Fit T last.kernel ∧ Keeps T c1.kernel last.kernel ∧ Emits c1 last :=
      fun calm r => calm fit r
    apply keep _ ran2
    repeat' first
      | with_reducible exact calm_readBuffers _ _ _
      | with_reducible exact calm_setPipe _ _
      | with_reducible exact calm_notifyAfterWrite _ _
      | with_reducible exact calm_notifyReaders _
      | with_reducible exact Calm.blocking _
      | with_reducible exact Calm.task
      | with_reducible exact Calm.current
      | with_reducible exact calm_discardAnswer
      | with_reducible exact calm_writeChoice _
      | (with_reducible apply Calm.loop; intro _ _ _)
      | calm_step

/-! ## The guard: the written descriptor names a pipe -/

/-- The selected task's descriptor `n` names a pipe end. -/
def FdPipe (n : Nat) (k : KernelData) : Prop :=
  ∀ table entry file, k.currentFileTable? = some table → table.descriptors.get? n = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some file → ∃ p, file.target = .pipe p

theorem OwnGroup.grow {k : KernelData} (old : OwnGroup k) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    OwnGroup (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact old

theorem FdPipe.grow {n : Nat} {k : KernelData} (old : FdPipe n k) (id : AddressSpaceId)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    FdPipe n (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact old

/-- `Calm.growing` with a guard `P` that every stack growth keeps (adapted from `Calm.growing`). -/
theorem growing_if {P : KernelData → Prop} {α : Type} {body : SysM α}
    (stable : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keeps : ∀ {ctx : Context} {v : α} {last : Context}, Fit T ctx.kernel → P ctx.kernel →
      body.run ctx = .ok (v, last) →
      Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last)
    {ctx : Context} {v : α} {next : Context} (held : Fit T ctx.kernel) (guard : P ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (v, next)) :
    Fit T next.kernel ∧ Keeps T ctx.kernel next.kernel ∧ Emits ctx next := by
  obtain ⟨origin, hOrigin⟩ : ∃ origin, origin = ctx.kernel := ⟨_, rfl⟩
  rw [← hOrigin]
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  have start : Fit T ctx.kernel ∧ Keeps T origin ctx.kernel ∧ P ctx.kernel := by
    subst hOrigin; exact ⟨held, .refl _, guard⟩
  clear hOrigin
  clear held guard
  generalize ctx.kernel = state at ran start
  generalize ctx.answers = answers at ran
  clear fuelEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ ⟨start.1.same (Calm.grow_frame (T := T) ..).1 (Calm.grow_frame (T := T) ..).2,
          start.2.1.trans (Calm.grow_frame ..).1, stable _ _ _ _ _ _ start.2.2⟩ _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨g, k, e⟩ := keeps start.1 start.2.2 accepted
      exact ⟨g, start.2.1.trans k, e⟩
    · contradiction

/-! ## `write` 1 -/

theorem calm_checkWrite {k : KernelData} {table : FileTable} (call : String)
    (d : Files.DescriptorContext k table) (buffer count : Nat) :
    Calm T (Files.checkWrite call d buffer count) := by
  unfold Files.checkWrite Files.transferSupport
  repeat' calm_step

theorem descriptor_run {kernel : KernelData} {table : FileTable} {n : Nat} {c m : Context}
    {r : Option (Files.DescriptorContext kernel table)}
    (ran : (Files.descriptorContext? kernel table n).run c = .ok (r, m)) :
    m = c ∧ ∀ d, r = some d → d.descriptor = n := by
  unfold Files.descriptorContext? at ran
  split at ran
  · cases ran; exact ⟨rfl, fun _ h => nomatch h⟩
  · split at ran
    · cases ran; exact ⟨rfl, fun _ h => nomatch h⟩
    · cases ran; exact ⟨rfl, fun d h => by cases h; rfl⟩

theorem pipe_write_calm (fatal : FatalCalm) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffer count : BitVec 64) {ctx last : Context} {v : Outcome}
    (fit : Fit T ctx.kernel) (own : OwnGroup ctx.kernel)
    (ran : (Pipe.write file opened id buffer count).run ctx = .ok (v, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact ⟨fit, .refl _, .refl _⟩
  · exact writePass_calm fatal _ _ _ _ _ _ _ fit own ran

/-- The `write` handler on a pipe end: calm from a `Fit` kernel whose selected thread group is not
PID 1's. -/
theorem write_body (fatal : FatalCalm) (args : Files.Write.Arguments) {ctx last : Context}
    {v : Outcome} (fit : Fit T ctx.kernel) (own : OwnGroup ctx.kernel)
    (pipeFd : FdPipe args.descriptor.toNat ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (v, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Files.Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, c1, tableRan, ran⟩ := run_bind_ok ran
  obtain ⟨e1, found⟩ := Transfers.run_getFileTable tableRan
  subst c1
  obtain ⟨space, c2, spaceRan, ran⟩ := run_bind_ok ran
  have s2 := Calm.space (T := T) fit spaceRan
  have k2 : c2.kernel = ctx.kernel := Walk.Reads.space spaceRan
  obtain ⟨d, c3, dRan, ran⟩ := run_bind_ok ran
  obtain ⟨e3, named⟩ := descriptor_run dRan
  subst c3
  cases d with
  | none =>
    dsimp only at ran
    cases ran; exact s2
  | some d =>
    dsimp only at ran
    obtain ⟨checked, c4, test, tail⟩ := run_bind_ok ran
    have s4 := calm_checkWrite (T := T) _ d _ _ s2.1 test
    have k4 : c4.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ test).trans k2
    cases checked with
    | error result =>
      dsimp only at tail
      cases tail
      exact ⟨s4.1, s2.2.1.trans s4.2.1, s2.2.2.trans s4.2.2⟩
    | ok access =>
      dsimp only at tail
      try simp only [pure_bind] at tail
      obtain ⟨p, pipe⟩ := pipeFd table d.entry d.openFile found
        (named d rfl ▸ d.descriptorPresent) d.openFilePresent
      have own4 : OwnGroup c4.kernel := by rw [k4]; exact own
      unfold Files.FileOperations.write at tail
      split at tail <;> first
        | (have s5 := pipe_write_calm fatal _ _ _ _ _ s4.1 own4 tail
           exact ⟨s5.1, s2.2.1.trans (s4.2.1.trans s5.2.1), s2.2.2.trans (s4.2.2.trans s5.2.2)⟩)
        | (rename_i target; rw [pipe] at target; contradiction)

/-- `Calm.result` for one run (adapted from `Calm.result`). -/
theorem result_of_run {k : KernelData} {answers : List Answer} {cpu : CpuInfo}
    {body : SysM Outcome} {r : Result}
    (calm : ∀ {v : Outcome} {last : Context},
      body.run { kernel := k, answers := answers, cpu := cpu } = .ok (v, last) →
      Fit T last.kernel ∧ Keeps T k last.kernel ∧
        Emits { kernel := k, answers := answers, cpu := cpu } last)
    (done : runOutcome k answers body cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    obtain ⟨_, keeps, more, events, quiet⟩ := calm eq
    have result : r = { outcome := out, kernel := ctx.kernel, events := ctx.events } := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at done
      · cases done; rfl
    subst result
    refine ⟨?_, keeps.nsm⟩
    dsimp only
    rw [events]
    exact quiet.output

theorem release_split (body : SysM Outcome) :
    withDriverReleaseOnReturn body = body >>= fun o => withDriverReleaseOnReturn (pure o) := by
  simp only [withDriverReleaseOnReturn, pure_bind]

/-- The dispatched `write` 1 on a pipe end gives a quiet result. -/
theorem write_dispatch (fatal : FatalCalm) (dispatch : DispatchCalm) {k : KernelData}
    {raw : RawArguments} {answers : List Answer} {cpu : CpuInfo} {r : Result}
    (fit : Fit T k) (own : OwnGroup k)
    (pipeFd : FdPipe (Files.Write.Arguments.decode raw).descriptor.toNat k)
    (done : Syscalls.execute k 1 raw answers cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  have which : catalog.lookup 1 =
      some (fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))) := rfl
  unfold Syscalls.execute at done
  rw [which] at done
  apply result_of_run (T := T) _ done
  intro v last ran
  rw [release_split] at ran
  obtain ⟨o, mid, body, tail⟩ := run_bind_ok ran
  have s1 := growing_if (T := T)
    (P := fun k => OwnGroup k ∧ FdPipe (Files.Write.Arguments.decode raw).descriptor.toNat k)
    (fun _ id start count permissions kind g =>
      ⟨g.1.grow id start count permissions kind, g.2.grow id start count permissions kind⟩)
    (fun fit g ran => write_body fatal _ fit g.1 g.2 ran) fit ⟨own, pipeFd⟩ body
  have s2 := dispatch T (pure o) (Calm.ret o) s1.1 tail
  exact ⟨s2.1, s1.2.1.trans s2.2.1, s1.2.2.trans s2.2.2⟩

/-! ## Piece D -/

/-- At a child's call the selected thread group is not PID 1's: every task leads its group. -/
theorem own_group {s : KernelState} {tid : Tid} (mi : MachineInv s) (other : tid ≠ pid1)
    (cur : s.external.current = some tid) : OwnGroup s.external := by
  intro tid' t t1 sel found f1 same
  rw [cur] at sel
  cases sel
  obtain ⟨_, facts⟩ := mi.procs
  rw [facts.leaders _ _ found, facts.leaders _ _ f1] at same
  have hv : pid1.val = tid.val := congrArg ProcessId.val same
  exact other (by cases tid; exact (congrArg Tid.mk hv).symm)

/-- The written descriptor of a child's `write` names a pipe end (`ChildWritesPipe`). -/
theorem fd_pipe {s u : KernelState} {answers : List Answer} {es : List Event} {tid : Tid}
    {call : KernelData.PendingSyscall s.external tid} (cur : s.external.current = some tid)
    (pend : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 1)
    (pipes : Sub.ExecIsolation.ChildWritesPipe ⟨s, .reply answers, u, es⟩) :
    FdPipe (Files.Write.Arguments.decode (Engine.syscallArguments call.entry.context)).descriptor.toNat
      s.external := by
  have hasCall : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.nr = 1 ∧ c.tid = tid ∧
      c.args = Engine.syscallArguments call.entry.context := by
    simp [Edge.call, cur, pend, number]
  obtain ⟨c, observed, nr, ctid, cargs⟩ := hasCall
  obtain ⟨f, p, hf, target⟩ := pipes c observed nr
  simp only [Edge.callFile, ctid, cargs] at hf
  intro table entry file found desc opened
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, cur, Option.bind_some,
    Option.bind_eq_some_iff] at found
  obtain ⟨t, row, atTable⟩ := found
  have seen : LinuxUserPrelude.descriptorFile? s tid
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some file := by
    have desc' : table.descriptors.get?
        ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some entry := desc
    simp only [LinuxUserPrelude.descriptorFile?, Option.bind_eq_bind, row, atTable, desc',
      Option.bind_some, opened]
  rw [hf] at seen
  cases seen
  exact ⟨p, target⟩

/-- Piece D: a child's `write` 1 to a pipe end, with `SIGPIPE` when the pipe has no reader. -/
theorem write_piece (fatal : FatalCalm) (dispatch : DispatchCalm) (fitAt : FitAt) : WritePiece := by
  intro held h s u w tid answers es r call inv mi other _exe cur pend number _step pipes done
  obtain ⟨init, _, fit⟩ := fitAt held inv mi other cur
  rw [number] at done
  exact write_dispatch fatal dispatch fit (own_group mi other cur) (fd_pipe cur pend number pipes) done

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
