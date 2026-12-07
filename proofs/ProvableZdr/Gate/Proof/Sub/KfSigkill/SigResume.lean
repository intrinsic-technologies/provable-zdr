import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedResume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReap

/-! # `ResumeBodies`: the vsock transfer and pipe write retries keep `Ranged`

The retried bodies change signal fields only through the caller's own SIGPIPE (`Tkill.send` from
`Stream.brokenPipe` or a pipe write with no reader), which queues an in-range signal or stages the
caller's group exit with status `killed SIGPIPE`. The staged exit needs a kernel ready for default
delivery (`Files.DeliveryReady`), which the steps before the signal keep: they only read, or change
the socket table. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket

private def RangedAction {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next v}, op.run ctx = .ok (v, next) → Ranged ctx.kernel → Ranged next.kernel

namespace RangedAction

theorem ret {α : Type} (x : α) : RangedAction (pure x) := by
  rintro _ _ _ ⟨⟩ r
  exact r

theorem stop {α : Type} (err : Stop) : RangedAction (throw err : SysM α) := by
  rintro _ _ _ h _
  contradiction

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : RangedAction a) (rest : ∀ x, RangedAction (f x)) :
    RangedAction (a >>= f) := by
  intro ctx last value ran old
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x right (first left old)

theorem branch {α : Type} (c : Prop) [Decidable c] {yes no : SysM α}
    (left : RangedAction yes) (right : RangedAction no) :
    RangedAction (if c then yes else no) := by
  split <;> assumption

theorem setter {α : Type} {op : SysM α} (frame : SetterFrame.Action op) : RangedAction op := by
  intro ctx next v ran old
  exact Ranged.of_setter (frame ran) old

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, RangedAction (f x a)) : RangedAction (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x z)
    rintro (_ | _)
    · exact ret _
    · exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, RangedAction (f i a)) : RangedAction (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

theorem of_action {owner : Tid} {α : Type} {op : SysM α} (a : Action owner op) : RangedAction op := by
  intro ctx next v ran old
  exact (a ran).ranged old

theorem update (f : KernelData → KernelData)
    (footprint : ∀ k, Ranged k → Ranged (f k)) :
    RangedAction (modifyKernel f) := by
  intro ctx next v ran old
  cases ran
  exact footprint ctx.kernel old

theorem getState : RangedAction (get : SysM Context) := by
  rintro _ _ _ ⟨⟩ r
  exact r

theorem answer : RangedAction readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran r
  cases answers <;> cases ran
  exact r

theorem current : RangedAction getCurrent :=
  of_action (owner := pid1) Action.current

theorem task : RangedAction getCurrentTask :=
  of_action (owner := pid1) Action.task

theorem errors (es) : RangedAction (readErrorAnswer? es) :=
  of_action (owner := pid1) (Action.errors es)

end RangedAction

end ProvableZdr.Gate.Proof.KfSigkill

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Walk
open LinuxUser.Syscalls.Socket

local macro "ranged_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact RangedAction.getState
  | with_reducible exact RangedAction.task
  | with_reducible exact RangedAction.current
  | with_reducible exact RangedAction.answer
  | with_reducible exact RangedAction.ret _
  | with_reducible exact RangedAction.stop _
  | with_reducible refine RangedAction.bind ?_ (fun _ => ?_)
  | split)

private theorem pipe_get (file : OpenFileId) : RangedAction
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' ranged_walk

private theorem pipe_of (id : PipeId) : RangedAction
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' ranged_walk

private theorem pipe_set (id : PipeId) (p : LinuxUser.Pipe) : RangedAction
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  apply RangedAction.update
  intro k r
  exact Ranged.of_tables (k := k) (u := _ ) rfl rfl r

private theorem notify_readers (id : PipeId) : RangedAction
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  apply RangedAction.update
  intro k r
  exact Ranged.of_tables (k := k) (u := _ ) rfl rfl r

private theorem notify_writers (id : PipeId) : RangedAction
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  apply RangedAction.update
  intro k r
  exact Ranged.of_tables (k := k) (u := _ ) rfl rfl r

private theorem notify_after_write (id : PipeId) (first : Bool) : RangedAction
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first
    | with_reducible exact notify_readers _
    | with_reducible exact notify_writers _
    | ranged_walk

private theorem vsock_held (file : OpenFileId) : RangedAction
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' ranged_walk
  all_goals rintro _ _ _ ⟨⟩ <;> exact RangedAction.ret _

private theorem vsock_set (id : SocketId) (st : LinuxUser.Socket.VsockState) : RangedAction
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  apply RangedAction.update
  intro k r
  exact Ranged.of_tables (k := k) (u := _ ) rfl rfl r

private theorem blocking (w : Wait) : RangedAction (block w) :=
  RangedAction.setter (SetterFrame.blocking w)

private theorem vsock_wait (it : SocketTransfer) (wait : VsockWait) : RangedAction
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first
    | with_reducible exact blocking _
    | ranged_walk

private theorem RangedAction.of_reads {α : Type} {op : SysM α} (r : Walk.Reads op) : RangedAction op := by
  intro ctx next v ran old
  rw [r ran]; exact old

private theorem succeeds (err : Errno) : RangedAction (readSucceedsOr err) :=
  RangedAction.of_reads (Walk.Reads.succeeds err)

private theorem discard_answer : RangedAction (discard readAnswer) := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran r
  cases answers <;> cases ran
  exact r

private theorem read_buffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    RangedAction (LinuxUser.Syscalls.Files.readBuffers buffers n fault) :=
  RangedAction.setter (SetterFrame.PipeIO.gather _ _ _)

private theorem scatter_count (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    RangedAction (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) :=
  RangedAction.setter (SetterFrame.PipeIO.scatter _ _ _)

private theorem read_count : RangedAction readCount := by
  unfold readCount; repeat' ranged_walk

private theorem peek_answers (n : Nat) : RangedAction (peekAnswers n) := by
  unfold peekAnswers; repeat' ranged_walk

private theorem discarded {α : Type} {op : SysM α} (act : RangedAction op) : RangedAction (discard op) :=
  show RangedAction (op >>= fun _ => pure PUnit.unit) from RangedAction.bind act (fun _ => RangedAction.ret _)

private theorem emit (id : SocketId) (out) : RangedAction (Network.emit id out) := by
  rintro _ _ _ ⟨⟩ r
  exact r

private theorem msg_gather (buffers : List UserBuffer) (n : Nat) : RangedAction (Message.gather buffers n) := by
  unfold Message.gather
  repeat' first
    | with_reducible exact read_buffers _ _ _
    | with_reducible exact succeeds _
    | with_reducible exact peek_answers _
    | with_reducible exact discard_answer
    | with_reducible apply discarded
    | ranged_walk

/-! ## Up to the caller's SIGPIPE: a kernel ready for default delivery -/

/-- Every successful run from a kernel ready for default delivery keeps `Ranged`. -/
private def ReadyRanged {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next v}, op.run ctx = .ok (v, next) → Files.DeliveryReady ctx.kernel →
    Ranged ctx.kernel → Ranged next.kernel

/-- Every successful run keeps the task table, the process table and the host facts. -/
private def KeepsTables {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next v}, op.run ctx = .ok (v, next) → next.kernel.tasks = ctx.kernel.tasks ∧
    next.kernel.processes = ctx.kernel.processes ∧ next.kernel.hostFacts = ctx.kernel.hostFacts

namespace KeepsTables

private theorem of_reads {α : Type} {op : SysM α} (r : Walk.Reads op) : KeepsTables op := by
  intro ctx next v ran
  rw [r ran]; exact ⟨rfl, rfl, rfl⟩

private theorem getState : KeepsTables (get : SysM Context) := of_reads Walk.Reads.getState
private theorem answer : KeepsTables readAnswer := of_reads Walk.Reads.answer
private theorem task : KeepsTables getCurrentTask := of_reads (by unfold getCurrentTask; repeat' reads_step)
private theorem current : KeepsTables getCurrent := of_reads (by unfold getCurrent; repeat' reads_step)
private theorem errors (es : List Errno) : KeepsTables (readErrorAnswer? es) := of_reads (Walk.Reads.errors es)

private theorem pipeOf (id : PipeId) : KeepsTables
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply of_reads
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem getPipe (file : OpenFileId) : KeepsTables
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  apply of_reads
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem held (file : OpenFileId) : KeepsTables
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply of_reads
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

end KeepsTables

namespace ReadyRanged

private theorem of_ranged {α : Type} {op : SysM α} (r : RangedAction op) : ReadyRanged op :=
  fun ran _ old => r ran old

private theorem ret {α : Type} (x : α) : ReadyRanged (pure x : SysM α) := of_ranged (RangedAction.ret x)

private theorem stop {α : Type} (err : Stop) : ReadyRanged (throw err : SysM α) :=
  of_ranged (RangedAction.stop err)

/-- A prefix that keeps the tables and host facts keeps the kernel ready. -/
private theorem keep {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : KeepsTables a) (rest : ∀ x, ReadyRanged (f x)) : ReadyRanged (a >>= f) := by
  intro ctx last value ran ready old
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  obtain ⟨tasks, procs, host⟩ := first left
  refine rest x right ⟨host ▸ ready.root, ?_, ?_⟩ (Ranged.of_tables tasks procs old)
  · simpa only [KernelData.task?, tasks] using ready.init
  · intro pid p got
    exact ready.actions pid p (by simpa only [KernelData.process?, procs] using got)

private theorem branch {α : Type} (c : Prop) [Decidable c] {yes no : SysM α}
    (left : ReadyRanged yes) (right : ReadyRanged no) : ReadyRanged (if c then yes else no) := by
  split <;> assumption

/-- Reassociate a left-nested bind. -/
private theorem keep_bind {α β γ : Type} {a : SysM α} {g : α → SysM β} {f : β → SysM γ}
    (rest : ReadyRanged (a >>= fun x => g x >>= f)) : ReadyRanged ((a >>= g) >>= f) := by
  rw [bind_assoc]; exact rest

/-- After the last step that needs a ready kernel. -/
private theorem last {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : ReadyRanged a) (rest : ∀ x, RangedAction (f x)) : ReadyRanged (a >>= f) := by
  intro ctx l value ran ready old
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x right (first left ready old)

/-- A fatal SIGPIPE from a ready kernel stages the group's exit with an in-range status. -/
private theorem fatal {c last : Context} {pid : ProcessId} {value : Outcome}
    (ready : Files.DeliveryReady c.kernel) (old : Ranged c.kernel)
    (ran : (Exit.fatal pid (.killed Signal.SIGPIPE false)).run c = .ok (value, last)) :
    Ranged last.kernel := by
  by_cases init : pid = .namespaceInit
  · unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, init, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases grp : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨t, present, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer _ grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    refine (startGroup_sig (owner := pid1) c.kernel pid p _ (c.kernel.threadsInOrder pid) grp
      (fun m mem => (InitSame.threadsInOrder_mem mem).2)).2 ?_ old
    cases h : p.groupExit with
    | none => simp [Contracts.Attempt.StatusRange, Signal.SIGPIPE]
    | some st => exact old.group pid p st grp h

/-- The caller's SIGPIPE: dropped, queued (an in-range number) or a fatal group exit. -/
private theorem signal (target : Tid) (receiver : Task) :
    ReadyRanged (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out ran ready old
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have rm : Ranged mid.kernel := by rw [eq]; exact old
  cases delivery with
  | dropped result => cases tail; exact rm
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine SigStep.modifyTask_ranged _ _ _ (fun t _ i mem => ?_) (fun t found w wk => ?_) rm
    · rcases List.mem_append.mp mem with prev | one
      · exact .inl prev
      · obtain rfl := List.mem_singleton.mp one
        exact .inr (prepare_queued_number prep)
    · exact rm.work target t w found wk
  | fatal =>
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨same, _⟩ := run_getCurrentTask read
    unfold SendSignal.killCaller at body
    have rdy : Files.DeliveryReady next.kernel := by rw [same, eq]; exact ready
    have rn : Ranged next.kernel := by rw [same]; exact rm
    exact fatal rdy rn body

end ReadyRanged

/-- One step of a walk over a `ReadyRanged` or `RangedAction` goal. -/
local macro "ready_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ReadyRanged.signal _ _
  | with_reducible exact ReadyRanged.ret _
  | with_reducible exact ReadyRanged.stop _
  | with_reducible refine ReadyRanged.keep KeepsTables.getState (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep KeepsTables.answer (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep KeepsTables.task (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep KeepsTables.current (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep (KeepsTables.errors _) (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep (KeepsTables.pipeOf _) (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep (KeepsTables.getPipe _) (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep (KeepsTables.held _) (fun _ => ?_)
  | with_reducible refine ReadyRanged.keep_bind (fun _ => ?_)
  | with_reducible refine ReadyRanged.last ?_ (fun _ => ?_)
  | with_reducible exact RangedAction.getState
  | with_reducible exact RangedAction.task
  | with_reducible exact RangedAction.current
  | with_reducible exact RangedAction.answer
  | with_reducible exact RangedAction.errors _
  | with_reducible exact succeeds _
  | with_reducible exact discard_answer
  | with_reducible exact read_buffers _ _ _
  | with_reducible exact msg_gather _ _
  | with_reducible exact read_count
  | with_reducible exact scatter_count _ _ _
  | with_reducible exact emit _ _
  | with_reducible exact pipe_get _
  | with_reducible exact pipe_of _
  | with_reducible exact pipe_set _ _
  | with_reducible exact notify_after_write _ _
  | with_reducible exact notify_readers _
  | with_reducible exact vsock_held _
  | with_reducible exact vsock_set _ _
  | with_reducible exact vsock_wait _ _
  | with_reducible exact blocking _
  | with_reducible exact RangedAction.ret _
  | with_reducible exact RangedAction.stop _
  | with_reducible refine RangedAction.bind ?_ (fun _ => ?_)
  | with_reducible refine RangedAction.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine RangedAction.range _ _ _ (fun _ _ => ?_)
  | with_reducible refine ReadyRanged.branch _ ?_ ?_
  | with_reducible refine RangedAction.branch _ ?_ ?_
  | split
  | with_reducible refine ReadyRanged.of_ranged ?_)

/-! ## The pipe write retry -/


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : ReadyRanged readCount := by unfold readCount; repeat' ready_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : ReadyRanged op) : ReadyRanged (discard op) := by
  show ReadyRanged (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | ready_walk

private theorem pipeOfCount (available n : Nat) : ReadyRanged (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' ready_walk

/-- The walk turns a bind under `ReadyRanged` into `RangedAction` steps, so the write pass's
failure choice and its peeks are given at that level too. -/
private theorem rangedPeek (n : Nat) : RangedAction (peekAnswers n) := by
  unfold peekAnswers; repeat' ready_walk

private theorem rangedWriteChoice (chunks : Nat) :
    RangedAction (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact rangedPeek _ | ready_walk

private theorem pipeWriteChoice (chunks : Nat) : ReadyRanged (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) :=
  ReadyRanged.of_ranged (rangedWriteChoice chunks)

set_option maxHeartbeats 1500000 in
private theorem write_pass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : ReadyRanged
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply rangedWriteChoice | with_reducible apply pipeDrop | ready_walk

theorem resume_write_ranged (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat)
    {c mid : Context} {out : Outcome} (ready : Files.DeliveryReady c.kernel) (_ : OnlyVsockSockets c.kernel)
    (ran : (Pipe.resumeWrite file buffers count written).run c = .ok (out, mid)) :
    Ranged c.kernel → Ranged mid.kernel := by
  have walk : ReadyRanged (Pipe.resumeWrite file buffers count written) := by
    unfold Pipe.resumeWrite
    repeat' first | with_reducible exact write_pass .. | ready_walk
  exact walk ran ready

/-! ## The vsock transfer retries -/

private theorem broken_pipe (n : Nat) (flags : BitVec 32) : ReadyRanged (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' ready_walk

private theorem vsock_send (it : SocketTransfer) : ReadyRanged (Vsock.send it) := by
  unfold Vsock.send
  repeat' first | with_reducible exact broken_pipe _ _ | ready_walk

private theorem vsock_receive (it : SocketTransfer) : RangedAction (Vsock.receive it true) := by
  unfold Vsock.receive
  repeat' ready_walk

theorem resume_transfer_ranged (it : SocketTransfer) (send intr : Bool)
    {c mid : Context} {out : Outcome} (ready : Files.DeliveryReady c.kernel) (_ : OnlyVsockSockets c.kernel)
    (ran : (Vsock.resumeTransfer it send intr).run c = .ok (out, mid)) :
    Ranged c.kernel → Ranged mid.kernel := by
  have walk : ReadyRanged (Vsock.resumeTransfer it send intr) := by
    unfold Vsock.resumeTransfer
    repeat' first
      | with_reducible exact vsock_send _
      | with_reducible exact ReadyRanged.of_ranged (vsock_receive _)
      | ready_walk
  exact walk ran ready

/-! ## The three bodies -/

theorem resumeBodies : ResumeBodies where
  transfer := resume_transfer_ranged
  write := resume_write_ranged
  wait := doWait_ranged

end ProvableZdr.Gate.Proof.KfSigkill
