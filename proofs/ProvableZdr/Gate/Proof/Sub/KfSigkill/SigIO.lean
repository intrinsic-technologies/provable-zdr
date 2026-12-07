import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReply
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyIO

/-! # `SigStep` through the four transfer handlers: the walk state and its primitive steps

A transfer handler (read 0, write 1, readv 19, writev 20) is walked from its start kernel `origin`
with `IOBase owner origin`: the kernel so far is a `SigStep` from `origin`, and either no task is
selected (after a fatal `SIGPIPE`, which commits the caller's group) or the caller is still
selected and the kernel is ready for default delivery. The caller is then the only task that
blocks or takes a signal (`SIGPIPE`, or `SIGXFSZ` from a regular-file write past `RLIMIT_FSIZE`),
and the only group that may exit is its own. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Files.WriteActions

/-- The state of a transfer walk from `origin` on behalf of `owner`. -/
structure IOBase (owner : Tid) (origin u : KernelData) : Prop where
  step : SigStep owner origin u
  cur : u.current = none ∨ (u.current = some owner ∧ Files.DeliveryReady u)

/-- A transfer step keeps the walk state. -/
abbrev IoKeeps (owner : Tid) (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  KernelKeeps (IOBase owner origin) op

/-- An update of the owner's row: its group and exit work are kept, and each new entry of its own
queue is a signal other than `SIGKILL`, in range (`SIGPIPE`, `SIGXFSZ`). -/
theorem SigStep.modifyOwner_sig {owner : Tid} (k : KernelData) (f : Task → Task)
    (proc : ∀ t, k.task? owner = some t → (f t).process = t.process)
    (pend : ∀ t, k.task? owner = some t → ∀ i ∈ (f t).pendingSignals,
      i ∈ t.pendingSignals ∨ (i.number ≠ Signal.SIGKILL ∧ SignalRange i.number))
    (work : ∀ t, k.task? owner = some t → (f t).exitWork = t.exitWork) :
    SigStep owner k (k.modifyTask owner f) := by
  have look (x) : (k.modifyTask owner f).task? x = if owner = x then (k.task? owner).map f else k.task? x :=
    task?_modifyTask k owner x f
  have procs : (k.modifyTask owner f).process? = k.process? := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _ found i mem
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases pend old was i mem with o | ⟨ne, _⟩
      · exact .inl ⟨old, was, o⟩
      · exact .inr (.inr ⟨rfl, ne⟩)
    · exact .inl ⟨t, found, mem⟩
  · intro pid p _ found i mem
    exact .inl ⟨p, found, mem⟩
  · intro x t _ found wk
    rw [look] at found
    split at found
    · exact .inr (.inr (Eq.symm ‹owner = x›))
    · exact .inl ⟨t, found, wk⟩
  · intro x t old ne found was
    rw [look, if_neg (Ne.symm ne)] at found
    rw [found] at was; cases was; rfl
  · rintro x e w ne ⟨task, got, blocked⟩
    rw [look, if_neg (Ne.symm ne)] at got
    exact .inl ⟨task, got, blocked⟩
  · intro pid st h _; exact h
  · intro x t old found was
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w; exact proc old was
    · rw [found] at was; cases was; rfl
  · intro x t old found was h
    rw [procs]
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w; rw [proc old was]; exact h
    · rw [found] at was; cases was; exact h
  · intro x t old found was h
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w; rw [work old was]; exact h
    · rw [found] at was; cases was; exact h
  · intro r
    refine ⟨?_, ?_, fun pid p found => r.shared pid p found, fun pid p st found => r.group pid p st found,
      fun pid p st found => r.leader pid p st found⟩
    · intro x t found i mem
      rw [look] at found
      split at found
      · subst x
        obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
        rcases pend old was i mem with o | ⟨_, rg⟩
        · exact r.pending owner old was i o
        · exact rg
      · exact r.pending x t found i mem
    · intro x t w found wk
      rw [look] at found
      split at found
      · subst x
        obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
        rw [work old was] at wk
        exact r.work owner old w was wk
      · exact r.work x t w found wk
  · intro x h
    rw [look] at h
    split at h
    · subst x; simpa using h
    · exact h
  · intro pid h; exact h

namespace IOBase
variable {owner : Tid} {origin : KernelData}

theorem start {k : KernelData} (selected : k.current = some owner) (ready : Files.DeliveryReady k) :
    IOBase owner k k :=
  ⟨.refl _ _, .inr ⟨selected, ready⟩⟩

theorem quiet {k u : KernelData} (b : IOBase owner origin k) (q : Quiet k u) : IOBase owner origin u := by
  refine ⟨b.step.trans (SigStep.of_tables q.tasks q.processes), ?_⟩
  rcases b.cur with h | ⟨h, ready⟩
  · exact .inl (q.current.trans h)
  · exact .inr ⟨q.current.trans h, (Handled.of_quiet q).ready ready⟩

theorem same {k u : KernelData} (b : IOBase owner origin k) (eq : u = k) : IOBase owner origin u :=
  eq ▸ b

/-- A step keeping the task and group tables, the selection and the host facts. -/
theorem tables {k u : KernelData} (b : IOBase owner origin k) (tasks : u.tasks = k.tasks)
    (procs : u.processes = k.processes) (current : u.current = k.current)
    (host : u.hostFacts = k.hostFacts) : IOBase owner origin u := by
  refine ⟨b.step.trans (SigStep.of_tables tasks procs), ?_⟩
  rcases b.cur with h | ⟨h, ready⟩
  · exact .inl (current.trans h)
  · refine .inr ⟨current.trans h, ⟨host ▸ ready.root, ?_, ?_⟩⟩
    · simpa only [KernelData.task?, tasks] using ready.init
    · intro pid p got
      exact ready.actions pid p (by simpa only [KernelData.process?, procs] using got)

theorem selected {k : KernelData} (b : IOBase owner origin k) {tid : Tid} (cur : k.current = some tid) :
    tid = owner ∧ Files.DeliveryReady k := by
  rcases b.cur with h | ⟨h, ready⟩
  · rw [h] at cur; cases cur
  · exact ⟨Option.some.inj (cur.symm.trans h), ready⟩

/-- An update of the owner's row that keeps its group and is a `SigStep`. -/
theorem modifyOwner {k : KernelData} (b : IOBase owner origin k) (f : Task → Task)
    (identity : ∀ t, (f t).process = t.process) (step : SigStep owner k (k.modifyTask owner f)) :
    IOBase owner origin (k.modifyTask owner f) := by
  refine ⟨b.step.trans step, ?_⟩
  rcases b.cur with h | ⟨h, ready⟩
  · exact .inl h
  · exact .inr ⟨h, ready_modifyTask ready owner f identity⟩

end IOBase

namespace IoKeeps
variable {owner : Tid} {origin : KernelData}

theorem read {α : Type} {op : SysM α} (reads : Walk.Reads op) : IoKeeps owner origin op :=
  fun b ran => b.same (reads ran)

theorem update (f : KernelData → KernelData) (q : ∀ k, Quiet k (f k)) :
    IoKeeps owner origin (modifyKernel f) := by
  rintro ctx _ _ b ⟨⟩
  exact b.quiet (q ctx.kernel)

theorem memory {α : Type} {op : SysM α}
    (frame : ∀ {c last out}, op.run c = .ok (out, last) → Procs.MemoryFrame c.kernel last.kernel) :
    IoKeeps owner origin op := by
  have lift {k u : KernelData} (fr : Procs.MemoryFrame k u) (b : IOBase owner origin k) :
      IOBase owner origin u := by
    cases fr; exact b.tables rfl rfl rfl rfl
  intro c last out b ran
  exact lift (frame ran) b

/-- The selected task is the owner: a `getCurrent` that succeeds returns it. -/
theorem current {β : Type} {f : Tid → SysM β} (rest : IoKeeps owner origin (f owner)) :
    IoKeeps owner origin (getCurrent >>= f) := by
  intro c last v b ran
  obtain ⟨tid, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, cur⟩ := run_getCurrent got
  obtain ⟨rfl, _⟩ := b.selected cur
  exact rest b tail

theorem block (w : Wait) : IoKeeps owner origin (Syscalls.block w) := by
  intro c last out b ran
  obtain ⟨_, tid, t, e, selected, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  obtain ⟨rfl, ready⟩ := b.selected selected
  rw [eq]
  have step : SigStep tid c.kernel (c.kernel.setTask tid {t with phase := .blocked e w}) :=
    SigStep.setOwner found _ rfl (fun _ mem => .inl mem)
      (fun _ w eq => by simp [Task.exitWork] at eq)
      (fun h => by simp [Task.exitWork, phase] at h)
  refine ⟨b.step.trans step, .inr ⟨selected, ⟨ready.root, ?_, ready.actions⟩⟩⟩
  rw [task?_setTask]
  split
  · rename_i eq; subst eq; have init := ready.init; rw [found] at init; exact init
  · exact ready.init

/-- The fatal exit of the owner's group, from a kernel ready for default delivery. -/
theorem fatal {c last : Context} {t : Task} {status : ExitStatus} {value}
    (b : IOBase owner origin c.kernel) (ready : Files.DeliveryReady c.kernel)
    (range : Contracts.Attempt.StatusRange status)
    (ran : (Exit.fatal t.process status).run c = .ok (value, last)) : IOBase owner origin last.kernel := by
  by_cases init : t.process = .namespaceInit
  · rw [init] at ran
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have ok : t.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  cases group : c.kernel.process? t.process with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some proc =>
    obtain ⟨p1, hit, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads hit (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) ok] at ran
    cases ran
    obtain ⟨sc, sr⟩ := startGroup_sig (owner := owner) c.kernel t.process proc status
      (c.kernel.threadsInOrder t.process) group (fun m mem => (InitSame.threadsInOrder_mem mem).2)
    refine ⟨b.step.trans (SigStep.ofCore sc (fun rk => sr ?_ rk)), .inl (by
      unfold startGroupExitMembers; rfl)⟩
    cases g : proc.groupExit with
    | none => exact range
    | some st => exact rk.group _ proc st group g

/-- `SIGPIPE` sent by the kernel to the owner (`send_sig`): dropped, queued on the owner, or the
default action, which ends the owner's group. -/
theorem sigpipe (receiver : Task) :
    IoKeeps owner origin (Tkill.send owner receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out b ran
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) owner receiver Signal.SI_USER c mid delivery prep
  have m : IOBase owner origin mid.kernel := by
    first | (rw [eq]; exact b) | (rw [← eq]; exact b)
  cases delivery with
  | dropped result => cases tail; exact m
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    have number := prepare_queued_number prep
    refine m.modifyOwner _ (fun _ => rfl) ?_
    refine SigStep.modifyTask_gen _ owner _ (fun _ _ => rfl) ?_ (fun _ _ w => .inl w)
      (fun ne => absurd rfl ne) (fun ne => absurd rfl ne)
      (fun r t was w wk => r.work owner t w was wk) (fun _ _ h => h)
    intro t _ i mem
    rcases List.mem_append.mp mem with old | one
    · exact .inl old
    · obtain rfl := List.mem_singleton.mp one
      exact .inr ⟨rfl, number⟩
  | fatal =>
    unfold SendSignal.killCaller at tail
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, task⟩ := run_getCurrentTask read
    have selected : next.kernel.current = some owner ∧ Files.DeliveryReady next.kernel := by
      rcases m.cur with h | h
      · simp [KernelData.currentTask?, h] at task
      · exact h
    exact fatal (status := .killed Signal.SIGPIPE false) m selected.2 ⟨by decide, by decide⟩ body

/-- `SIGXFSZ` sent by the kernel to the owner: dropped or queued, never fatal. -/
theorem sigxfsz : IoKeeps owner origin SendSignal.sendFileSizeSignal := by
  intro c last out b ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨tid, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨rfl, selected⟩ := run_getCurrent cur
  obtain ⟨rfl, _⟩ := b.selected selected
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨rfl, _⟩ := run_getCurrentTask task
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok
    (a := SendSignal.prepare tid t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) tid t Signal.SI_USER _ _ _ prep
  have m : IOBase tid origin next.kernel := by
    first | (rw [eq]; exact b) | (rw [← eq]; exact b)
  cases del with
  | dropped => cases r3; exact m
  | fatal => cases r3; exact m
  | queued info =>
    cases r3
    have number := prepare_queued_number prep
    refine m.modifyOwner _ (fun _ => rfl) ?_
    refine SigStep.modifyOwner_sig _ _ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    intro t' _ i mem
    rcases List.mem_append.mp mem with old | one
    · exact .inl old
    · obtain rfl := List.mem_singleton.mp one
      exact .inr ⟨by rw [number]; decide, by rw [number]; exact ⟨by decide, by decide⟩⟩

end IoKeeps

namespace IoKeeps
variable {owner : Tid} {origin : KernelData}

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, IoKeeps owner origin (f x a)) : IoKeeps owner origin (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, IoKeeps owner origin (f i a)) : IoKeeps owner origin (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem mapped {α β : Type} (f : α → β) {a : SysM α} (h : IoKeeps owner origin a) :
    IoKeeps owner origin (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x, mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

end IoKeeps

/-- One structural step of a transfer walk. -/
macro "io_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine IoKeeps.current ?_
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine IoKeeps.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine IoKeeps.range _ _ _ (fun _ _ => ?_)
  | split)

namespace IoWalk
open LinuxUser.Syscalls.Socket
variable {owner : Tid} {origin : KernelData}

local macro "io_unchanged" : tactic =>
  `(tactic| (rintro _ _ _ b ⟨⟩; exact b.tables rfl rfl rfl rfl))

/-- The copy primitive (lean-x86) stores into user memory only. -/
theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    IoKeeps owner origin (writeUserBytesEnd address bytes n full) :=
  IoKeeps.memory (fun r => Procs.MemoryFrame.writeEnd r)

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    IoKeeps owner origin (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | io_walk

theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    IoKeeps owner origin (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : IoKeeps owner origin (checkUserAccess a addr len) :=
    IoKeeps.read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact IoKeeps.read Walk.Reads.space | io_walk

theorem socketHeld (file : OpenFileId) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply IoKeeps.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  io_unchanged

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply IoKeeps.block | io_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : IoKeeps owner origin (Vsock.receive it resuming) := by
  have count : IoKeeps owner origin readCount := by unfold readCount; repeat' io_walk
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | io_walk

theorem brokenPipe (n : Nat) (flags : BitVec 32) : IoKeeps owner origin (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply IoKeeps.sigpipe | io_walk

theorem send (it : SocketTransfer) : IoKeeps owner origin (Vsock.send it) := by
  have emit (id output) : IoKeeps owner origin (Network.emit id output) := by
    rintro _ _ _ h ⟨⟩; exact h
  have dropped {α : Type} {op : SysM α} (keeps : IoKeeps owner origin op) :
      IoKeeps owner origin (discard op) :=
    show IoKeeps owner origin (op >>= fun _ => pure PUnit.unit) from
      KernelKeeps.seq keeps (fun _ => KernelKeeps.ret _)
  have peek (m) : IoKeeps owner origin (peekAnswers m) := by unfold peekAnswers; repeat' io_walk
  have gather (bs n) : IoKeeps owner origin (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply IoKeeps.read (Walk.Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | io_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply IoKeeps.read (Walk.Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | io_walk

theorem pipeOf (id : PipeId) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply IoKeeps.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  io_unchanged

theorem notifyReaders (id : PipeId) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  IoKeeps.update _ (fun k => Quiet.notifyPipeReaders k _ _)

theorem notifyWriters (id : PipeId) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) :=
  IoKeeps.update _ (fun k => Quiet.notifyPipeWriters k _ _)

theorem notifyAfterWrite (id : PipeId) (first : Bool) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | io_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : IoKeeps owner origin readCount := by unfold readCount; repeat' io_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : IoKeeps owner origin op) : IoKeeps owner origin (discard op) := by
  show IoKeeps owner origin (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | io_walk

private theorem pipeOfCount (available n : Nat) : IoKeeps owner origin (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' io_walk

private theorem pipePeek (n : Nat) : IoKeeps owner origin (peekAnswers n) := by unfold peekAnswers; repeat' io_walk

private theorem pipeWriteChoice (chunks : Nat) : IoKeeps owner origin (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | io_walk

theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers count first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeWriteChoice
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOf
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | with_reducible apply IoKeeps.block
    | io_walk

theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id buffers count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | io_walk

set_option maxHeartbeats 1500000 in
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : IoKeeps owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : IoKeeps owner origin (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeWriteChoice
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOf
    | with_reducible apply IoKeeps.sigpipe
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply IoKeeps.block
    | io_walk

theorem pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    IoKeeps owner origin (Pipe.read file opened id buffer count) := by
  unfold Pipe.read
  exact readIterator _ _ _ _ _

theorem pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    IoKeeps owner origin (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | io_walk

theorem pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64)
    (count : BitVec 32) (writing : Bool) : IoKeeps owner origin (Pipe.vector file opened id address count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible apply writePass
    | with_reducible apply readIterator
    | with_reducible apply IoKeeps.read (Walk.Reads.importIovecs ..)
    | io_walk

end IoWalk

namespace IoRegular
open LinuxUser.Syscalls.Files
variable {owner : Tid} {origin : KernelData}

theorem iovecs (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) :
    IoKeeps owner origin (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | io_walk

macro "io_regular" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with IoKeeps.sigxfsz
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply Files.WriteActions.direct
  | with_reducible apply Files.WriteActions.immutable
  | with_reducible apply iovecs
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.getState
  | with_reducible apply IoKeeps.read (Walk.Reads.importIovecs ..)
  | with_reducible apply IoKeeps.mapped
  | io_walk)

private theorem writeQuiet {k : KernelData} {table : FileTable} (c : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k c) : Quiet k (Write.effect k (.file c) choice).kernel :=
  (privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.writeEffect) c choice

private theorem writevQuiet {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k c) : Quiet k (Writev.effect k (.file c) choice).kernel :=
  (privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.writevEffect) c choice

theorem write {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64) :
    IoKeeps owner origin (Write.executeFile d space buf count) := by
  intro c l out h ran
  obtain ⟨_, _, post⟩ := file_kernel_result (base := IOBase owner origin)
    (post := fun _ => IOBase owner origin) d space buf count IoKeeps.sigxfsz
    (fun _ _ h => h) (fun _ _ cred => saved.quiet (Quiet.removePrivileges ..))
    (fun ctx _ _ choice => saved.quiet (writeQuiet ctx choice)) h ran
  exact post

private theorem refusal {k : KernelData} (saved : IOBase owner origin k)
    (call md cred file opened lim seals size pos n follows) (check : Nat → SysM Unit)
    (reads : ∀ i, IoKeeps owner origin (check i)) :
    IoKeeps owner origin (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact saved.quiet (Quiet.removePrivileges ..))
    | with_reducible exact reads _
    | io_regular

private theorem writevChoice {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    IoKeeps owner origin (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show IoKeeps owner origin (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' io_regular

theorem writev {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    IoKeeps owner origin (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | (apply KernelKeeps.effect; exact saved.quiet (writevQuiet _ _))
    | (with_reducible apply refusal saved; intro n; exact iovecs ..)
    | with_reducible apply writevChoice
    | io_regular

private theorem readChoice (call pos k ctx regular) :
    IoKeeps owner origin (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' io_regular

private theorem readEffect {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) :
    IoKeeps owner origin (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect
       exact saved.quiet (Quiet.offset_after (Quiet.copy (by assumption)) c.openFilePresent _))
    | (apply KernelKeeps.effect; exact saved.quiet (Quiet.copy (by assumption)))
    | io_regular

theorem read {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    IoKeeps owner origin (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first | with_reducible apply readEffect saved | with_reducible apply readChoice | io_regular

private theorem readvChoice {k : KernelData} {table : FileTable} (c : Readv.Context k table) (reg) :
    IoKeeps owner origin (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' io_regular

private theorem readvEffect {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (c : Readv.Context k table) (ch : Readv.Choice k c) : IoKeeps owner origin (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect
       exact saved.quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) c.openFilePresent _))
    | (apply KernelKeeps.effect; exact saved.quiet (Quiet.iovecs (by assumption)))
    | io_regular

theorem readv {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    IoKeeps owner origin (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first | with_reducible apply readvEffect saved | with_reducible apply readvChoice | io_regular

end IoRegular

namespace IoTargets
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Transfers
variable {owner : Tid} {origin : KernelData}

private theorem socketReceive (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : IOBase owner origin c.kernel)
    (ran : (Transfer.receive it addressed).run c = .ok (out, l)) : IOBase owner origin l.kernel := by
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : IoKeeps owner origin _ from act m tail
  repeat' first
    | with_reducible apply IoWalk.receive
    | with_reducible apply IoKeeps.read (Walk.Reads.errors _)
    | io_walk

private theorem socketSend (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : IOBase owner origin c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out, l)) : IOBase owner origin l.kernel := by
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : IoKeeps owner origin _ from act m tail
  repeat' first
    | with_reducible apply IoWalk.send
    | with_reducible apply IoKeeps.read (Walk.Reads.errors _)
    | io_walk

private theorem socketVector (f flags addr count writing) {c last : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : IOBase owner origin c.kernel)
    (ran : (Transfer.vector f flags addr count writing).run c = .ok (out, last)) :
    IOBase owner origin last.kernel := by
  unfold Transfer.vector at ran
  obtain ⟨i, mid, look, tail⟩ := run_bind_ok ran
  have same := Walk.Reads.importIovecs _ _ look
  have ms : IOBase owner origin mid.kernel := same ▸ m
  have ss : OnlyVsockSockets mid.kernel := same ▸ sockets
  cases i with
  | failed | empty => cases tail; exact ms
  | imported iovecs =>
    dsimp only at tail
    try simp only [pure_bind] at tail
    split at tail
    · exact socketSend _ _ ss ms tail
    · exact socketReceive _ _ ss ms tail

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : IoKeeps owner origin (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : IoKeeps owner origin (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : IOBase owner origin ctx.kernel)
    (ran : (FileOperations.read d space buf count access).run ctx = .ok (out, last)) :
    IOBase owner origin last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact IoRegular.read saved d space buf count m ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact IoWalk.pipeRead _ _ _ _ _ m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoKeeps owner origin _ from act m ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply IoKeeps.mapped
      | with_reducible apply IoKeeps.read (Walk.Reads.importIovecs ..)
      | io_walk
  · split at ran
    · cases ran; exact m
    · exact socketReceive _ _ sockets m ran

private theorem writeTarget {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : IOBase owner origin ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out, last)) :
    IOBase owner origin last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact IoRegular.write saved d space buf count m ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact IoWalk.pipeWrite _ _ _ _ _ m ran
    | exact socketSend _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoKeeps owner origin _ from act m ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply IoKeeps.mapped
      | with_reducible apply IoKeeps.read (Walk.Reads.importIovecs ..)
      | io_walk

private theorem readvTarget {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : IOBase owner origin ctx.kernel)
    (ran : (FileOperations.readv d space buf count).run ctx = .ok (out, last)) :
    IOBase owner origin last.kernel := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact IoKeeps.mapped _ (IoRegular.readv saved d space buf count) m ran
    | exact IoWalk.pipeVector _ _ _ _ _ _ m ran
    | exact socketVector _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoKeeps owner origin _ from act m ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply IoKeeps.mapped
      | with_reducible apply IoKeeps.read (Walk.Reads.importIovecs ..)
      | io_walk

private theorem writevTarget {k : KernelData} {table : FileTable} (saved : IOBase owner origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : IOBase owner origin ctx.kernel)
    (ran : (FileOperations.writev d space buf count access).run ctx = .ok (out, last)) :
    IOBase owner origin last.kernel := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact IoKeeps.mapped _ (IoRegular.writev saved d space buf count) m ran
    | exact (plain.1 _ (by assumption)).elim
    | exact IoWalk.pipeVector _ _ _ _ _ _ m ran
    | exact socketVector _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoKeeps owner origin _ from act m ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply IoKeeps.mapped
      | with_reducible apply IoKeeps.read (Walk.Reads.importIovecs ..)
      | io_walk

/-- The walk state with the two site facts the socket and descriptor branches read. -/
abbrev Inputs (owner : Tid) (origin k : KernelData) : Prop :=
  IOBase owner origin k ∧ OnlyVsockSockets k ∧ CallerTargets k

theorem Inputs.grow {k : KernelData} (h : Inputs owner origin k) (id addr count perm kind) :
    Inputs owner origin (StackGrowth.grow k id addr count perm kind) := by
  refine ⟨h.1.quiet (Quiet.grow k id addr count perm kind), ?_, h.2.2.grow id addr count perm kind⟩
  unfold StackGrowth.grow
  split <;> exact h.2.1

theorem readBody (args : Read.Arguments) {ctx last : Context} {out} (h : Inputs owner origin ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : IOBase owner origin last.kernel := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs owner origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedRead _ _ _ _ check
    have p : Inputs owner origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact readTarget h.1 d plain space _ _ _ p.2.1 p.1 r

theorem writeBody (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs owner origin ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : IOBase owner origin last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs owner origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : Inputs owner origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact writeTarget h.1 d plain space _ _ _ p.2.1 p.1 r

theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out} (h : Inputs owner origin ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out, last)) : IOBase owner origin last.kernel := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs owner origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedReadVector _ _ check
    have p : Inputs owner origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact readvTarget h.1 d space _ _ p.2.1 p.1 r

theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out} (h : Inputs owner origin ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out, last)) : IOBase owner origin last.kernel := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs owner origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedWriteVector _ _ check
    have p : Inputs owner origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact writevTarget h.1 d plain space _ _ _ p.2.1 p.1 r

end IoTargets

open Transfers in
/-- A transfer handler (0, 1, 19, 20) on behalf of its selected caller, from a kernel ready for
default delivery whose sockets are AF_VSOCK and whose caller's descriptors name transfer targets. -/
theorem transfer_sig {owner : Tid} {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : CallerTargets k) (member : nr.toNat ∈ [0, 1, 19, 20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c l : Context} {out}, IoTargets.Inputs owner k c.kernel → (op raw).run c = .ok (out, l) →
        IOBase owner k l.kernel)
      (run_ : Syscalls.execute k n raw answers cpu = .ok r) : SigStep owner k r.kernel := by
    apply sig_dispatch which _ run_
    intro last out accepted
    exact (Contracts.Sink.growing_stacks_preserves _ (IoTargets.Inputs owner k) (IOBase owner k)
      (fun _ _ _ => body) (fun _ a b c d e h => h.grow a b c d e)
      ⟨IOBase.start selected ready, sockets, targets⟩ accepted).step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with eq | eq | eq | eq
  · rw [show nr = 0 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Read.execute (.decode a)) 0 rfl (IoTargets.readBody _) ran
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Write.execute (.decode a)) 1 rfl (IoTargets.writeBody _) ran
  · rw [show nr = 19 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Readv.execute (.decode a)) 19 rfl (IoTargets.readvBody _) ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Writev.execute (.decode a)) 20 rfl (IoTargets.writevBody _) ran

/-- `read` (0): every outcome (bytes, EOF, blocked, EAGAIN, EFAULT, socket receive). -/
theorem handler_0_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  transfer_sig selected ready sockets targets (by decide) ran

/-- `write` (1): every outcome, including the caller's `SIGPIPE` (queued or fatal to its group),
`EPIPE`, `SIGXFSZ` past `RLIMIT_FSIZE`, short copies and a blocked pipe write. -/
theorem handler_1_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  transfer_sig selected ready sockets targets (by decide) ran

/-- `readv` (19). -/
theorem handler_19_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 19 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  transfer_sig selected ready sockets targets (by decide) ran

/-- `writev` (20). -/
theorem handler_20_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  transfer_sig selected ready sockets targets (by decide) ran

section Ioctl
open Walk Transfers

private theorem ioctl_body {owner : Tid} {origin : KernelData} (args : LinuxUser.Syscalls.Ioctl.Arguments)
    {ctx last : Context} {out} (m : IOBase owner origin ctx.kernel)
    (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (LinuxUser.Syscalls.Ioctl.execute args).run ctx = .ok (out, last)) :
    IOBase owner origin last.kernel := by
  have bytes (a b f) : IoKeeps owner origin (writeUserBytes a b f) :=
    IoKeeps.memory (fun r => Procs.MemoryFrame.write r)
  -- The ioctl reads the device's response as an `Nsm.Choice` (lean-x86).
  have choice (c) : IoKeeps owner origin (Nsm.Choice.read c) := by
    unfold LinuxUser.Nsm.Choice.read; repeat' io_walk
  have nsm (a b) : IoKeeps owner origin (Nsm.ioctl a b) := by
    unfold LinuxUser.Nsm.ioctl
    repeat' first
      | with_reducible apply IoKeeps.read (Walk.Reads.readBytes ..)
      | with_reducible apply bytes
      | with_reducible exact choice _
      | (with_reducible apply IoKeeps.update; intro k; exact Quiet.same)
      | io_walk
  unfold LinuxUser.Syscalls.Ioctl.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨d, c2, dRan, tail⟩ := run_bind_ok tail
  have kept := Reads.descriptor _ _ _ dRan
  have prior : IOBase owner origin c2.kernel := kept ▸ m
  cases d with
  | none => cases tail; exact prior
  | some d =>
    have number := run_descriptorContext dRan
    have kind := site table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    -- `Ioctl.execute` calls `FileOperations.ioctl` directly; its driver arm refuses `O_PATH`.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases kind with ⟨node, eq⟩ | ⟨pipe, eq⟩
    · simp only [eq] at tail
      unfold DriverFile.ioctl at tail
      suffices action : IoKeeps owner origin _ from action prior tail
      repeat' first
        | with_reducible apply nsm
        | with_reducible apply IoKeeps.mapped
        | io_walk
    · simp only [eq] at tail
      suffices action : IoKeeps owner origin _ from action prior tail
      repeat' io_walk

/-- `ioctl` (16) on the NSM device or a pipe end (`IoctlSite`), on behalf of its selected caller. -/
theorem handler_16_sig {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k)
    (site : IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  apply sig_dispatch (handler := fun a => growingStacks (LinuxUser.Syscalls.Ioctl.execute (.decode a))) rfl _ ran
  intro last out run
  exact (Contracts.Sink.growing_stacks_preserves _
    (fun u => IOBase owner k u ∧ IoctlSite (raw.arg1.setWidth 32).toNat u)
    (IOBase owner k) (fun _ _ _ h => ioctl_body _ h.1 h.2)
    (fun _ a b c d e h => ⟨h.1.quiet (Quiet.grow _ a b c d e), h.2.grow a b c d e⟩)
    ⟨IOBase.start selected ready, site⟩ run).step

end Ioctl

end ProvableZdr.Gate.Proof.KfSigkill
