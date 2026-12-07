import ProvableZdr.Gate.Proof.Machine.ChildHandlers
import ProvableZdr.Gate.Proof.Files.VsockReceive

/-! # Transfer leaves of the child reply cases

`read` (0), `write` (1), `readv` (19) and `writev` (20) on the kinds of open description a reached
task holds: a regular file, a pipe end, an AF_VSOCK socket, a driver file. A descriptor of the
calling task is never a tty, an eventfd or a timerfd (`CallerTargets`, which the machine invariant
gives from `Pid1Fds` and `ChildFds`), and a write to a pipe without a reader takes the default
`SIGPIPE` path of a kernel that is ready for default delivery. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Walk

/-! ## Steps that only read -/

/-- `op` only reads: no successful run changes the kernel. -/
def Reads {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last value}, op.run ctx = .ok (value, last) → last.kernel = ctx.kernel

namespace Reads

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Reads a)
    (rest : ∀ x, Reads (f x)) : Reads (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (rest x right).trans (first left)

theorem ret {α : Type} (x : α) : Reads (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; rfl

theorem stop {α : Type} (err : Stop) : Reads (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState : Reads (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; rfl

theorem answer : Reads readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Reads yes)
    (right : Reads no) : Reads (if c then yes else no) := by
  split <;> assumption

theorem action {α : Type} {op : SysM α} (reads : Reads op) : Action op := by
  intro ctx last value ran
  rw [reads ran]
  exact .refl _

theorem protocols {α : Type} {op : SysM α} (reads : Reads op) : Files.PreservesProtocols op := by
  intro ctx value next old ran
  rw [reads ran]
  exact old

end Reads

/-- One structural step of a walk that only reads. -/
macro "reads_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.Reads.getState
  | with_reducible exact Walk.Reads.answer
  | with_reducible apply Walk.Reads.ret
  | with_reducible apply Walk.Reads.stop
  | with_reducible refine Walk.Reads.bind ?_ (fun _ => ?_)
  | with_reducible apply Walk.Reads.branch
  | split)

namespace Reads

theorem task : Reads getCurrentTask := by unfold getCurrentTask; repeat' reads_step
theorem space : Reads getAddressSpace := by unfold getAddressSpace; repeat' reads_step
theorem table : Reads getFileTable := by unfold getFileTable; repeat' reads_step
theorem succeeds (err : Errno) : Reads (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' reads_step
theorem errors (es : List Errno) : Reads (readErrorAnswer? es) := by
  unfold readErrorAnswer?; repeat' reads_step

theorem descriptor (k : KernelData) (table : FileTable) (n : Nat) :
    Reads (LinuxUser.Syscalls.Files.descriptorContext? k table n) := by
  unfold LinuxUser.Syscalls.Files.descriptorContext?
  repeat' reads_step

theorem access (a : AddressSpace.Access) (addr count : Nat) :
    Reads (checkUserAccess a addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | (rintro _ _ _ ⟨⟩; rfl)
    | reads_step

theorem peekAnswer : Reads peekAnswer? := by
  unfold peekAnswer?; repeat' reads_step

/-- `peekError?` (lean-x86): the next answer's error, left unread. -/
theorem peekError : Reads peekError? := by
  unfold peekError?; repeat' first | with_reducible exact peekAnswer | reads_step

theorem readBytes (addr : BitVec 64) (count : Nat) : Reads (readUserBytes addr count) := by
  unfold readUserBytes
  repeat' first
    | with_reducible apply access
    | with_reducible apply succeeds
    | with_reducible exact space
    | reads_step

open LinuxUser.Syscalls.Files in
theorem importIovecs (vector : BitVec 64) (count : Nat) : Reads (importUserIovecs vector count) := by
  have allocation : Reads (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read
    repeat' first | with_reducible exact peekError | reads_step
  have loop (n : Nat) (xs : List Iovec) : Reads (copyIovecs.loop vector.toNat n xs) := by
    induction n generalizing xs with
    | zero => rintro _ _ _ ⟨⟩; rfl
    | succ n ih =>
      simp only [copyIovecs.loop]
      repeat' first
        | with_reducible apply readBytes
        | with_reducible apply access
        | with_reducible exact space
        | with_reducible apply ih
        | reads_step
  have copied : Reads (copyIovecs vector.toNat count) := by
    unfold copyIovecs
    repeat' first | with_reducible apply loop | reads_step
  unfold importUserIovecs
  repeat' first | with_reducible exact allocation | with_reducible exact copied | reads_step

end Reads

/-! ## Loops that may return early -/

/-- An early return carried in a loop's state is not a signal-frame restore. -/
def EarlyOk {σ : Type} (r : Option Outcome × σ) : Prop := ∀ out, r.1 = some out → NoRestore out

theorem EarlyOk.none {σ : Type} (s : σ) : EarlyOk (none, s) := by
  intro out eq; cases eq

theorem EarlyOk.returns {σ : Type} (value : BitVec 64) (s : σ) :
    EarlyOk (some (Outcome.returns value), s) := by
  intro out eq; cases eq; exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩

theorem EarlyOk.done_none {σ : Type} (s : σ) :
    Yields (pure (ForInStep.done ((Option.none : Option Outcome), s)) : SysM _)
      (fun step => EarlyOk step.value) :=
  @Yields.ret _ (fun step => EarlyOk step.value) (ForInStep.done (Option.none, s)) (EarlyOk.none s)

theorem EarlyOk.yield_none {σ : Type} (s : σ) :
    Yields (pure (ForInStep.yield ((Option.none : Option Outcome), s)) : SysM _)
      (fun step => EarlyOk step.value) :=
  @Yields.ret _ (fun step => EarlyOk step.value) (ForInStep.yield (Option.none, s)) (EarlyOk.none s)

theorem EarlyOk.done_returns {σ : Type} (value : BitVec 64) (s : σ) :
    Yields (pure (ForInStep.done (some (Outcome.returns value), s)) : SysM _)
      (fun step => EarlyOk step.value) :=
  @Yields.ret _ (fun step => EarlyOk step.value) (ForInStep.done (some (.returns value), s))
    (EarlyOk.returns value s)

/-- The early return a finished loop carries. -/
theorem EarlyOk.yields {σ : Type} {r : Option Outcome × σ} (good : EarlyOk r) {out : Outcome}
    (eq : r.1 = some out) : Yields (pure out : SysM Outcome) NoRestore :=
  @Yields.ret _ NoRestore out (good out eq)

/-- A loop over a list that keeps an invariant of its state. -/
theorem Yields.loop {α β : Type} (inv : β → Prop) (items : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (start : inv init)
    (each : ∀ x b, inv b → Yields (f x b) (fun step => inv step.value)) :
    Yields (forIn items init f) inv := by
  induction items generalizing init with
  | nil => exact Yields.ret init start
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Yields.bind_post (each x init start) (fun step kept => ?_)
    cases step with
    | done b => exact Yields.ret b kept
    | yield b => exact ih b kept

/-- The same over a range. -/
theorem Yields.range {β : Type} (inv : β → Prop) (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → SysM (ForInStep β)) (start : inv init)
    (each : ∀ x b, inv b → Yields (f x b) (fun step => inv step.value)) :
    Yields (forIn r init f) inv := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Yields.loop inv _ init f start each

theorem Ends.carried {k : KernelData} {op : SysM Outcome} («ends» : Ends k op) : From k op :=
  fun prior ran => («ends» prior ran).1

theorem Ends.exits {k : KernelData} : Ends k (pure Outcome.exits : SysM Outcome) :=
  Ends.of_yields Yields.exits

/-- Run a carried tail on a run in hand. -/
theorem Ends.run {origin : KernelData} {op : SysM Outcome} {ctx last : Context} {out : Outcome}
    («ends» : Ends origin op) (prior : Handled origin ctx.kernel) (ran : op.run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := «ends» prior ran

theorem discardAnswer : Action (discard readAnswer) := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; exact .refl _

/-! ## Sending a signal to the caller -/

theorem prepare (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32) :
    Action (SendSignal.prepare target receiver signal code) := by
  unfold SendSignal.prepare
  repeat' first
    | with_reducible exact task
    | with_reducible exact process
    | with_reducible apply Handlers.discardStop
    | with_reducible apply Handlers.sendAction
    | with_reducible apply Handlers.sendIgnored
    | with_reducible apply Handlers.queueEntry
    | walk_step

theorem queue (target : Tid) (info : Signal.Info) : Action (SendSignal.queue target info) :=
  update (fun kernel => kernel.modifyTask target fun task =>
      { task with pendingSignals := task.pendingSignals ++ [info] })
    (fun k => Handled.modifyTask k _ _ (fun _ => ⟨rfl, rfl, fun _ p => p, fun _ w => w, fun none => none⟩)
      (fun _ => rfl))

/-- The caller sends itself `SIGXFSZ`, which never kills. -/
theorem fileSizeSignal : Action SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  repeat' first
    | with_reducible exact current
    | with_reducible exact task
    | with_reducible apply prepare
    | with_reducible apply queue
    | walk_step

/-- A signal sent to a thread of the caller's group, from a kernel that is ready for default
delivery: it is dropped, queued, or kills the group through the fatal exit queue. -/
theorem Ends.signal {origin : KernelData} (ready : Files.DeliveryReady origin) (target : Tid)
    (receiver : Task) (signal : Nat) (code : BitVec 32) :
    Ends origin (Tkill.send target receiver signal code) := by
  unfold Tkill.send SendSignal.killCaller
  repeat' first
    | exact Ends.fatal ready _ _
    | with_reducible apply From.of_action (prepare ..)
    | with_reducible apply From.of_action (queue ..)
    | ends_step
    | from_step

end Walk

/-! ## Pipe ends -/

theorem Quiet.notifyPipeReaders (k : KernelData) (id : PipeId) (events : BitVec 32) :
    Quiet k (k.notifyPipeReaders id events) := Quiet.openFiles k _ (FilesKept.mapEpolls k _)

theorem Quiet.notifyPipeWriters (k : KernelData) (id : PipeId) (events : BitVec 32) :
    Quiet k (k.notifyPipeWriters id events) := Quiet.openFiles k _ (FilesKept.mapEpolls k _)

namespace Transfers
open Walk

section PipeEnds
open LinuxUser.Syscalls.Pipe

theorem pipeOf (id : PipeId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' walk_step

private theorem setPipe (id : PipeId) (pipe : LinuxUser.Pipe) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) :=
  update (fun kernel => { kernel with pipes := kernel.pipes.insert id pipe })
    (fun _ => .of_quiet Quiet.same)

private theorem notifyReaders (id : PipeId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  update (·.notifyPipeReaders id (Poll.readableMask.setWidth 32))
    (fun k => .of_quiet (Quiet.notifyPipeReaders k _ _))

private theorem notifyWriters (id : PipeId) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) :=
  update (·.notifyPipeWriters id (Poll.writableMask.setWidth 32))
    (fun k => .of_quiet (Quiet.notifyPipeWriters k _ _))

theorem notifyAfterWrite (id : PipeId) (first : Bool) : Action
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | walk_step

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Action (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible apply copy_end
    | with_reducible refine loop _ _ _ (fun _ _ => ?_)
    | walk_step

theorem readBuffers (buffers : List UserBuffer) (count : Nat) (fault : Option Nat) :
    Action (LinuxUser.Syscalls.Files.readBuffers buffers count fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first
    | with_reducible apply access
    | with_reducible exact space
    | with_reducible refine loop _ _ _ (fun _ _ => ?_)
    | walk_step

theorem peek (n : Nat) : Action (peekAnswers n) := by
  unfold peekAnswers; repeat' walk_step

theorem discarded {α : Type} {op : SysM α} (act : Action op) : Action (discard op) := by
  intro ctx last v ran
  obtain ⟨x, mid, first, rest⟩ := run_bind_ok (show (op >>= fun _ => pure PUnit.unit).run ctx = _ from ran)
  cases rest
  exact act first

theorem count : Action readCount := by
  unfold readCount; repeat' walk_step

/-- The bound the pipe read pass (lean-x86) puts on the reply's count. -/
theorem ofCount (available n : Nat) : Action (Pipe.ReadChoice.ofCount available n) := by
  unfold Pipe.ReadChoice.ofCount; repeat' walk_step

/-- The failure choice of the pipe write pass (lean-x86). -/
theorem pipeWriteChoice (chunks : Nat) : Action (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peek _ | with_reducible apply discarded | walk_step

theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) : Yields
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible exact Transfers.count
    | with_reducible apply ofCount
    | with_reducible apply discarded
    | with_reducible apply pipeOf
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyReaders
    | with_reducible apply notifyWriters
    | yields_step
    | walk_step

private theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) : Yields
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count) NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply readPass
    | with_reducible apply pipeOf
    | yields_step
    | walk_step

/-- A read from a pipe end. -/
theorem pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Yields (Pipe.read file opened id buffer count) NoRestore :=
  readIterator _ _ _ _ _

set_option maxHeartbeats 3000000 in
theorem writePass {origin : KernelData} (ready : Files.DeliveryReady origin)
    (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Ends origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | exact Ends.carried (Ends.signal ready _ _ _ _)
    | with_reducible exact Ends.exits
    | with_reducible apply From.of_action (pipeOf _)
    | with_reducible apply From.of_action (setPipe ..)
    | with_reducible apply From.of_action (notifyAfterWrite ..)
    | with_reducible apply From.of_action (notifyReaders _)
    | with_reducible exact From.of_action discardAnswer
    | with_reducible apply From.of_action (pipeWriteChoice _)
    | with_reducible refine From.of_action (loop _ _ _ (fun _ _ => ?_))
    | with_reducible apply readBuffers
    | ends_step
    | from_step
    | walk_step

/-- A write to a pipe end, from a kernel that is ready for default delivery. -/
theorem pipeWrite {origin : KernelData} (ready : Files.DeliveryReady origin) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Ends origin (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  repeat' first
    | with_reducible exact writePass ready ..
    | ends_step
    | from_step

/-- `readv` or `writev` on a pipe end. -/
theorem pipeVector {origin : KernelData} (ready : Files.DeliveryReady origin) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (address : BitVec 64) (count : BitVec 32) (writing : Bool) :
    Ends origin (Pipe.vector file opened id address count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible exact writePass ready ..
    | with_reducible exact Ends.of_yields (readIterator ..)
    | with_reducible apply From.of_action (Reads.importIovecs ..).action
    | ends_step
    | from_step

end PipeEnds

/-! ## Regular files -/

end Transfers

/-- A file position moves after a quiet step, for a description the step started with. -/
theorem Quiet.offset_after {k u : KernelData} (quiet : Quiet k u) {id : OpenFileId} {file : OpenFile}
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    Quiet k (u.setOpenFileOffset id file n) := by
  refine ⟨quiet.tasks, quiet.processes, quiet.host, quiet.current, quiet.tables, quiet.exe, ?_,
    quiet.files.execs⟩
  intro other after got
  simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert] at got
  split at got
  · rename_i eq
    cases got
    obtain rfl : id = other := Std.LawfulEqCmp.eq_of_compare eq
    exact ⟨file, found, rfl, .refl _⟩
  · exact quiet.files.opened other after (by simpa only [Std.TreeMap.get?_eq_getElem?] using got)

theorem Quiet.removePrivileges (k : KernelData) (file : FileId) (credentials : Credentials) :
    Quiet k (k.removeFilePrivileges file credentials) := Quiet.same

theorem Quiet.writeFile (k : KernelData) (file : FileId) (position : Nat) (bytes : List UInt8) :
    Quiet k (k.writeFile file position bytes) := by
  unfold KernelData.writeFile
  repeat' first
    | exact Quiet.refl _
    | exact Quiet.same
    | (refine Quiet.trans ?_ (Handlers.syncFile _ _); exact Quiet.same)
    | split

theorem Quiet.written (k : KernelData) (file : FileId) (position : Nat) (bytes : List UInt8)
    (credentials : Credentials) :
    Quiet k ((k.writeFile file position bytes).removeFilePrivileges file credentials) :=
  (Quiet.writeFile k file position bytes).trans (Quiet.removePrivileges _ file credentials)

theorem Quiet.iovecs {k u : KernelData} {buffers : List LinuxUser.Syscalls.Files.Iovec}
    {bytes : List UInt8} (ok : LinuxUser.Syscalls.Files.writeIovecBytes k buffers bytes = some u) :
    Quiet k u := by
  induction buffers generalizing k bytes with
  | nil =>
    simp only [LinuxUser.Syscalls.Files.writeIovecBytes] at ok
    cases ok
    exact .refl _
  | cons buffer rest ih =>
    cases bytes with
    | nil =>
      simp only [LinuxUser.Syscalls.Files.writeIovecBytes] at ok
      cases ok
      exact .refl _
    | cons b bs =>
      simp only [LinuxUser.Syscalls.Files.writeIovecBytes, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at ok
      obtain ⟨mid, copied, tail⟩ := ok
      exact (Quiet.copy copied).trans (ih tail)

namespace Transfers
open Walk

section RegularFiles
open LinuxUser.Syscalls.Files

theorem deviceGap (call : String) (metadata : FileMetadata) :
    Action (gapOnDeviceNodeOrDevtmpfsFile call metadata) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' walk_step

/-- The direct-I/O gap (lean-x86), which replaced the device-node gap. -/
theorem directGap {k : KernelData} {table : FileTable} (call : String) (file : FileContext k table) :
    Action (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' walk_step

theorem peekAnswerStep : Action peekAnswer? := by
  unfold peekAnswer?; repeat' walk_step

theorem peekErrorStep : Action peekError? := by
  unfold peekError?
  repeat' first | with_reducible exact peekAnswerStep | walk_step

theorem holds (r : Recorded Bool) (fact : MissingFact) : Action (r.requireHolds fact) := by
  unfold Recorded.requireHolds liftRequire
  repeat' walk_step

theorem limit (resource : Nat) : Action (resourceLimit resource) := by
  unfold resourceLimit
  repeat' first
    | with_reducible exact process
    | with_reducible apply required
    | walk_step

theorem iovecsAccess (a : AddressSpace.Access) (buffers : List Iovec) (count : Nat) :
    Action (checkIovecsAccess a buffers count) := by
  induction buffers generalizing count with
  | nil =>
    simp only [checkIovecsAccess]
    apply ret
  | cons buffer rest ih =>
    cases count with
    | zero =>
      simp only [checkIovecsAccess]
      apply ret
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first
        | with_reducible apply access
        | with_reducible apply ih
        | walk_step

theorem readChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : ReadTransferContext) (regular : Option (ReadRegularContext k context)) :
    Action (readTransferChoice call position k context regular) := by
  unfold readTransferChoice
  repeat' walk_step

theorem writeError (error : Errno) : Action (WriteError.read error) := by
  unfold WriteError.read
  repeat' walk_step

theorem beforeCeiling (metadata : FileMetadata) :
    Action (WriteError.readBeforeSizeCeiling metadata) := by
  unfold WriteError.readBeforeSizeCeiling
  repeat' first
    | with_reducible exact peekAnswerStep
    | with_reducible apply writeError
    | walk_step

theorem beforeSeal (metadata : FileMetadata) (changes : Bool) :
    Action (WriteError.readBeforeSeal metadata changes) := by
  unfold WriteError.readBeforeSeal
  repeat' first
    | with_reducible exact peekAnswerStep
    | walk_step

theorem atLimit (metadata : FileMetadata) : Action (WriteError.readAtFileSizeLimit metadata) := by
  unfold WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' first
    | with_reducible exact fileSizeSignal
    | with_reducible exact peekErrorStep
    | with_reducible exact peekAnswerStep
    | with_reducible apply beforeCeiling
    | walk_step

/-- The refusal of a write to an immutable file (lean-x86). -/
theorem immutable (call : String) (metadata : FileMetadata) : Action (immutableRefusal? call metadata) := by
  unfold immutableRefusal?
  repeat' first
    | with_reducible exact peekAnswerStep
    | with_reducible apply writeError
    | walk_step

theorem limitRefusal (metadata : FileMetadata) (openFile : OpenFile) (limit : ResourceLimit)
    (position request : Nat) : Action (limitRefusal? metadata openFile limit position request) := by
  unfold limitRefusal?
  repeat' first
    | with_reducible apply atLimit
    | with_reducible apply beforeCeiling
    | walk_step

theorem writeChoice (call : String) (position : TransferPosition) (k : KernelData)
    (context : WriteTransferContext) (metadata : FileMetadata)
    (regular : Option (WriteRegularContext k context)) :
    Action (writeTransferChoice call position k context metadata regular) := by
  unfold writeTransferChoice
  repeat' first
    | with_reducible apply holds
    | with_reducible apply writeError
    | walk_step

/-- The refusals a regular-file write meets before its transfer. -/
theorem writeRefusal {origin k : KernelData} (saved : Handled origin k) (call : String)
    (metadata : FileMetadata) (credentials : Credentials) (file : FileId) (openFile : OpenFile)
    (limit : ResourceLimit) (seals : FileSeals) (size position request : Nat) (follows : Bool)
    (checkSource : Nat → SysM Unit) (source : ∀ n, Action (checkSource n)) :
    From origin (writeRefusal? k call metadata credentials file openFile limit seals size position
      request follows checkSource) := by
  unfold writeRefusal?
  repeat' first
    | (apply From.effect; exact saved.trans (.of_quiet (Quiet.removePrivileges ..)))
    | with_reducible apply From.of_action (limitRefusal ..)
    | with_reducible apply From.of_action (holds ..)
    | with_reducible apply From.of_action (beforeSeal ..)
    | with_reducible apply From.of_action (source _)
    | from_step

/-- `Outcome.returns <$> body`, carried from an earlier kernel. -/
theorem Ends.returning {k : KernelData} {body : SysM (BitVec 64)} (footprint : From k body) :
    Ends k (Outcome.returns <$> body) := by
  intro ctx last out prior ran
  rw [StateT.run_map] at ran
  cases inner : body.run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact ⟨footprint prior inner, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩

private theorem readEffect {origin k : KernelData} {table : FileTable} (saved : Handled origin k)
    (context : Read.FileTarget.Context k table) (choice : Read.FileTarget.Choice k context) :
    From origin (Read.effect k (.file context) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply From.effect; exact saved.trans (.of_quiet (Quiet.offset_after (Quiet.copy (by assumption)) context.openFilePresent _)))
    | (apply From.effect; exact saved.trans (.of_quiet (Quiet.copy (by assumption))))
    | from_step

/-- `read` on a regular file. -/
theorem readFile {origin k : KernelData} {table : FileTable} (saved : Handled origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Ends origin (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible refine Ends.returning ?_
    | with_reducible apply readEffect saved
    | with_reducible apply From.of_action (deviceGap ..)
    | with_reducible apply From.of_action (directGap ..)
    | with_reducible apply From.of_action (immutable ..)
    | with_reducible apply From.of_action (readChoice ..)
    | ends_step
    | from_step

private theorem readvChoice {k : KernelData} {table : FileTable} (context : Readv.Context k table)
    (regular : Option (ReadIovecRegularContext k context.toTransfer)) :
    Action (Readv.Choice.read k context regular) := by
  unfold Readv.Choice.read
  repeat' walk_step

private theorem readvEffect {origin k : KernelData} {table : FileTable} (saved : Handled origin k)
    (context : Readv.Context k table) (choice : Readv.Choice k context) :
    From origin (Readv.effect k context choice) := by
  unfold Readv.effect
  repeat' first
    | (apply From.effect; exact saved.trans (.of_quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) context.openFilePresent _)))
    | (apply From.effect; exact saved.trans (.of_quiet (Quiet.iovecs (by assumption))))
    | from_step

/-- `readv` on a regular file. -/
theorem readvFile {origin k : KernelData} {table : FileTable} (saved : Handled origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    From origin (Readv.executeFile d space vector count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect saved
    | with_reducible apply From.of_action (Reads.importIovecs ..).action
    | with_reducible apply From.of_action (deviceGap ..)
    | with_reducible apply From.of_action (directGap ..)
    | with_reducible apply From.of_action (immutable ..)
    | with_reducible apply From.of_action (iovecsAccess ..)
    | with_reducible apply From.of_action (readvChoice ..)
    | from_step

private theorem writeEffect {k : KernelData} {table : FileTable}
    (context : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k context) :
    Quiet k (Write.effect k (.file context) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact Quiet.refl _
    | exact Quiet.removePrivileges ..
    | exact Quiet.offset_after (Quiet.written ..) context.openFilePresent _
    | exact Quiet.written ..
    | split

set_option maxHeartbeats 2000000 in
/-- `write` on a regular file. -/
theorem writeFile {origin k : KernelData} {table : FileTable} (saved : Handled origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64) :
    Ends origin (Write.executeFile d space buffer count) := by
  unfold Write.executeFile WriteKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | with_reducible refine Ends.returning ?_
    | (apply From.effect; exact saved.trans (.of_quiet (writeEffect ..)))
    | (with_reducible apply writeRefusal saved; intro n; exact access ..)
    | with_reducible apply From.of_action (deviceGap ..)
    | with_reducible apply From.of_action (directGap ..)
    | with_reducible apply From.of_action (immutable ..)
    | with_reducible apply From.of_action (limit _)
    | with_reducible apply From.of_action (limitRefusal ..)
    | with_reducible apply From.of_action (access ..)
    | with_reducible apply From.of_action (writeChoice ..)
    | ends_step
    | from_step

private theorem writevChoice {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) :
    Action (Writev.Choice.read k (.file context)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Action (α := Writev.FileTarget.Choice k context) _
  repeat' first
    | with_reducible apply holds
    | with_reducible apply writeError
    | walk_step

private theorem writevEffect {k : KernelData} {table : FileTable}
    (context : Writev.FileTarget.Context k table) (choice : Writev.FileTarget.Choice k context) :
    Quiet k (Writev.effect k (.file context) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact Quiet.refl _
    | exact Quiet.removePrivileges ..
    | exact Quiet.offset_after (Quiet.written ..) context.openFilePresent _
    | exact Quiet.written ..
    | split

set_option maxHeartbeats 2000000 in
/-- `writev` on a regular file. -/
theorem writevFile {origin k : KernelData} {table : FileTable} (saved : Handled origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    From origin (Writev.executeFile d space vector count) := by
  unfold Writev.executeFile WriteIovecKnownContext.refusal? requireUnsealedWrite
  repeat' first
    | (apply From.effect; exact saved.trans (.of_quiet (writevEffect ..)))
    | (with_reducible apply writeRefusal saved; intro n; exact iovecsAccess ..)
    | with_reducible apply From.of_action (Reads.importIovecs ..).action
    | with_reducible apply From.of_action (deviceGap ..)
    | with_reducible apply From.of_action (directGap ..)
    | with_reducible apply From.of_action (immutable ..)
    | with_reducible apply From.of_action (limit _)
    | with_reducible apply From.of_action (limitRefusal ..)
    | with_reducible apply From.of_action (writevChoice ..)
    | from_step

end RegularFiles

/-! ## AF_VSOCK sockets -/

theorem Ends.ret {k : KernelData} {out : Outcome} (good : NoRestore out) :
    Ends k (pure out : SysM Outcome) :=
  Ends.of_yields (Yields.ret out good)

/-- A step whose value is tracked, before a carried tail. -/
theorem Ends.after {k : KernelData} {α : Type} {op : SysM α} {mid : α → Prop}
    {f : α → SysM Outcome} (first : Yields op mid) (rest : ∀ v, mid v → Ends k (f v)) :
    Ends k (op >>= f) := by
  intro ctx last out prior ran
  obtain ⟨v, between, left, right⟩ := run_bind_ok ran
  obtain ⟨handled, known⟩ := first left
  exact rest v known (prior.trans handled) right

/-- A carried tail whose outcome the rest of the handler may pass on. -/
theorem Ends.seq_post {k : KernelData} {op : SysM Outcome} {f : Outcome → SysM Outcome}
    (first : Ends k op) (rest : ∀ v, NoRestore v → Ends k (f v)) : Ends k (op >>= f) := by
  intro ctx last out prior ran
  obtain ⟨v, between, left, right⟩ := run_bind_ok ran
  obtain ⟨handled, known⟩ := first prior left
  exact rest v known handled right

section Sockets
open LinuxUser.Syscalls.Socket

theorem vsockHeld (file : OpenFileId) : Action
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' walk_step
  all_goals rintro _ _ _ ⟨⟩

theorem messageGather (buffers : List UserBuffer) (count : Nat) :
    Action (Message.gather buffers count) := by
  unfold Message.gather
  repeat' first
    | with_reducible apply readBuffers
    | with_reducible apply succeeds
    | with_reducible exact peek _
    | with_reducible exact discardAnswer
    | with_reducible apply discarded (readBuffers ..)
    | walk_step

private theorem vsockWait (iter : SocketTransfer) (wait : VsockWait) : Yields
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) iter wait)
    NoRestore := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  unfold Stream.stopped
  repeat' first
    | with_reducible exact task
    | yields_step
    | walk_step

/-- A broken stream: `SIGPIPE` to the caller unless the call asked for none, then `EPIPE`. -/
theorem brokenPipe {origin : KernelData} (ready : Files.DeliveryReady origin) (completed : Nat)
    (flags : BitVec 32) : Ends origin (Stream.brokenPipe completed flags) := by
  unfold Stream.brokenPipe Stream.stopped
  repeat' first
    | (refine Ends.seq_post (Ends.signal ready _ _ _ _) (fun _ good => ?_))
    | (exact Ends.ret (by assumption))
    | ends_step
    | from_step

set_option maxHeartbeats 2000000 in
/-- The AF_VSOCK receive. -/
theorem vsockReceive (iter : SocketTransfer) (resuming : Bool) :
    Yields (Vsock.receive iter resuming) NoRestore := by
  unfold Vsock.receive
  repeat' first
    | with_reducible exact vsockWait ..
    | (refine Yields.bind_post (vsockWait ..) (fun _ good => Yields.ret _ good))
    | with_reducible apply vsockHeld
    | with_reducible apply Handlers.vsockSetState
    | with_reducible exact count
    | with_reducible apply scatterCount
    | yields_step
    | walk_step

set_option maxHeartbeats 2000000 in
/-- The AF_VSOCK send, from a kernel that is ready for default delivery. -/
theorem vsockSend {origin : KernelData} (ready : Files.DeliveryReady origin) (iter : SocketTransfer) :
    Ends origin (Vsock.send iter) := by
  unfold Vsock.send Stream.stopped
  repeat' first
    | exact brokenPipe ready _ _
    | with_reducible exact Ends.of_yields (vsockWait ..)
    | (refine Ends.after (Yields.range EarlyOk _ _ _ (EarlyOk.none _) (fun _ _ kept => ?_)) (fun _ good => ?_))
    | with_reducible exact EarlyOk.done_none _
    | with_reducible exact EarlyOk.yield_none _
    | with_reducible exact EarlyOk.done_returns _ _
    | (exact Ends.of_yields (EarlyOk.yields (by assumption) (by assumption)))
    | with_reducible apply From.of_action (vsockHeld _)
    | with_reducible apply errors
    | with_reducible apply messageGather
    | with_reducible apply Handlers.inetEmit
    | with_reducible apply Handlers.vsockSetState
    | ends_step
    | from_step
    | yields_step
    | walk_step

/-- A socket receive in a kernel whose sockets are all AF_VSOCK. -/
theorem socketReceive {origin : KernelData} (iter : SocketTransfer) (addressed : Bool)
    {ctx last : Context} {out : Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (prior : Handled origin ctx.kernel)
    (ran : (Transfer.receive iter addressed).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  clear ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  refine Ends.run ?_ prior tail
  repeat' first
    | with_reducible exact Ends.of_yields (vsockReceive ..)
    | with_reducible apply From.of_action (errors _)
    | ends_step
    | from_step

/-- A socket send in a kernel whose sockets are all AF_VSOCK. -/
theorem socketSend {origin : KernelData} (ready : Files.DeliveryReady origin)
    (iter : SocketTransfer) (addressed : Bool)
    {ctx last : Context} {out : Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (prior : Handled origin ctx.kernel)
    (ran : (Transfer.send iter addressed).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  clear ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  refine Ends.run ?_ prior tail
  repeat' first
    | with_reducible exact vsockSend ready ..
    | with_reducible apply From.of_action (errors _)
    | ends_step
    | from_step

/-- `readv` or `writev` on a socket. -/
theorem socketVector {origin : KernelData} (ready : Files.DeliveryReady origin) (file : OpenFileId)
    (flags : BitVec 32) (address : BitVec 64) (count : BitVec 32) (write : Bool)
    {ctx last : Context} {out : Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (prior : Handled origin ctx.kernel)
    (ran : (Transfer.vector file flags address count write).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold Transfer.vector at ran
  obtain ⟨imported, mid, read, ran⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ read
  have sockets' : OnlyVsockSockets mid.kernel := by rw [same]; exact sockets
  have prior' : Handled origin mid.kernel := by rw [same]; exact prior
  cases imported with
  | failed error => cases ran; exact ⟨prior', ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
  | empty => cases ran; exact ⟨prior', ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
  | imported iovecs =>
    dsimp only at ran
    try simp only [pure_bind] at ran
    split at ran
    · exact socketSend ready _ _ sockets' prior' ran
    · exact socketReceive _ _ sockets' prior' ran

end Sockets

/-! ## The transfer of each kind of description -/

/-- The descriptions a reached task transfers on carry no tty, eventfd or timerfd. -/
def TransferTarget (target : OpenTarget) : Prop :=
  (∀ tty, target ≠ .tty tty) ∧ (∀ state, target ≠ .eventfd state) ∧
    ∀ state, target ≠ .timerfd state

theorem TransferTarget.file (id : FileId) : TransferTarget (.file id) := ⟨nofun, nofun, nofun⟩
theorem TransferTarget.pipe (id : PipeId) : TransferTarget (.pipe id) := ⟨nofun, nofun, nofun⟩
theorem TransferTarget.socket (id : SocketId) : TransferTarget (.socket id) :=
  ⟨nofun, nofun, nofun⟩
theorem TransferTarget.driver (file : DriverFile) : TransferTarget (.driver file) :=
  ⟨nofun, nofun, nofun⟩

/-- Every descriptor of the calling task names a `TransferTarget`. -/
def CallerTargets (k : KernelData) : Prop :=
  ∀ table fd entry file, k.currentFileTable? = some table →
    table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some file → TransferTarget file.target

theorem CallerTargets.grow {k : KernelData} (targets : CallerTargets k) (id : AddressSpaceId)
    (start count : Nat) (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    CallerTargets (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact targets

section Targets
open LinuxUser.Syscalls.Files

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) :
    Action (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) :
    Action (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact ret _

variable {origin k : KernelData} {table : FileTable}

theorem readTarget (saved : Handled origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target)
    (space : AddressSpace) (buffer count : BitVec 64)
    (access : ReadBuffer d buffer.toNat count.toNat) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Handled origin ctx.kernel)
    (ran : (FileOperations.read d space buffer count access).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact readFile saved d space buffer count prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact Ends.run (Ends.of_yields (pipeRead _ _ _ _ _)) prior ran
    | (cases ran; done)
    | skip
  · refine Ends.run ?_ prior ran
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverRead (by assumption) _)
      | ends_step
      | from_step
  · split at ran
    · cases ran; exact ⟨prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
    · exact socketReceive _ _ sockets prior ran

theorem writeTarget (ready : Files.DeliveryReady origin) (saved : Handled origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target)
    (space : AddressSpace) (buffer count : BitVec 64)
    (access : WriteBuffer d buffer.toNat count.toNat) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Handled origin ctx.kernel)
    (ran : (FileOperations.write d space buffer count access).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact writeFile saved d space buffer count prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite ready _ _ _ _ _ prior ran
    | exact socketSend ready _ _ sockets prior ran
    | (cases ran; done)
    | skip
  · refine Ends.run ?_ prior ran
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverWrite (by assumption) _)
      | ends_step
      | from_step

theorem readvTarget (ready : Files.DeliveryReady origin) (saved : Handled origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (vector : BitVec 64)
    (count : BitVec 32) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Handled origin ctx.kernel)
    (ran : (FileOperations.readv d space vector count).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact Ends.returning (readvFile saved d space vector count) prior ran
    | exact pipeVector ready _ _ _ _ _ _ prior ran
    | exact socketVector ready _ _ _ _ _ sockets prior ran
    | (cases ran; done)
    | skip
  · refine Ends.run ?_ prior ran
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverRead (by assumption) _)
      | with_reducible apply From.of_action (Reads.importIovecs ..).action
      | ends_step
      | from_step

theorem writevTarget (ready : Files.DeliveryReady origin) (saved : Handled origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (prior : Handled origin ctx.kernel)
    (ran : (FileOperations.writev d space vector count access).run ctx = .ok (out, last)) :
    Handled origin last.kernel ∧ NoRestore out := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact Ends.returning (writevFile saved d space vector count) prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector ready _ _ _ _ _ _ prior ran
    | exact socketVector ready _ _ _ _ _ sockets prior ran
    | (cases ran; done)
    | skip
  · refine Ends.run ?_ prior ran
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply From.of_action (driverWrite (by assumption) _)
      | with_reducible apply From.of_action (Reads.importIovecs ..).action
      | ends_step
      | from_step

end Targets

/-! ## The handlers -/

/-- A handler body at a reply site: the kernel is ready for default delivery, its sockets are
AF_VSOCK and the caller's descriptors name transfer targets. -/
def AtSite (body : SysM Outcome) : Prop :=
  ∀ {ctx last out}, Files.DeliveryReady ctx.kernel → OnlyVsockSockets ctx.kernel →
    CallerTargets ctx.kernel → body.run ctx = .ok (out, last) →
    Handled ctx.kernel last.kernel ∧ NoRestore out

theorem AtSite.retry {body : SysM Outcome} (keep : AtSite body) : AtSite (growingStacks body) := by
  intro ctx next v ready old targets ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ready old targets ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · have grown (id start count permissions kind) :
            OnlyVsockSockets (StackGrowth.grow state id start count permissions kind) := by
          unfold StackGrowth.grow
          split <;> exact old
        have quiet (id start count permissions kind) :=
          Handled.of_quiet (Quiet.grow state id start count permissions kind)
        obtain ⟨handled, good⟩ := ih _ ((quiet _ _ _ _ _).ready ready) (grown _ _ _ _ _)
          (targets.grow _ _ _ _ _) _ ran
        exact ⟨(quiet _ _ _ _ _).trans handled, good⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep ready old targets accepted
    · contradiction

theorem run_get_bind {α : Type} {f : Context → SysM α} {ctx last : Context} {v : α}
    (ran : (get >>= f).run ctx = .ok (v, last)) : (f ctx).run ctx = .ok (v, last) := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran

theorem run_getFileTable {ctx last : Context} {table : FileTable}
    (ran : getFileTable.run ctx = .ok (table, last)) :
    last = ctx ∧ ctx.kernel.currentFileTable? = some table := by
  unfold getFileTable at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

/-- The descriptor lookup that opens every transfer handler. -/
theorem front {ctx last : Context} {out : Outcome} {fd : Nat}
    {tail : (table : FileTable) → AddressSpace →
      Option (LinuxUser.Syscalls.Files.DescriptorContext ctx.kernel table) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      LinuxUser.Syscalls.Files.descriptorContext? ctx.kernel table fd >>= fun d =>
        tail table space d).run ctx = .ok (out, last)) :
    ∃ table space d mid, ctx.kernel.currentFileTable? = some table ∧ mid.kernel = ctx.kernel ∧
      (tail table space d).run mid = .ok (out, last) := by
  obtain ⟨table, c1, tableRan, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, ran⟩ := run_bind_ok ran
  obtain ⟨d, c3, dRan, ran⟩ := run_bind_ok ran
  exact ⟨table, space, d, c3, found, (Reads.descriptor _ _ _ dRan).trans (Reads.space spaceRan), ran⟩

section Checks
open LinuxUser.Syscalls.Files
variable {k : KernelData} {table : FileTable}

private theorem support (call : String) (d : DescriptorContext k table)
    (field : OpenTarget.Properties → TransferSupport) : Reads (transferSupport call d field) := by
  unfold transferSupport
  repeat' reads_step

theorem checkedRead (call : String) (d : DescriptorContext k table) (buffer count : Nat) :
    Reads (checkRead call d buffer count) := by
  unfold checkRead
  repeat' first | with_reducible apply support | reads_step

theorem checkedWrite (call : String) (d : DescriptorContext k table) (buffer count : Nat) :
    Reads (checkWrite call d buffer count) := by
  unfold checkWrite
  repeat' first | with_reducible apply support | reads_step

theorem checkedReadVector (call : String) (d : DescriptorContext k table) :
    Reads (checkReadVector call d) := by
  unfold checkReadVector
  repeat' first | with_reducible apply support | reads_step

theorem checkedWriteVector (call : String) (d : DescriptorContext k table) :
    Reads (checkWriteVector call d) := by
  unfold checkWriteVector
  repeat' first | with_reducible apply support | reads_step

end Checks

set_option hygiene false in
/-- Open a transfer handler: the caller's descriptor, or the `EBADF` return. -/
local macro "transfer_front" : tactic => `(tactic|
  (have ran := run_get_bind ran
   dsimp only at ran
   obtain ⟨table, space, d, mid, found, same, ran⟩ := front ran
   have prior : Handled ctx.kernel mid.kernel := by rw [same]; exact Handled.refl _
   have sockets' : OnlyVsockSockets mid.kernel := by rw [same]; exact sockets
   cases d <;> dsimp only at ran))

theorem readBody (args : LinuxUser.Syscalls.Files.Read.Arguments) :
    AtSite (LinuxUser.Syscalls.Files.Read.execute args) := by
  intro ctx last out ready sockets targets ran
  unfold LinuxUser.Syscalls.Files.Read.execute at ran
  transfer_front
  · cases ran; exact ⟨prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent
      d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := checkedRead _ _ _ _ check
    cases checked <;> dsimp only at ran
    · cases ran
      exact ⟨by rw [same']; exact prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
    · exact readTarget (.refl _) d plain space _ _ _ (by rw [same']; exact sockets')
        (by rw [same']; exact prior) ran

theorem writeBody (args : LinuxUser.Syscalls.Files.Write.Arguments) :
    AtSite (LinuxUser.Syscalls.Files.Write.execute args) := by
  intro ctx last out ready sockets targets ran
  unfold LinuxUser.Syscalls.Files.Write.execute at ran
  transfer_front
  · cases ran; exact ⟨prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent
      d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := checkedWrite _ _ _ _ check
    cases checked <;> dsimp only at ran
    · cases ran
      exact ⟨by rw [same']; exact prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
    · exact writeTarget ready (.refl _) d plain space _ _ _ (by rw [same']; exact sockets')
        (by rw [same']; exact prior) ran

theorem readvBody (args : LinuxUser.Syscalls.Files.Readv.Arguments) :
    AtSite (LinuxUser.Syscalls.Files.Readv.execute args) := by
  intro ctx last out ready sockets targets ran
  unfold LinuxUser.Syscalls.Files.Readv.execute at ran
  transfer_front
  · cases ran; exact ⟨prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
  · rename_i d
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := checkedReadVector _ _ check
    cases checked <;> dsimp only at ran
    · cases ran
      exact ⟨by rw [same']; exact prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
    · exact readvTarget ready (.refl _) d space _ _ (by rw [same']; exact sockets')
        (by rw [same']; exact prior) ran

theorem writevBody (args : LinuxUser.Syscalls.Files.Writev.Arguments) :
    AtSite (LinuxUser.Syscalls.Files.Writev.execute args) := by
  intro ctx last out ready sockets targets ran
  unfold LinuxUser.Syscalls.Files.Writev.execute at ran
  transfer_front
  · cases ran; exact ⟨prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent
      d.openFilePresent
    obtain ⟨checked, c1, check, ran⟩ := run_bind_ok ran
    have same' := checkedWriteVector _ _ check
    cases checked <;> dsimp only at ran
    · cases ran
      exact ⟨by rw [same']; exact prior, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩
    · exact writevTarget ready (.refl _) d plain space _ _ _ (by rw [same']; exact sockets')
        (by rw [same']; exact prior) ran

end Transfers

namespace Handlers
open Walk Transfers

/-- `read` (0). -/
theorem read {k raw answers cpu r} (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := fun raw => growingStacks
      (LinuxUser.Syscalls.Files.Read.execute (LinuxUser.Syscalls.Files.Read.Arguments.decode raw)))
    rfl (fun body => AtSite.retry (readBody _) ready sockets targets body) ran

/-- `write` (1). -/
theorem write {k raw answers cpu r} (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := fun raw => growingStacks
      (LinuxUser.Syscalls.Files.Write.execute (LinuxUser.Syscalls.Files.Write.Arguments.decode raw)))
    rfl (fun body => AtSite.retry (writeBody _) ready sockets targets body) ran

/-- `readv` (19). -/
theorem readv {k raw answers cpu r} (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (ran : Syscalls.execute k 19 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := fun raw => growingStacks
      (LinuxUser.Syscalls.Files.Readv.execute (LinuxUser.Syscalls.Files.Readv.Arguments.decode raw)))
    rfl (fun body => AtSite.retry (readvBody _) ready sockets targets body) ran

/-- `writev` (20). -/
theorem writev {k raw answers cpu r} (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := fun raw => growingStacks
      (LinuxUser.Syscalls.Files.Writev.execute
        (LinuxUser.Syscalls.Files.Writev.Arguments.decode raw)))
    rfl (fun body => AtSite.retry (writevBody _) ready sockets targets body) ran

end Handlers

end ProvableZdr.Gate.Proof
