import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume

/-!
# Adapted from the retry walk, body part, with a narrowed property class

Adapted from `Sub/KfFields/RetryWalk.lean` and proved here (no sorry; not a restatement).
`RetryWalk.BodyProperty` is not narrowed (it has six instances), so no property holding PID 1's
exact phase can be an instance: its `fatal` hook is universal over the group and members, and its
`reap` hook is universal over the reaped process. Deviations from the source, all marked NARROWED:

* the class is `BodyCore`; the stack-growth hook lives in `BodyProperty extends BodyCore`, which
  only the dispatcher needs;
* `BodyCore.fatal` assumes the group is not namespace init's and that the members are its
  threads (`k.threadsInOrder pid`), the only use (`signal`, a fatal `SIGPIPE`) supplies both;
* `BodyCore` has no `reap` hook: the body lemmas copied here never reap;
* `doWait` assumes the caller's group has no children, so it never reaches the reap, and `chosen`
  passes that premise to its wait4 case (`chosenOther` is the rest);
* the whole-retry class `Property`, its `BodyProperty` instance and the outer retry lemmas are
  not copied: `ChildRowsRetry.lean` specialises them to PID 1's exact phase.

Proof scripts are otherwise verbatim.
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open KernelFrame LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open Files.WriteActions.KernelKeeps

/-- The same primitive changes before release, where epoll payloads may change
and the domain of the open-file table stays fixed. NARROWED (deviation from the original): the
stack-growth hook is split off into `BodyProperty`; the body lemmas below never grow a stack. -/
class BodyCore (F : KernelData → Prop) : Prop where
  tables {k u : KernelData} : F k → u.tasks = k.tasks → u.spaces = k.spaces →
    u.fileSystem = k.fileSystem → u.backing = k.backing → u.hostFacts = k.hostFacts → u.processes = k.processes →
    (∀ file, (u.openFiles.openFiles.get? file).isSome = (k.openFiles.openFiles.get? file).isSome) → u.current = k.current → F u
  task {k : KernelData} {i t a} : F k → k.task? i = some t → a.holdsResources = true →
    a.space = t.space → a.process = t.process → k.current = some i → F (k.setTask i a)
  stores {k u} : F k → StoreEdits k u → F u
  queue {k} (id : Tid) (info : Signal.Info) : F k →
    F (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]})
  -- NARROWED (deviation from the original): the group is not namespace init's and the members are its threads.
  fatal {k} (pid proc status) : F k → pid ≠ .namespaceInit → k.process? pid = some proc →
    Files.DeliveryReady k → F (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid))
  -- NARROWED (deviation from the original): no `reap` hook (the body lemmas below never reap).

/-- `BodyCore` with growth at any stack boundary, for the copied dispatcher (`ExactIO.dispatch`). -/
class BodyProperty (F : KernelData → Prop) : Prop extends BodyCore F where
  grow {k id a n m} : k.mappingAt? id ((a+n)*BackingStore.pageSize) = some m → F k →
    F (StackGrowth.grow k id a n m.permissions m.kind)


abbrev State (F : KernelData → Prop) (k : KernelData) :=
  F k ∧ Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k
abbrev Keeps (F : KernelData → Prop) {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps (State F) op
section Body
variable {F : KernelData → Prop} [rules : BodyCore F]
include rules

theorem bodyTables {k u : KernelData} (h : State F k)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.2.2.1.files,h.2.2.1.vms⟩ | exact VM.noKvm_mapEpolls h.2.2.1 _)
    (sock : OnlyVsockSockets u := by exact h.2.2.2) (fs : u.fileSystem = k.fileSystem := by rfl)
    (backing : u.backing = k.backing := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) (groups : u.processes = k.processes := by rfl)
    (opened : ∀ file, (u.openFiles.openFiles.get? file).isSome = (k.openFiles.openFiles.get? file).isSome := by
      intro file; first | rfl | exact EntriesKept.mapEpolls _ _ _) (selected : u.current = k.current := by rfl) : State F u :=
  ⟨rules.tables h.1 tasks spaces fs backing host groups opened selected, ready, free, sock⟩

private theorem setTask {k : KernelData} {i t} (h : State F k) (row : k.task? i = some t)
    (selected : k.current = some i) (a : Task) (live : a.holdsResources = true) (space : a.space = t.space := by rfl)
    (process : a.process = t.process := by rfl) : State F (k.setTask i a) := by
  refine ⟨rules.task h.1 row live space process selected, ⟨h.2.1.root, ?_, h.2.1.actions⟩,
    ⟨h.2.2.1.files,h.2.2.1.vms⟩, h.2.2.2⟩
  rw [task?_setTask]
  split
  · subst i; simpa only [row, Option.map_some, process] using h.2.1.init
  · exact h.2.1.init

theorem stores {k u : KernelData} (h : State F k) (edits : StoreEdits k u) : State F u := by
  have held := rules.stores h.1 edits
  cases Procs.MemoryFrame.of_stores edits
  exact ⟨held, ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩, ⟨h.2.2.1.files,h.2.2.1.vms⟩, h.2.2.2⟩

omit rules in
theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps F act :=
  fun h ran => r ran ▸ h

theorem block (w : Wait) : Keeps F (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, i, t, e, sel, row, _, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact setTask h row sel _ rfl

omit rules in
private theorem inspect {P : KernelData → Prop} {α} {f : Context → SysM α}
    (rest : ∀ c, P c.kernel → Files.WriteActions.KernelKeeps P (f c)) :
    Files.WriteActions.KernelKeeps P (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

omit rules in
private theorem put {P : KernelData → Prop} {k : KernelData} (h : P k) : Files.WriteActions.KernelKeeps P (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

local macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := (State F))
  | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := (State F))
  | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := (State F))
  | with_reducible apply Files.WriteActions.KernelKeeps.access (base := (State F))
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial. -/
private theorem ended (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Files.WriteActions.KernelKeeps (State F) (writeUserBytesEnd addr bytes n full) := by
  have space : Files.WriteActions.KernelKeeps (State F) getAddressSpace := by unfold getAddressSpace; repeat' copy_step
  have shortFault (n m) : Files.WriteActions.KernelKeeps (State F) (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' copy_step
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact stores (by assumption) (.copy (by assumption)))
    | with_reducible apply shortFault
    | with_reducible exact space
    | with_reducible apply inspect; intro c old
    | copy_step

/-- Any successful byte copy-out, including a partial store. -/
theorem write {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value, last)) (held : State F ctx.kernel) : State F last.kernel := by
  have counted (n) : Files.WriteActions.KernelKeeps (State F) (writeUserBytesWithCount addr bytes n full) := by
    unfold writeUserBytesWithCount
    repeat' first | with_reducible apply ended | copy_step
  apply (show Files.WriteActions.KernelKeeps (State F) (writeUserBytes addr bytes full) from ?_) held ran
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | copy_step

omit rules in
private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, (Keeps F) (f x a)) : Keeps F (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := (State F)) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := (State F)) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _
omit rules in
private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, (Keeps F) (f i a)) : Keeps F (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

local macro "page_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact read Walk.Reads.getState
  | with_reducible exact read Walk.Reads.task
  | with_reducible exact read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine range _ _ _ (fun _ _ => ?_)
  | split)

private theorem signal (target : Tid) (receiver : Task) :
    (Keeps F) (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  have ready := ((Walk.Ends.signal h.2.1 target receiver Signal.SIGPIPE Signal.SI_USER (.refl _) ran).1).ready h.2.1
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have m : State F mid.kernel := eq.symm ▸ h
  cases delivery with
  | dropped _ => cases tail; exact m
  | queued info =>
    obtain ⟨_, next, queue, fin⟩ := run_bind_ok tail
    cases fin; cases queue
    exact ⟨rules.queue target info m.1, ready, ⟨m.2.2.1.files,m.2.2.1.vms⟩,m.2.2.2⟩
  | fatal =>
    obtain ⟨caller, next, get, body⟩ := run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask get
    change (Exit.fatal caller.process _).run next = _ at body
    obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp m.2.1.init
    have fs := Files.fatal_with_init m.2.1.root ⟨init,hit,group⟩ body
    by_cases same : caller.process = .namespaceInit
    · rw [same] at body
      unfold Exit.fatal at body
      simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,m.2.1.root] at body
      contradiction
    have free := (InitSame.fatal_child ⟨init,hit,group⟩ same body).noKvm m.2.2.1
    have sock : OnlyVsockSockets last.kernel := fun id s got => m.2.2.2 id s (by
      simpa only [KernelData.socket?,fs.sockets] using got)
    have ok : caller.process.requireNotGlobalInit next.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit,same]
    cases hp : next.kernel.process? caller.process with
    | none =>
      unfold Exit.fatal at body
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
        StateT.run_pure, Files.commit_group_eq, hp] at body
      contradiction
    | some proc =>
      have peer := ChildKept.fewer_threads hit (fun eq => same (eq.symm.trans group))
      rw [fatal_run_with_peer _ hp (Nat.ne_of_lt peer) ok] at body
      cases body
      exact ⟨rules.fatal _ _ _ m.1 same hp m.2.1, ready, free, sock⟩

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    (Keeps F) (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | page_walk

omit rules in
private theorem discarded {α : Type} {op : SysM α} (h : Keeps F op) : Keeps F (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact Files.WriteActions.KernelKeeps.seq h (fun _ => Files.WriteActions.KernelKeeps.ret _)

omit rules in
private theorem readCount : Keeps F LinuxUser.Syscalls.readCount := by
  apply read; unfold LinuxUser.Syscalls.readCount; repeat' reads_step

omit rules in
private theorem socketHeld (file : OpenFileId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps F
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro c last v h ran
  have sk := Files.PreservesProtocols.setState id st h.2.2.2 ran
  cases ran; exact bodyTables h (sock := sk)

private theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Keeps F
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | page_walk

private theorem connect (file : OpenFileId) (intr : Bool) : Keeps F (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | page_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps F (Vsock.receive it resuming) := by
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact readCount
    | with_reducible apply scatterCount
    | page_walk

private theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    (Keeps F) (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | page_walk
omit rules in
private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    (Keeps F) (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps F (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | page_walk

omit rules in
private theorem current : Keeps F getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps F (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | page_walk

/-- `Vsock.send` (lean-x86): no resume flag, outputs through `Network.emit`. -/
theorem send (it : SocketTransfer) : Keeps F (Vsock.send it) := by
  have emit (id output) : Keeps F (Socket.Network.emit id output) := by
    unfold Socket.Network.emit; rintro _ _ _ h ⟨⟩; exact h
  have peek (n) : Keeps F (LinuxUser.Syscalls.peekAnswers n) := by
    apply read; unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
  have gather (bs n) : Keeps F (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply discarded
      | with_reducible apply peek
      | with_reducible apply readBuffers
      | with_reducible apply read (Reads.succeeds _)
      | page_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | page_walk

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps F (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | page_walk
omit rules in
private theorem getPipe (f : OpenFileId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

omit rules in
private theorem pipeOf (id : PipeId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact bodyTables h

private theorem notifyReaders (id : PipeId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact bodyTables h

private theorem notifyWriters (id : PipeId) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact bodyTables h

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | page_walk

set_option maxHeartbeats 1500000 in
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Keeps F
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Keeps F (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  have writeChoice (n : Nat) : Keeps F (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : Reads (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
    have drop : Reads (discard readAnswer) := Walk.Reads.discard Walk.Reads.answer
    apply read; unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply signal
    | with_reducible apply current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply writeChoice
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply block
    | page_walk

private theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    (Keeps F) (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | page_walk

private theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) : Keeps F ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id bs n first) := by
  have ofCount (a c : Nat) : Keeps F (Pipe.ReadChoice.ofCount a c) := by
    apply read; unfold Pipe.ReadChoice.ofCount; repeat' reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply getPipe
    | with_reducible apply pipeOf
    | with_reducible apply block
    | with_reducible exact readCount
    | with_reducible apply ofCount
    | with_reducible apply discarded
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyWriters
    | with_reducible apply notifyReaders
    | page_walk

theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer) (n : Nat) :
    (Keeps F) ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | page_walk

private theorem pipeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps F (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass | page_walk

-- Adapted from `Sub/KfFields/RetryWalk.lean:405-423` (verbatim).
omit rules in
private theorem interruptRead (file : OpenFileId) : Keeps F (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | page_walk

private theorem interruptWrite (file : OpenFileId) (written : Nat) : Keeps F (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | page_walk

private theorem sleepInterrupt (timer : Sleep) : Keeps F (Time.Nanosleep.interrupt timer) := by
  have clock (cl : Clock) : Keeps F (Time.readTime cl) := by
    intro c last out h ran
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]; exact bodyTables h
  have bytes (addr bs full) : Keeps F (writeUserBytes addr bs full) := fun h ran => write ran h
  unfold Time.Nanosleep.interrupt
  cases timer.remainder <;> repeat' first | with_reducible apply bytes | with_reducible apply clock | page_walk

/-- Adapted from `RetryWalk.doWait` (`Sub/KfFields/RetryWalk.lean:425-454`), NARROWED: the caller's group
has no children (no Walk.process names it as parent), so the reaping Walk.branch is refuted and no `reap`
hook is needed. -/
theorem doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) {c last : Context} {out}
    (h : State F c.kernel) (parents : Procs.ChildParents c.kernel) (initParent : Procs.InitParent c.kernel)
    (callerOff : ∀ t, c.kernel.currentTask? = some t → t.process ≠ .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang).run c =
      .ok (out, last)) : State F last.kernel := by
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨caller,mid,get,tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨same,current⟩ := run_getCurrentTask get
  rw [same] at tail
  have off := callerOff caller current
  have noKids : ∀ pid p, c.kernel.process? pid = some p → c.kernel.parentProcess? p ≠ some caller.process := by
    intro pid p found eq
    by_cases init : pid = .namespaceInit
    · subst init
      have none := initParent p found
      simp [KernelData.parentProcess?, none] at eq
    · have par := parents pid p found init
      obtain ⟨t1, hit, group⟩ := Option.map_eq_some_iff.mp h.2.1.init
      simp only [KernelData.parentProcess?, par, Option.bind_some, hit, Option.map_some, Option.some.injEq] at eq
      exact off (eq ▸ group)
  have body := Transfers.run_get_bind tail
  try dsimp only at body
  split at body
  · suffices stays : Keeps F _ from stays h body
    repeat' first | with_reducible apply block | page_walk
  · exfalso
    rename_i first others heq
    have mem : first ∈ first :: others := List.mem_cons_self
    rw [← heq] at mem
    obtain ⟨⟨xpid, xchild⟩, xmem, _⟩ := List.mem_filterMap.mp mem
    obtain ⟨cand, keep⟩ := List.mem_filter.mp xmem
    have found : c.kernel.process? xpid = some xchild := by
      cases target with
      | any => exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp cand
      | pid wanted =>
        cases hp : c.kernel.process? wanted.toProcessId with
        | none => simp [hp] at cand
        | some g =>
          simp only [hp, Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at cand
          obtain ⟨rfl, rfl⟩ := cand
          exact hp
      | stalePid => simp at cand
    exact noKids xpid xchild found (beq_iff_eq.mp keep)

set_option maxHeartbeats 1400000 in
private theorem chosenOther {tid t e w op} (gate : GateWait w) (notChild : ∀ target a u, w ≠ .child target a u)
    (pick : Resume.ChosenBody tid t e w op) : Keeps F op := by
  cases w <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w <;> cases pick <;> rename_i eq <;> cases eq <;> first | apply connect | apply resumeSend | apply resumeReceive
  case pipeRead | pipeReadv | pipeWrite | pipeWritev =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply interruptRead | apply pipeRead | apply interruptWrite | apply resumeWrite
  case child target a u => exact absurd rfl (notChild target a u)
  case pause => cases pick <;> rename_i eq <;> cases eq <;> apply Files.WriteActions.KernelKeeps.ret
  case sleep =>
    cases pick <;> rename_i eq <;> cases eq
    · apply sleepInterrupt
    · intro c last out h ran
      obtain ⟨_,eq⟩ := Contracts.Sink.sleep_resume_time ran
      rw [eq]; exact bodyTables h

/-- The wait body of a retry (`Resume.ChosenBody`), for a caller whose group has no children. -/
theorem chosen {tid t e w op} (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op) {c last : Context} {out}
    (h : State F c.kernel) (parents : Procs.ChildParents c.kernel) (initParent : Procs.InitParent c.kernel)
    (callerOff : ∀ t, c.kernel.currentTask? = some t → t.process ≠ .namespaceInit)
    (ran : op.run c = .ok (out, last)) : State F last.kernel := by
  by_cases child : ∃ target a u, w = .child target a u
  · obtain ⟨target, a, u, rfl⟩ := child
    have keeps : Keeps F op ∨ op = Wait4.resume target a u := by
      cases pick <;> rename_i eq <;> cases eq <;> first
        | exact .inl (Files.WriteActions.KernelKeeps.ret (base := State F) _) | exact .inr rfl
    rcases keeps with keeps | rfl
    · exact keeps h ran
    · exact doWait target a u false h parents initParent callerOff ran
  · exact chosenOther gate (fun target a u eq => child ⟨target, a, u, eq⟩) pick h ran

/-- The retried Walk.task selected and in its saved call (`Resume.started`). -/
theorem started {k : KernelData} {tid t e} (h : State F {k with current := some tid})
    (row : k.task? tid = some t) : State F (Resume.started k tid t e) :=
  setTask h row rfl _ rfl

/-- Adapted from the `recorded` step of `RetryWalk.traced` (`Sub/KfFields/RetryWalk.lean:528-535`). -/
theorem recorded {w e k out committed} (h : State F k) (rec : Resume.Recorded w e k out committed) :
    State F committed := by
  cases rec with
  | returns i t v selected found =>
    apply setTask h found selected _
    unfold Resume.returnedTask
    split <;> rfl
  | blocked | exits => exact h

end Body

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk
