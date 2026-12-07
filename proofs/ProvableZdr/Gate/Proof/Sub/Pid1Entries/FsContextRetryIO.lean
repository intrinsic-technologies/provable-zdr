import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextSteps
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryPeerBody

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.RetryIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open Extra.KernelStop KernelFrame Files.WriteActions.KernelKeeps

/-- The stream retry frame records open-file effects but omits the filesystem-context
table. Carry its equality through the pipe and VSOCK actions, along with the live
init needed for fatal SIGPIPE and the protocol needed for descriptor release. -/
abbrev StateAt (base k : KernelData) :=
  k.fsContexts = base.fsContexts ∧ Files.DeliveryReady k ∧ OnlyVsockSockets k

variable {base : KernelData}
local notation "State" => StateAt base
local notation "Keeps" => Files.WriteActions.KernelKeeps State

private theorem peer {k : KernelData} (h : State k) : PeerWait.BodyState k k :=
  ⟨fun _ => rfl,id,id,h.2.1,h.2.2⟩

private theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps act :=
  fun h ran => r ran ▸ h

private theorem tables {k u : KernelData} (h : State k)
    (contexts : u.fsContexts = k.fsContexts := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩)
    (sock : OnlyVsockSockets u := by exact h.2.2) : State u := ⟨contexts.trans h.1,ready,sock⟩

private theorem memory {k u : KernelData} (h : State k) (edits : Procs.MemoryFrame k u) : State u := by
  cases edits; exact tables h

private theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro c last out h ran
  have other := PeerWait.block w (peer h) ran
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  exact ⟨eq ▸ h.1,other.ready,other.sockets⟩

private theorem write {ctx last : Context} {addr bytes full b}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (b,last)) (h : State ctx.kernel) : State last.kernel :=
  memory h (Procs.MemoryFrame.write ran)

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := State) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := State) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _
private theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Keeps (f i a)) : Keeps (forIn r z f) := by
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

private theorem fatal {c last : Context} {pid status value} (ready : Files.DeliveryReady c.kernel)
    (ran : (Exit.fatal pid status).run c = .ok (value,last)) : last.kernel.fsContexts = c.kernel.fsContexts := by
  by_cases init : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases group : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, group] at ran
    contradiction
  | some proc =>
    obtain ⟨t, hit, identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads hit (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status group (Nat.ne_of_lt peer) ok] at ran
    cases ran
    exact stored_table (Stored.groupExit ..)

private theorem ioSignal {sig} (source : sig = Signal.SIGPIPE ∨ sig = Signal.SIGXFSZ) (target : Tid) (receiver : Task) :
    Keeps (Tkill.send target receiver sig Signal.SI_USER) := by
  intro c last out h ran
  have other := PeerWait.ioSignal source target receiver (peer h) ran
  refine ⟨?_,other.ready,other.sockets⟩
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel source target receiver Signal.SI_USER c mid delivery prep
  have old : State mid.kernel := eq.symm ▸ h
  cases delivery with
  | dropped _ => cases tail; exact old.1
  | queued info =>
    obtain ⟨_,next,queue,fin⟩ := run_bind_ok tail
    cases fin; cases queue; exact old.1
  | fatal =>
    obtain ⟨caller,next,get,body⟩ := run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask get
    change (Exit.fatal caller.process _).run next = _ at body
    exact (fatal old.2.1 body).trans old.1

/-- The copy primitive (lean-x86) stores into user memory only. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps (writeUserBytesEnd address bytes n full) :=
  fun h ran => memory h (Procs.MemoryFrame.writeEnd ran)

private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | page_walk

private theorem socketHeld (file : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  intro c last v h ran
  have sk := Files.PreservesProtocols.setState id st h.2.2 ran
  cases ran; exact tables h (sock := sk)

private theorem waitFor (it : SocketTransfer) (wait : VsockWait) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | page_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps (Vsock.receive it resuming) := by
  have count : Keeps readCount := by unfold readCount; repeat' page_walk
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply waitFor
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | page_walk

private theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Keeps (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | page_walk
private theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | page_walk

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply ioSignal (Or.inl rfl) | with_reducible exact Files.WriteActions.KernelKeeps.current | page_walk

theorem send (it : SocketTransfer) : Keeps (Vsock.send it) := by
  have emit (id output) : Keeps (Network.emit id output) := by
    rintro _ _ _ h ⟨⟩; exact h
  have dropped {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) := by
    show Keeps (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | page_walk
  have peek (m) : Keeps (peekAnswers m) := by unfold peekAnswers; repeat' page_walk
  have gather (bs n) : Keeps (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply read (Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | page_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply waitFor
    | page_walk

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | page_walk

/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : Keeps readCount := by unfold readCount; repeat' page_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Keeps op) : Keeps (discard op) := by
  show Keeps (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | page_walk

private theorem pipeOfCount (available n : Nat) : Keeps (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' page_walk

private theorem pipePeek (n : Nat) : Keeps (peekAnswers n) := by unfold peekAnswers; repeat' page_walk

private theorem pipeWriteChoice (chunks : Nat) : Keeps (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | page_walk

private theorem getPipe (f : OpenFileId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyReaders (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyWriters (id : PipeId) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ h ⟨⟩; exact tables h

private theorem notifyAfterWrite (id : PipeId) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | page_walk

set_option maxHeartbeats 1500000 in
private theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Keeps (discard readAnswer) := by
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
    | with_reducible apply ioSignal (Or.inl rfl)
    | with_reducible exact Files.WriteActions.KernelKeeps.current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply block
    | page_walk

private theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Keeps (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | page_walk

private theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id bs n first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeWriteChoice
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOf
    | with_reducible apply block
    | with_reducible apply scatterCount
    | with_reducible apply setPipe
    | with_reducible apply notifyWriters
    | with_reducible apply notifyReaders
    | page_walk

private theorem pipeRead (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Keeps (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply getPipe | with_reducible apply readPass | page_walk

private theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id bs n) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply pipeOf | with_reducible apply readPass | page_walk

theorem firstPipeRead (f opened id addr count) : Keeps (Pipe.read f opened id addr count) := by
  unfold Pipe.read; apply readIterator

theorem firstPipeWrite (f opened id addr count) : Keeps (Pipe.write f opened id addr count) := by
  unfold Pipe.write; repeat' first | with_reducible apply writePass | page_walk

private theorem interruptRead (file : OpenFileId) : Keeps (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' first | with_reducible apply getPipe | with_reducible apply pipeOf | page_walk

private theorem interruptWrite (file : OpenFileId) (written : Nat) : Keeps (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' first
    | with_reducible apply getPipe | with_reducible apply pipeOf
    | with_reducible apply notifyAfterWrite | page_walk

private theorem sleepInterrupt (timer : Sleep) : Keeps (Time.Nanosleep.interrupt timer) := by
  have clock (cl : Clock) : Keeps (Time.readTime cl) := by
    intro c last out h ran
    obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]; exact tables h
  have bytes (addr bs full) : Keeps (writeUserBytes addr bs full) := fun h ran => write ran h
  unfold Time.Nanosleep.interrupt
  cases timer.remainder <;> repeat' first | with_reducible apply bytes | with_reducible apply clock | page_walk

theorem connect (file : OpenFileId) (intr : Bool) : Keeps (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | page_walk

theorem chosen_nonchild {tid t e w op} (gate : GateWait w)
    (apart : ∀ target a u, w ≠ .child target a u) (pick : Resume.ChosenBody tid t e w op) : Keeps op := by
  cases w <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w <;> cases pick <;> rename_i eq <;> cases eq <;> first | apply resumeSend | apply resumeReceive | apply connect
  case pipeRead | pipeReadv | pipeWrite | pipeWritev =>
    cases pick <;> rename_i eq <;> cases eq <;> first | apply interruptRead | apply pipeRead | apply interruptWrite | apply resumeWrite
  case child target a u => exact (apart target a u rfl).elim
  case pause => cases pick <;> rename_i eq <;> cases eq <;> apply Files.WriteActions.KernelKeeps.ret
  case sleep =>
    cases pick <;> rename_i eq <;> cases eq
    · apply sleepInterrupt
    · intro c last out h ran
      obtain ⟨_,eq⟩ := Contracts.Sink.sleep_resume_time ran
      rw [eq]; exact tables h

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.RetryIO
