import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySignals
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRun
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectOtherRetry
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.PeerWait
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open KernelFrame Files.WriteActions.KernelKeeps Census

/-- A transfer preserves init's disposition. When the initial caller is a peer,
the parent phase stays fixed and init remains off the CPU. -/
structure BodyState (base k : KernelData) : Prop where
  phase : base.current ≠ some pid1 → (k.task? pid1).map Task.phase = (base.task? pid1).map Task.phase
  disposition : DefaultChildSignal base → DefaultChildSignal k
  off : base.current ≠ some pid1 → k.current ≠ some pid1
  ready : Files.DeliveryReady k
  sockets : OnlyVsockSockets k

section
variable {base : KernelData}
local notation "State" => BodyState base
local notation "Keeps" => Files.WriteActions.KernelKeeps (BodyState base)

private theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps act :=
  fun h ran => r ran ▸ h

theorem tables {k u : KernelData} (h : State k)
    (tasks : u.tasks = k.tasks := by rfl) (groups : u.processes = k.processes := by rfl)
    (sel : u.current = k.current := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.ready.root,h.ready.init,h.ready.actions⟩)
    (sock : OnlyVsockSockets u := by exact h.sockets) : State u :=
  ⟨by simpa only [KernelData.task?, tasks] using h.phase,
    fun old => (h.disposition old).of_processes groups, sel ▸ h.off,ready,sock⟩

theorem memory {k u : KernelData} (h : State k) (edits : Procs.MemoryFrame k u) : State u := by
  cases edits
  exact tables h

theorem block (w : Wait) : Keeps (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_,i,t,e,cur,row,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  refine ⟨fun off => (phaseExact_setTask_other _ _ _ (fun id => h.off off (cur.trans (congrArg some id)))).1.trans
    (h.phase off),h.disposition,h.off,⟨h.ready.root,?_,h.ready.actions⟩,h.sockets⟩
  rw [task?_setTask]
  split
  · rename_i same; subst i
    have src := h.ready.init
    rw [row] at src
    exact src
  · exact h.ready.init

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

theorem ioSignal {sig} (source : sig = Signal.SIGPIPE ∨ sig = Signal.SIGXFSZ) (target : Tid) (receiver : Task) :
    Keeps (Tkill.send target receiver sig Signal.SI_USER) := by
  intro c last out h ran
  have ready := ((Walk.Ends.signal h.ready target receiver sig Signal.SI_USER (.refl _) ran).1).ready h.ready
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel source target receiver Signal.SI_USER c mid delivery prep
  have m : State mid.kernel := eq.symm ▸ h
  cases delivery with
  | dropped _ => cases tail; exact m
  | queued info =>
    obtain ⟨_, next, queue, fin⟩ := run_bind_ok tail
    cases fin; cases queue
    have k := phaseExact_modifyTask_samePhase mid.kernel target
      (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl) (fun _ => rfl)
    exact ⟨fun off => k.1.trans (m.phase off),m.disposition,m.off,ready,m.sockets⟩
  | fatal =>
    obtain ⟨caller, next, get, body⟩ := run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask get
    change (Exit.fatal caller.process _).run next = _ at body
    obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp m.ready.init
    have fs := Files.fatal_with_init m.ready.root ⟨init,hit,group⟩ body
    have sock : OnlyVsockSockets last.kernel := fun id s got => m.sockets id s (by
      simpa only [KernelData.socket?,fs.sockets] using got)
    obtain ⟨kept,rows⟩ := fatal_parent_rows m.ready body
    exact ⟨fun off => kept.1.trans (m.phase off),fun old => (m.disposition old).schedule_rows rows,
      fun off => kept.2.2 (m.off off),ready,sock⟩

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial. -/
private theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Keeps (writeUserBytesEnd address bytes n full) :=
  fun h ran => memory h (Procs.MemoryFrame.writeEnd ran)

/-- `scatterWithCount` takes the copy count and stores each buffer with `writeUserBytesEnd`
(lean-x86). -/
private theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | page_walk

private theorem discarded {α : Type} {op : SysM α} (h : Keeps op) : Keeps (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact Files.WriteActions.KernelKeeps.seq h (fun _ => Files.WriteActions.KernelKeeps.ret _)

private theorem readCount : Keeps LinuxUser.Syscalls.readCount := by
  apply read; unfold LinuxUser.Syscalls.readCount; repeat' reads_step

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
  have sk := Files.PreservesProtocols.setState id st h.sockets ran
  cases ran; exact tables h (sock := sk)

private theorem waitFor (it : SocketTransfer) (wait : VsockWait) : Keeps
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | page_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : Keeps (Vsock.receive it resuming) := by
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply waitFor
    | with_reducible apply setVsock
    | with_reducible exact readCount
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

private theorem current : Keeps getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

private theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply ioSignal (Or.inl rfl) | with_reducible exact current | page_walk

/-- `Vsock.send` (lean-x86): no resume flag, outputs through `Network.emit`. -/
theorem send (it : SocketTransfer) : Keeps (Vsock.send it) := by
  have emit (id output) : Keeps (Socket.Network.emit id output) := by
    unfold Socket.Network.emit; rintro _ _ _ h ⟨⟩; exact h
  have peek (n) : Keeps (LinuxUser.Syscalls.peekAnswers n) := by
    apply read; unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
  have gather (bs n) : Keeps (Message.gather bs n) := by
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
    | with_reducible apply waitFor
    | page_walk

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | page_walk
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
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Keeps (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
    cases answers <;> cases run; exact st
  have writeChoice (n : Nat) : Keeps (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : Reads (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
    have drop : Reads (discard readAnswer) := Walk.Reads.discard Walk.Reads.answer
    apply read; unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible apply pipeOf
    | with_reducible apply ioSignal (Or.inl rfl)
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
    Keeps (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | page_walk

private theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (n : Nat) (first : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id bs n first) := by
  have ofCount (a c : Nat) : Keeps (Pipe.ReadChoice.ofCount a c) := by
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

theorem pipeVector (f opened id addr count writing) : Keeps (Pipe.vector f opened id addr count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible apply readIterator
    | with_reducible apply writePass
    | with_reducible apply read (Reads.importIovecs ..)
    | page_walk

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

end
end ProvableZdr.Gate.Proof.Extra.KernelStop.PeerWait
