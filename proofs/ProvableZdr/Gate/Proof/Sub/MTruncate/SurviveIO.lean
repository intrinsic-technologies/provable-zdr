import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWalk
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyIO

/-! Process survival through the transfer handlers (`read`, `write`, `readv`, `writev`).

The walk follows `MaskSteps.IO.transfer_rows`. A regular-file transfer keeps every process
(`Held`). A pipe or socket transfer can raise `SIGPIPE`, and a fatal `SIGPIPE` starts a group
exit; the exit runs no stage while PID 1 has a task in another group (`ChildKept.fewer_threads`),
which needs the delivery facts. So those walks carry `Present ∧ ReadyRows` (`Sure`) and reuse the
mask walk's `Safe` leaves for the second half. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Transfers LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket

namespace Regular
variable {q : ProcessId}

private theorem stripped {k : KernelData} (m : Present q k) (file cred) :
    Present q (k.removeFilePrivileges file cred) :=
  Keeps.of_processes (Quiet.removePrivileges k file cred).processes m

theorem signal : Held q SendSignal.sendFileSizeSignal := by
  intro c last out m ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨tid, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare tid t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) tid t Signal.SI_USER _ _ _ prep
  have prior : Present q next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ m
  cases del with
  | dropped => cases r3; exact prior
  | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    exact Keeps.modifyTask q _ _ _ prior

theorem write {k : KernelData} {table : FileTable} (m : Present q k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64) :
    Held q (Write.executeFile d space buf count) := by
  intro c l out h ran
  obtain ⟨_,_,post⟩ := Files.WriteActions.file_kernel_result (base := Present q) (post := fun _ => Present q)
    d space buf count signal (fun _ _ h => h) (fun _ _ cred => stripped m _ cred)
    (fun _ _ _ choice => Keeps.of_setter (SetterFrame.RegularWrite.write_effect _ choice) m) h ran
  exact post

theorem iovecs (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) : Held q (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [checkIovecsAccess]; exact Files.WriteActions.KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact Files.WriteActions.KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply Files.WriteActions.KernelKeeps.access | with_reducible apply ih | survive_keep_walk

macro "regular_keep" : tactic => `(tactic| first
  | with_reducible apply Files.WriteActions.KernelKeeps.access
  | with_reducible apply Files.WriteActions.KernelKeeps.holds
  | with_reducible apply Files.WriteActions.KernelKeeps.before_seal
  | with_reducible apply Files.WriteActions.KernelKeeps.size_refusal_with signal
  | with_reducible apply Files.WriteActions.KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply Files.WriteActions.direct
  | with_reducible apply Files.WriteActions.immutable
  | with_reducible apply iovecs
  | with_reducible exact Files.WriteActions.KernelKeeps.answer
  | with_reducible exact Files.WriteActions.KernelKeeps.task
  | with_reducible exact Files.WriteActions.KernelKeeps.getState
  | with_reducible apply Held.read (Walk.Reads.importIovecs ..)
  | with_reducible apply Held.mapped
  | survive_keep_walk)

private theorem refusal {k : KernelData} (m : Present q k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Held q (check i)) :
    Held q (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact stripped m _ _)
    | with_reducible exact reads _
    | regular_keep

private theorem writevChoice {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    Held q (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Held q (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' regular_keep

theorem writev {k : KernelData} {table : FileTable} (m : Present q k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    Held q (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | exact Files.WriteActions.KernelKeeps.effect (Keeps.of_setter (SetterFrame.RegularWrite.writev_effect ..) m)
    | (with_reducible apply refusal m; intro n; exact iovecs ..)
    | with_reducible apply writevChoice
    | regular_keep

private theorem readChoice (call pos k ctx regular) : Held q (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' regular_keep

private theorem offset {k : KernelData} (m : Present q k) (id file pos) : Present q (k.setOpenFileOffset id file pos) :=
  Keeps.of_processes rfl m

private theorem readEffect {k : KernelData} {table : FileTable} (m : Present q k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) : Held q (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect;
        exact offset (Keeps.of_setter (SetterFrame.userCopy (by assumption)) m) _ _ _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact Keeps.of_setter (SetterFrame.userCopy (by assumption)) m)
    | regular_keep

theorem read {k : KernelData} {table : FileTable} (m : Present q k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : Held q (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first | with_reducible apply readEffect m | with_reducible apply readChoice | regular_keep

private theorem readvChoice {k : KernelData} {table : FileTable} (c : Readv.Context k table) (reg) :
    Held q (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' regular_keep

private theorem readvEffect {k : KernelData} {table : FileTable} (m : Present q k) (c : Readv.Context k table)
    (ch : Readv.Choice k c) : Held q (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect;
        exact offset (Keeps.of_setter (SetterFrame.RegularRead.copy_iovecs (by assumption)) m) _ _ _)
    | (apply Files.WriteActions.KernelKeeps.effect;
        exact Keeps.of_setter (SetterFrame.RegularRead.copy_iovecs (by assumption)) m)
    | regular_keep

theorem readv {k : KernelData} {table : FileTable} (m : Present q k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : Held q (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first | with_reducible apply readvEffect m | with_reducible apply readvChoice | regular_keep

end Regular

/-! ## Pipes and sockets: the process and the mask rows together -/

/-- Process `q` is present and the mask walk's rows hold. -/
abbrev Both (q : ProcessId) (k : KernelData) : Prop := Present q k ∧ MaskSteps.ReadyRows k

abbrev Sure (q : ProcessId) {α : Type} (act : SysM α) := Files.WriteActions.KernelKeeps (Both q) act

namespace Sure
variable {q : ProcessId}

theorem of {α : Type} {act : SysM α} (held : Held q act) (safe : MaskSteps.Safe act) : Sure q act :=
  fun h ran => ⟨held h.1 ran, safe h.2 ran⟩

theorem read {α : Type} {act : SysM α} (reads : Walk.Reads act) : Sure q act :=
  fun h ran => reads ran ▸ h

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Sure q (f x a)) : Sure q (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := Both q) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := Both q) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Sure q (f i a)) : Sure q (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

theorem block (w : Wait) : Sure q (Syscalls.block w) := of (Held.block w) (MaskSteps.Safe.block w)

private theorem fatal {c last : Context} {pid status value} (ready : Files.DeliveryReady c.kernel)
    (m : Present q c.kernel) (ran : (Exit.fatal pid status).run c = .ok (value,last)) : Present q last.kernel := by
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
    exact Keeps.of_rows (ScheduleRows.group_exit ..) q m

theorem signal (target : Tid) (receiver : Task) :
    Sure q (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  refine ⟨?_, MaskSteps.Safe.signal target receiver h.2 ran⟩
  have ready := h.2.2
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have m : Present q mid.kernel := eq.symm ▸ h.1
  cases delivery with
  | dropped result => cases tail; exact m
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    exact Keeps.modifyTask q _ _ _ m
  | fatal =>
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask read
    exact fatal (eq.symm ▸ ready) m body

end Sure

macro "sure_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Sure.read Walk.Reads.getState
  | with_reducible exact Sure.read Walk.Reads.task
  | with_reducible exact Sure.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine Sure.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine Sure.range _ _ _ (fun _ _ => ?_)
  | split)

namespace Sure
variable {q : ProcessId}

local macro "unchanged_both" : tactic =>
  `(tactic| (rintro _ _ _ h ⟨⟩; exact ⟨h.1, h.2.1.tables rfl rfl, ⟨h.2.2.root, h.2.2.init, h.2.2.actions⟩⟩))

/-- The copy primitive (lean-x86) stores into user memory only. -/
theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    Sure q (writeUserBytesEnd address bytes n full) := by
  refine of ?_ (MaskSteps.Safe.ended address bytes n full)
  intro c last ok h ran
  exact Held.memory (fun run => Procs.MemoryFrame.writeEnd run) h ran

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Sure q (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | sure_walk

theorem socketHeld (file : OpenFileId) : Sure q
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : Sure q
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  unchanged_both

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : Sure q
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply block | sure_walk

theorem connect (file : OpenFileId) (intr : Bool) : Sure q (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply setVsock
    | with_reducible apply block
    | sure_walk

theorem receive (it : SocketTransfer) (resuming : Bool) : Sure q (Vsock.receive it resuming) := by
  have count : Sure q readCount := by unfold readCount; repeat' sure_walk
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | sure_walk

theorem resumeReceive (it : SocketTransfer) (intr : Bool) :
    Sure q (Vsock.resumeTransfer it false intr) := by
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true, ite_false]
  repeat' first | with_reducible apply receive | with_reducible apply socketHeld | sure_walk

theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Sure q (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Sure q (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Walk.Reads.space | sure_walk

theorem current : Sure q getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

theorem brokenPipe (n : Nat) (flags : BitVec 32) : Sure q (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | sure_walk

private theorem emit (id output) : Sure q (Network.emit id output) := by
  rintro _ _ _ h ⟨⟩; exact h

private theorem dropped {α : Type} {op : SysM α} (keeps : Sure q op) : Sure q (discard op) := by
  show Sure q (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | sure_walk

private theorem peek (m : Nat) : Sure q (peekAnswers m) := by unfold peekAnswers; repeat' sure_walk

private theorem gather (bs n) : Sure q (Message.gather bs n) := by
  unfold Message.gather
  repeat' first
    | with_reducible apply readBuffers
    | with_reducible apply read (Walk.Reads.succeeds _)
    | with_reducible exact peek _
    | with_reducible apply dropped
    | sure_walk

theorem send (it : SocketTransfer) : Sure q (Vsock.send it) := by
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Walk.Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | sure_walk

theorem firstSend (it : SocketTransfer) : Sure q (Vsock.send it) := send it

theorem resumeSend (it : SocketTransfer) (intr : Bool) : Sure q (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | sure_walk

theorem getPipe (f : OpenFileId) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) f) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

theorem pipeOf (id : PipeId) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  unchanged_both

theorem notifyReaders (id : PipeId) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  unchanged_both

theorem notifyWriters (id : PipeId) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  unchanged_both

theorem notifyAfterWrite (id : PipeId) (first : Bool) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | sure_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : Sure q readCount := by unfold readCount; repeat' sure_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : Sure q op) : Sure q (discard op) := by
  show Sure q (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | sure_walk

private theorem pipeOfCount (available n : Nat) : Sure q (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' sure_walk

private theorem pipePeek (n : Nat) : Sure q (peekAnswers n) := by unfold peekAnswers; repeat' sure_walk

private theorem pipeWriteChoice (chunks : Nat) : Sure q (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | sure_walk

set_option maxHeartbeats 1500000 in
theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : Sure q
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  have discardAnswer : Sure q (discard readAnswer) := by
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
    | with_reducible apply signal
    | with_reducible apply current
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply block
    | sure_walk

theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Sure q (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  repeat' first | with_reducible apply getPipe | with_reducible apply writePass | sure_walk

theorem firstPipe (f opened id addr count) : Sure q (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | sure_walk

theorem pipeVector (f opened id addr count) : Sure q (Pipe.vector f opened id addr count true) := by
  unfold Pipe.vector
  simp only [ite_true]
  repeat' first
    | with_reducible apply writePass
    | with_reducible apply read (Walk.Reads.importIovecs ..)
    | sure_walk

end Sure

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
