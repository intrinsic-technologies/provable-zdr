import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGood
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigIO

/-! # `ConditionalStep` through the transfer handlers (0, 1, 19, 20)

The walk of the parent's `SigIO.lean` (its `IOBase owner origin` state, which tracks the selected
task) with `ConditionalStep L tid origin` alongside: `GBase L tid owner origin k`. The selection is what
places the kernel's signals: a transfer of PID 1 sends its `SIGPIPE` and `SIGXFSZ` to PID 1's own row,
never to the child's, and a fatal `SIGPIPE` of PID 1 would end the namespace init, which the kernel
refuses (`Files.DeliveryReady.root`). The steps that send no signal are stated for any owner; the
child's `write` is walked through its pipe branch with a reader (`FatalIOChild.lean`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Files.WriteActions

/-- The state of a transfer walk from `origin` on behalf of `owner`, with the child's status
fields. -/
structure GBase (L : ExitConditions) (tid owner : Tid) (origin k : KernelData) : Prop where
  good : ConditionalStep L tid origin k
  io : IOBase owner origin k

/-- A transfer step keeps the walk state. -/
abbrev IoG (L : ExitConditions) (tid owner : Tid) (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  KernelKeeps (GBase L tid owner origin) op

namespace GBase
variable {L : ExitConditions} {tid owner : Tid} {origin : KernelData}

theorem quiet {k u : KernelData} (b : GBase L tid owner origin k) (q : Quiet k u) :
    GBase L tid owner origin u :=
  ⟨b.good.trans (.tables q.tasks q.processes), b.io.quiet q⟩

end GBase

namespace IoG
variable {L : ExitConditions} {tid owner : Tid} {origin : KernelData}

theorem of {α : Type} {op : SysM α} (g : Gk L tid origin op) (i : IoKeeps owner origin op) :
    IoG L tid owner origin op :=
  fun h ran => ⟨g h.good ran, i h.io ran⟩

theorem read {α : Type} {op : SysM α} (reads : Walk.Reads op) : IoG L tid owner origin op :=
  of (Gk.read reads) (IoKeeps.read reads)

theorem update (f : KernelData → KernelData) (q : ∀ k, Quiet k (f k)) :
    IoG L tid owner origin (modifyKernel f) :=
  of (by
      rintro ctx _ _ m ⟨⟩
      exact m.trans (.tables (q ctx.kernel).tasks (q ctx.kernel).processes))
    (IoKeeps.update f q)

/-- A step that keeps every table the walk reads. -/
theorem unchanged {α : Type} {op : SysM α} (i : IoKeeps owner origin op)
    (frame : ∀ {c l v}, op.run c = .ok (v, l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes) :
    IoG L tid owner origin op :=
  of (fun m ran => m.trans (.tables (frame ran).1 (frame ran).2)) i

theorem memory {α : Type} {op : SysM α}
    (frame : ∀ {c last out}, op.run c = .ok (out, last) → Procs.MemoryFrame c.kernel last.kernel) :
    IoG L tid owner origin op :=
  of (fun m ran => Gk.memory m (frame ran)) (IoKeeps.memory frame)

/-- The selected task is the owner: a `getCurrent` that succeeds returns it. -/
theorem current {β : Type} {f : Tid → SysM β} (rest : IoG L tid owner origin (f owner)) :
    IoG L tid owner origin (getCurrent >>= f) := by
  intro c last v b ran
  obtain ⟨t, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, cur⟩ := run_getCurrent got
  obtain ⟨rfl, _⟩ := b.io.selected cur
  exact rest b tail

theorem block (w : Wait) : IoG L tid owner origin (Syscalls.block w) :=
  of (Gk.block w) (IoKeeps.block w)

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, IoG L tid owner origin (f x a)) : IoG L tid owner origin (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, IoG L tid owner origin (f i a)) : IoG L tid owner origin (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem mapped {α β : Type} (f : α → β) {a : SysM α} (h : IoG L tid owner origin a) :
    IoG L tid owner origin (f <$> a) := by
  intro c last v m ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x, mid⟩ := pair; rw [r] at ran; cases ran; exact h m r

/-- A queued signal on a task other than the child keeps the child's fields. -/
theorem queued_other {k : KernelData} {q : Tid} (f : Task → Task) (ne : q ≠ tid) :
    ConditionalStep L tid k (k.modifyTask q f) := by
  refine ConditionalStep.of_views (fun p found => ⟨p, found, rfl, rfl, fun _ x => .inl x⟩) ?_
  intro t found
  rw [task?_modifyTask] at found
  split at found
  · rename_i same
    exact absurd (by first | exact same | exact same.symm) ne
  · exact ⟨t, found, rfl, fun _ x => .inl x⟩

/-- `SIGPIPE` sent by the kernel to PID 1: dropped, queued on PID 1, or fatal to the namespace
init, which the kernel refuses. -/
theorem sigpipe (other : tid ≠ pid1) (receiver : Task) :
    IoG L tid pid1 origin (Tkill.send pid1 receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out b ran
  refine ⟨?_, IoKeeps.sigpipe receiver b.io ran⟩
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) pid1 receiver Signal.SI_USER c mid delivery prep
  have m : GBase L tid pid1 origin mid.kernel := by
    first | (rw [eq]; exact b) | (rw [← eq]; exact b)
  cases delivery with
  | dropped result => cases tail; exact m.good
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := run_bind_ok tail
    cases done_; cases queued
    exact m.good.trans (queued_other _ (Ne.symm other))
  | fatal =>
    unfold SendSignal.killCaller at tail
    have sel := m.io.cur
    obtain ⟨caller, next, read, body⟩ := run_bind_ok tail
    obtain ⟨rfl, task⟩ := run_getCurrentTask read
    obtain ⟨cur1, ready1⟩ := (show _ ∧ Files.DeliveryReady _ by
      rcases sel with h | h
      · simp [KernelData.currentTask?, h] at task
      · exact h)
    have init : caller.process = .namespaceInit := by
      obtain ⟨p1, hit, identity⟩ := Option.map_eq_some_iff.mp ready1.init
      have same : some p1 = some caller := by
        simpa [KernelData.currentTask?, cur1, hit] using task
      cases same
      exact identity
    rw [init] at body
    unfold Exit.fatal at body
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq,
      ready1.root] at body
    contradiction

/-- `SIGXFSZ` sent by the kernel to PID 1: dropped or queued on PID 1, never fatal. -/
theorem sigxfsz (other : tid ≠ pid1) : IoG L tid pid1 origin SendSignal.sendFileSizeSignal := by
  intro c last out b ran
  refine ⟨?_, IoKeeps.sigxfsz b.io ran⟩
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨t0, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨rfl, selected⟩ := run_getCurrent cur
  obtain ⟨rfl, _⟩ := b.io.selected selected
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨rfl, _⟩ := run_getCurrentTask task
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok
    (a := SendSignal.prepare pid1 t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) pid1 t Signal.SI_USER _ _ _ prep
  have m : ConditionalStep L tid origin next.kernel := by
    first | (rw [eq]; exact b.good) | (rw [← eq]; exact b.good)
  cases del with
  | dropped => cases r3; exact m
  | fatal => cases r3; exact m
  | queued info =>
    cases r3
    exact m.trans (queued_other _ (Ne.symm other))

end IoG

/-- One structural step of a transfer walk with the child's fields. -/
macro "gio_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.IoG.current ?_
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.IoG.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.IoG.range _ _ _ (fun _ _ => ?_)
  | split)

namespace GioWalk
open LinuxUser.Syscalls.Socket
variable {L : ExitConditions} {tid owner : Tid} {origin : KernelData}

/-- The copy primitive (lean-x86) stores into user memory only. -/
theorem ended (address : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    IoG L tid owner origin (writeUserBytesEnd address bytes n full) :=
  IoG.memory (fun r => Procs.MemoryFrame.writeEnd r)

theorem scatterCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    IoG L tid owner origin (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | gio_walk

theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    IoG L tid owner origin (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : IoG L tid owner origin (checkUserAccess a addr len) :=
    IoG.read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact IoG.read Walk.Reads.space | gio_walk

theorem socketHeld (file : OpenFileId) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  apply IoG.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  IoG.unchanged (IoWalk.setVsock id st) (by rintro _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩)

theorem socketWait (it : SocketTransfer) (wait : VsockWait) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply IoG.block | gio_walk

theorem receive (it : SocketTransfer) (resuming : Bool) :
    IoG L tid owner origin (Vsock.receive it resuming) := by
  have count : IoG L tid owner origin readCount := by unfold readCount; repeat' gio_walk
  unfold Vsock.receive
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply socketWait
    | with_reducible apply setVsock
    | with_reducible exact count
    | with_reducible apply scatterCount
    | gio_walk

theorem brokenPipe (other : tid ≠ pid1) (n : Nat) (flags : BitVec 32) :
    IoG L tid pid1 origin (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply IoG.sigpipe other | gio_walk

theorem send (other : tid ≠ pid1) (it : SocketTransfer) :
    IoG L tid pid1 origin (Vsock.send it) := by
  have emit (id output) : IoG L tid pid1 origin (Network.emit id output) := by
    rintro _ _ _ h ⟨⟩; exact h
  have dropped {α : Type} {op : SysM α} (keeps : IoG L tid pid1 origin op) :
      IoG L tid pid1 origin (discard op) := by
    show IoG L tid pid1 origin (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | gio_walk
  have peek (m) : IoG L tid pid1 origin (peekAnswers m) := by unfold peekAnswers; repeat' gio_walk
  have gather (bs n) : IoG L tid pid1 origin (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply IoG.read (Walk.Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | gio_walk
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe other
    | with_reducible apply IoG.read (Walk.Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | gio_walk

theorem pipeOf (id : PipeId) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  apply IoG.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

theorem setPipe (id : PipeId) (p : LinuxUser.Pipe) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) :=
  IoG.unchanged (IoWalk.setPipe id p) (by rintro _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩)

theorem notifyReaders (id : PipeId) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) :=
  IoG.update _ (fun k => Quiet.notifyPipeReaders k _ _)

theorem notifyWriters (id : PipeId) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) :=
  IoG.update _ (fun k => Quiet.notifyPipeWriters k _ _)

theorem notifyAfterWrite (id : PipeId) (first : Bool) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | gio_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount : IoG L tid owner origin readCount := by unfold readCount; repeat' gio_walk

private theorem pipeDrop {α : Type} {op : SysM α} (keeps : IoG L tid owner origin op) : IoG L tid owner origin (discard op) := by
  show IoG L tid owner origin (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | gio_walk

private theorem pipeOfCount (available n : Nat) : IoG L tid owner origin (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' gio_walk

private theorem pipePeek (n : Nat) : IoG L tid owner origin (peekAnswers n) := by unfold peekAnswers; repeat' gio_walk

private theorem pipeWriteChoice (chunks : Nat) : IoG L tid owner origin (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | gio_walk

theorem readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : IoG L tid owner origin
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
    | with_reducible apply IoG.block
    | gio_walk

theorem readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) : IoG L tid owner origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id buffers count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | gio_walk

theorem discardAnswer : IoG L tid owner origin (discard readAnswer) := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ st run
  cases answers <;> cases run; exact st

set_option maxHeartbeats 1500000 in
theorem writePass (other : tid ≠ pid1) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) : IoG L tid pid1 origin
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first
    | with_reducible exact pipeCount
    | with_reducible apply pipeOfCount
    | with_reducible apply pipeWriteChoice
    | with_reducible apply pipeDrop
    | with_reducible apply pipeOf
    | with_reducible apply IoG.sigpipe other
    | with_reducible apply notifyAfterWrite
    | with_reducible apply notifyReaders
    | with_reducible exact discardAnswer
    | with_reducible apply readBuffers
    | with_reducible apply setPipe
    | with_reducible apply IoG.block
    | gio_walk

theorem pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    IoG L tid owner origin (Pipe.read file opened id buffer count) := by
  unfold Pipe.read
  exact readIterator _ _ _ _ _

theorem pipeWrite (other : tid ≠ pid1) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffer count : BitVec 64) : IoG L tid pid1 origin (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass other | gio_walk

theorem pipeVector (other : tid ≠ pid1) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (address : BitVec 64) (count : BitVec 32) (writing : Bool) :
    IoG L tid pid1 origin (Pipe.vector file opened id address count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible apply writePass other
    | with_reducible apply readIterator
    | with_reducible apply IoG.read (Walk.Reads.importIovecs ..)
    | gio_walk

end GioWalk

namespace GioRegular
open LinuxUser.Syscalls.Files
variable {L : ExitConditions} {tid : Tid} {origin : KernelData}

theorem iovecs {owner : Tid} (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) :
    IoG L tid owner origin (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | gio_walk

set_option hygiene false in
local macro "gio_regular" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with (IoG.sigxfsz other)
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply Files.WriteActions.direct
  | with_reducible apply Files.WriteActions.immutable
  | with_reducible apply iovecs
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.getState
  | with_reducible apply IoG.read (Walk.Reads.importIovecs ..)
  | with_reducible apply IoG.mapped
  | gio_walk)

private theorem writeQuiet {k : KernelData} {table : FileTable} (c : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k c) : Quiet k (Write.effect k (.file c) choice).kernel :=
  (privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.writeEffect) c choice

private theorem writevQuiet {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k c) : Quiet k (Writev.effect k (.file c) choice).kernel :=
  (privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.writevEffect) c choice

theorem write (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (buf count : BitVec 64) : IoG L tid pid1 origin (Write.executeFile d space buf count) := by
  intro c l out h ran
  obtain ⟨_, _, post⟩ := file_kernel_result (base := GBase L tid pid1 origin)
    (post := fun _ => GBase L tid pid1 origin) d space buf count (IoG.sigxfsz other)
    (fun _ _ h => h) (fun _ _ cred => saved.quiet (Quiet.removePrivileges ..))
    (fun ctx _ _ choice => saved.quiet (writeQuiet ctx choice)) h ran
  exact post

private theorem refusal (other : tid ≠ pid1) {k : KernelData} (saved : GBase L tid pid1 origin k)
    (call md cred file opened lim seals size pos n follows) (check : Nat → SysM Unit)
    (reads : ∀ i, IoG L tid pid1 origin (check i)) :
    IoG L tid pid1 origin (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact saved.quiet (Quiet.removePrivileges ..))
    | with_reducible exact reads _
    | gio_regular

private theorem writevChoice (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (c : Writev.FileTarget.Context k table) :
    IoG L tid pid1 origin (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show IoG L tid pid1 origin (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' gio_regular

theorem writev (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (addr : BitVec 64) (n : BitVec 32) : IoG L tid pid1 origin (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | (apply KernelKeeps.effect; exact saved.quiet (writevQuiet _ _))
    | (with_reducible apply refusal other saved; intro n; exact iovecs ..)
    | with_reducible apply writevChoice other
    | gio_regular

private theorem readChoice (other : tid ≠ pid1) (call pos k ctx regular) :
    IoG L tid pid1 origin (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' gio_regular

private theorem readEffect (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k) (c : Read.FileTarget.Context k table)
    (ch : Read.FileTarget.Choice k c) : IoG L tid pid1 origin (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect
       exact saved.quiet (Quiet.offset_after (Quiet.copy (by assumption)) c.openFilePresent _))
    | (apply KernelKeeps.effect; exact saved.quiet (Quiet.copy (by assumption)))
    | gio_regular

theorem read (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (buffer count : BitVec 64) : IoG L tid pid1 origin (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first | with_reducible apply readEffect other saved | with_reducible apply readChoice other | gio_regular

private theorem readvChoice (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (c : Readv.Context k table) (reg) : IoG L tid pid1 origin (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' gio_regular

private theorem readvEffect (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k) (c : Readv.Context k table) (ch : Readv.Choice k c) :
    IoG L tid pid1 origin (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect
       exact saved.quiet (Quiet.offset_after (Quiet.iovecs (by assumption)) c.openFilePresent _))
    | (apply KernelKeeps.effect; exact saved.quiet (Quiet.iovecs (by assumption)))
    | gio_regular

theorem readv (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k) (d : DescriptorContext k table) (space : AddressSpace)
    (addr : BitVec 64) (n : BitVec 32) : IoG L tid pid1 origin (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first | with_reducible apply readvEffect other saved | with_reducible apply readvChoice other | gio_regular

end GioRegular

namespace GioTargets
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Transfers
variable {L : ExitConditions} {tid : Tid} {origin : KernelData}

private theorem socketReceive {owner : Tid} (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : GBase L tid owner origin c.kernel)
    (ran : (Transfer.receive it addressed).run c = .ok (out, l)) : GBase L tid owner origin l.kernel := by
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : IoG L tid owner origin _ from act m tail
  repeat' first
    | with_reducible apply GioWalk.receive
    | with_reducible apply IoG.read (Walk.Reads.errors _)
    | gio_walk

private theorem socketSend (other : tid ≠ pid1) (it : SocketTransfer) (addressed : Bool)
    {c l : Context} {out} (sockets : OnlyVsockSockets c.kernel) (m : GBase L tid pid1 origin c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out, l)) : GBase L tid pid1 origin l.kernel := by
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : IoG L tid pid1 origin _ from act m tail
  repeat' first
    | with_reducible apply GioWalk.send other
    | with_reducible apply IoG.read (Walk.Reads.errors _)
    | gio_walk

private theorem socketVector (other : tid ≠ pid1) (f flags addr count writing) {c last : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : GBase L tid pid1 origin c.kernel)
    (ran : (Transfer.vector f flags addr count writing).run c = .ok (out, last)) :
    GBase L tid pid1 origin last.kernel := by
  unfold Transfer.vector at ran
  obtain ⟨i, mid, look, tail⟩ := run_bind_ok ran
  have same := Walk.Reads.importIovecs _ _ look
  have ms : GBase L tid pid1 origin mid.kernel := same ▸ m
  have ss : OnlyVsockSockets mid.kernel := same ▸ sockets
  cases i with
  | failed | empty => cases tail; exact ms
  | imported iovecs =>
    dsimp only at tail
    try simp only [pure_bind] at tail
    split at tail
    · exact socketSend other _ _ ss ms tail
    · exact socketReceive _ _ ss ms tail

private theorem driverRead {owner : Tid} {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) :
    IoG L tid owner origin (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {owner : Tid} {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) :
    IoG L tid owner origin (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : GBase L tid pid1 origin ctx.kernel)
    (ran : (FileOperations.read d space buf count access).run ctx = .ok (out, last)) :
    GBase L tid pid1 origin last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact GioRegular.read other saved d space buf count m ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact GioWalk.pipeRead _ _ _ _ _ m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoG L tid pid1 origin _ from act m ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply IoG.mapped
      | with_reducible apply IoG.read (Walk.Reads.importIovecs ..)
      | gio_walk
  · split at ran
    · cases ran; exact m
    · exact socketReceive _ _ sockets m ran

private theorem writeTarget (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : GBase L tid pid1 origin ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out, last)) :
    GBase L tid pid1 origin last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact GioRegular.write other saved d space buf count m ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact GioWalk.pipeWrite other _ _ _ _ _ m ran
    | exact socketSend other _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoG L tid pid1 origin _ from act m ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply IoG.mapped
      | with_reducible apply IoG.read (Walk.Reads.importIovecs ..)
      | gio_walk

private theorem readvTarget (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : GBase L tid pid1 origin ctx.kernel)
    (ran : (FileOperations.readv d space buf count).run ctx = .ok (out, last)) :
    GBase L tid pid1 origin last.kernel := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact IoG.mapped _ (GioRegular.readv other saved d space buf count) m ran
    | exact GioWalk.pipeVector other _ _ _ _ _ _ m ran
    | exact socketVector other _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoG L tid pid1 origin _ from act m ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply IoG.mapped
      | with_reducible apply IoG.read (Walk.Reads.importIovecs ..)
      | gio_walk

private theorem writevTarget (other : tid ≠ pid1) {k : KernelData} {table : FileTable}
    (saved : GBase L tid pid1 origin k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : GBase L tid pid1 origin ctx.kernel)
    (ran : (FileOperations.writev d space buf count access).run ctx = .ok (out, last)) :
    GBase L tid pid1 origin last.kernel := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact IoG.mapped _ (GioRegular.writev other saved d space buf count) m ran
    | exact (plain.1 _ (by assumption)).elim
    | exact GioWalk.pipeVector other _ _ _ _ _ _ m ran
    | exact socketVector other _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : IoG L tid pid1 origin _ from act m ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply IoG.mapped
      | with_reducible apply IoG.read (Walk.Reads.importIovecs ..)
      | gio_walk

/-- The walk state with the two site facts the socket and descriptor branches read. -/
abbrev ConditionalInputs (L : ExitConditions) (tid owner : Tid) (origin k : KernelData) : Prop :=
  GBase L tid owner origin k ∧ OnlyVsockSockets k ∧ CallerTargets k

theorem ConditionalInputs.grow {owner : Tid} {k : KernelData} (h : ConditionalInputs L tid owner origin k) (id addr count perm kind) :
    ConditionalInputs L tid owner origin (StackGrowth.grow k id addr count perm kind) := by
  refine ⟨h.1.quiet (Quiet.grow k id addr count perm kind), ?_, h.2.2.grow id addr count perm kind⟩
  unfold StackGrowth.grow
  split <;> exact h.2.1

theorem readBody (other : tid ≠ pid1) (args : Read.Arguments) {ctx last : Context} {out}
    (h : ConditionalInputs L tid pid1 origin ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : GBase L tid pid1 origin last.kernel := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : ConditionalInputs L tid pid1 origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedRead _ _ _ _ check
    have p : ConditionalInputs L tid pid1 origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact readTarget other h.1 d plain space _ _ _ p.2.1 p.1 r

theorem writeBody (other : tid ≠ pid1) (args : Write.Arguments) {ctx last : Context} {out}
    (h : ConditionalInputs L tid pid1 origin ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : GBase L tid pid1 origin last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : ConditionalInputs L tid pid1 origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : ConditionalInputs L tid pid1 origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact writeTarget other h.1 d plain space _ _ _ p.2.1 p.1 r

theorem readvBody (other : tid ≠ pid1) (args : Readv.Arguments) {ctx last : Context} {out}
    (h : ConditionalInputs L tid pid1 origin ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out, last)) : GBase L tid pid1 origin last.kernel := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : ConditionalInputs L tid pid1 origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedReadVector _ _ check
    have p : ConditionalInputs L tid pid1 origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact readvTarget other h.1 d space _ _ p.2.1 p.1 r

theorem writevBody (other : tid ≠ pid1) (args : Writev.Arguments) {ctx last : Context} {out}
    (h : ConditionalInputs L tid pid1 origin ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out, last)) : GBase L tid pid1 origin last.kernel := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : ConditionalInputs L tid pid1 origin mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedWriteVector _ _ check
    have p : ConditionalInputs L tid pid1 origin c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · exact writevTarget other h.1 d plain space _ _ _ p.2.1 p.1 r

end GioTargets

open Transfers in
/-- A transfer handler (0, 1, 19, 20) of PID 1 keeps the child's status fields. -/
theorem transfer_pid1_g {L : ExitConditions} {tid : Tid} {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (other : tid ≠ pid1) (selected : k.current = some pid1) (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k) (member : nr.toNat ∈ [0, 1, 19, 20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ConditionalStep L tid k r.kernel := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c l : Context} {out}, GioTargets.ConditionalInputs L tid pid1 k c.kernel →
        (op raw).run c = .ok (out, l) → GBase L tid pid1 k l.kernel)
      (run_ : Syscalls.execute k n raw answers cpu = .ok r) : ConditionalStep L tid k r.kernel := by
    apply Gk.dispatch_when (ConditionalStep.refl k) which _ run_
    intro last out accepted
    exact (Contracts.Sink.growing_stacks_preserves _ (GioTargets.ConditionalInputs L tid pid1 k) (GBase L tid pid1 k)
      (fun _ _ _ => body) (fun _ a b c d e h => h.grow a b c d e)
      ⟨⟨ConditionalStep.refl k, IOBase.start selected ready⟩, sockets, targets⟩ accepted).good
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with eq | eq | eq | eq
  · rw [show nr = 0 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Read.execute (.decode a)) 0 rfl
      (GioTargets.readBody other _) ran
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Write.execute (.decode a)) 1 rfl
      (GioTargets.writeBody other _) ran
  · rw [show nr = 19 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Readv.execute (.decode a)) 19 rfl
      (GioTargets.readvBody other _) ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => LinuxUser.Syscalls.Files.Writev.execute (.decode a)) 20 rfl
      (GioTargets.writevBody other _) ran

end ProvableZdr.Gate.Proof.KfSigkill
