import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillStage
import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyIO
import ProvableZdr.Gate.Proof.Faithful.PublicationTransfer

/-! # `KillAt` through `read`, `write`, `readv` and `writev` (0, 1, 19, 20)

The walk of `PubIO.lean` with `KillAt base tgt` in place of `Frame.Publication.Rows base`. A queued
SIGPIPE or SIGXFSZ only extends the caller's private queue; a fatal SIGPIPE stages the exit of the
caller's group (`KillAt.fatal`, which needs `Files.DeliveryReady`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open Files.WriteActions (KernelKeeps)

/-- `op` keeps `KillAt base tgt` and `MaskSteps.ReadyRows`. -/
abbrev KReady (base : KernelData) (tgt : Tid) {α : Type} (op : SysM α) :=
  KernelKeeps (fun k => KillAt base tgt k ∧ MaskSteps.ReadyRows k) op

namespace KillRegular
open ProvableZdr.Gate.Proof.Files.WriteActions

private theorem stripped {base k : KernelData} {tgt : Tid} (m : KillAt base tgt k) (file cred) :
    KillAt base tgt (k.removeFilePrivileges file cred) :=
  let q := Quiet.removePrivileges k file cred
  m.tables q.tasks q.processes

private theorem signal {base : KernelData} {tgt : Tid} : KWalk base tgt SendSignal.sendFileSizeSignal := by
  intro c last out m ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨tid, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare tid t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) tid t Signal.SI_USER _ _ _ prep
  have prior : KillAt base tgt next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ m
  cases del with
  | dropped => cases r3; exact prior
  | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    exact prior.frame (.modifyTask tid _ (fun _ => ⟨rfl, rfl, fun live => ⟨live, id⟩⟩))

theorem write {base k : KernelData} {tgt : Tid} {table : FileTable} (m : KillAt base tgt k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64) :
    KWalk base tgt (Write.executeFile d space buf count) := by
  intro c l out h ran
  obtain ⟨_,_,post⟩ := file_kernel_result (base := KillAt base tgt) (post := fun _ => KillAt base tgt) d space buf count signal
    (fun _ _ h => h) (fun _ _ cred => stripped m _ cred)
    (fun _ _ _ choice => m.setter (SetterFrame.RegularWrite.write_effect _ choice)) h ran
  exact post

private theorem iovecs {base : KernelData} {tgt : Tid} (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) :
    KWalk base tgt (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | pub_walk

local macro "regular_walk" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with signal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply Files.WriteActions.direct
  | with_reducible apply Files.WriteActions.immutable
  | with_reducible apply iovecs
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.getState
  | with_reducible apply KWalk.read (Reads.importIovecs ..)
  | with_reducible apply KWalk.mapped
  | pub_walk)

private theorem refusal {base k : KernelData} {tgt : Tid} (m : KillAt base tgt k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, KWalk base tgt (check i)) :
    KWalk base tgt (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact stripped m _ _)
    | with_reducible exact reads _
    | regular_walk

private theorem writevChoice {base k : KernelData} {tgt : Tid} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    KWalk base tgt (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show KWalk base tgt (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' regular_walk

theorem writev {base k : KernelData} {tgt : Tid} {table : FileTable} (m : KillAt base tgt k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    KWalk base tgt (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible exact KernelKeeps.effect (m.setter (SetterFrame.RegularWrite.writev_effect ..))
    | (with_reducible apply refusal m; intro n; exact iovecs ..)
    | with_reducible apply writevChoice
    | regular_walk

private theorem readChoice {base : KernelData} {tgt : Tid} (call pos k ctx regular) :
    KWalk base tgt (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' regular_walk

private theorem offset {base k : KernelData} {tgt : Tid} (m : KillAt base tgt k) (id file pos) :
    KillAt base tgt (k.setOpenFileOffset id file pos) :=
  m.tables rfl rfl

private theorem readEffect {base k : KernelData} {tgt : Tid} {table : FileTable} (m : KillAt base tgt k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) :
    KWalk base tgt (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact offset (m.setter (SetterFrame.userCopy (by assumption))) _ _ _)
    | (apply KernelKeeps.effect; exact m.setter (SetterFrame.userCopy (by assumption)))
    | regular_walk

theorem read {base k : KernelData} {tgt : Tid} {table : FileTable} (m : KillAt base tgt k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : KWalk base tgt (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first | with_reducible apply readEffect m | with_reducible apply readChoice | regular_walk

private theorem readvChoice {base k : KernelData} {tgt : Tid} {table : FileTable} (c : Readv.Context k table) (reg) :
    KWalk base tgt (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' regular_walk

private theorem readvEffect {base k : KernelData} {tgt : Tid} {table : FileTable} (m : KillAt base tgt k) (c : Readv.Context k table)
    (ch : Readv.Choice k c) : KWalk base tgt (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect; exact offset (m.setter (SetterFrame.RegularRead.copy_iovecs (by assumption))) _ _ _)
    | (apply KernelKeeps.effect; exact m.setter (SetterFrame.RegularRead.copy_iovecs (by assumption)))
    | regular_walk

theorem readv {base k : KernelData} {tgt : Tid} {table : FileTable} (m : KillAt base tgt k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : KWalk base tgt (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first | with_reducible apply readvEffect m | with_reducible apply readvChoice | regular_walk

end KillRegular

namespace KillIO

private theorem withSetter {base : KernelData} {tgt : Tid} {α} {op : SysM α}
    (mask : MaskSteps.Safe op) (frame : SetterFrame.Action op) : KReady base tgt op :=
  fun h ran => ⟨h.1.setter (frame ran),mask h.2 ran⟩

private theorem readOnly {base : KernelData} {tgt : Tid} {α} {op : SysM α} (read : Reads op) : KReady base tgt op :=
  fun h ran => read ran ▸ h

private theorem listLoop {base : KernelData} {tgt : Tid} {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, KReady base tgt (f x a)) : KReady base tgt (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret (base := fun k => KillAt base tgt k ∧ MaskSteps.ReadyRows k) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (base := fun k => KillAt base tgt k ∧ MaskSteps.ReadyRows k) (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret (base := fun k => KillAt base tgt k ∧ MaskSteps.ReadyRows k) _ | exact ih _

private theorem rangeLoop {base : KernelData} {tgt : Tid} {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, KReady base tgt (f i a)) : KReady base tgt (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ z f each

private theorem signal {base : KernelData} {tgt : Tid} (target : Tid) (receiver : Task) :
    KReady base tgt (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  refine ⟨?_,MaskSteps.Safe.signal target receiver h.2 ran⟩
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have prior : KillAt base tgt mid.kernel := eq.symm ▸ h.1
  cases delivery with
  | dropped result => cases tail; exact prior
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    exact prior.frame (.modifyTask _ _ (fun _ => ⟨rfl, rfl, fun live => ⟨live, id⟩⟩))
  | fatal =>
    obtain ⟨caller,next,read,body⟩ := run_bind_ok tail
    obtain ⟨rfl,hit⟩ := run_getCurrentTask read
    exact KillAt.fatal prior (eq.symm ▸ h.2.2) hit body

private theorem sameTables {base : KernelData} {tgt : Tid} {α} {op : SysM α} (mask : MaskSteps.Safe op)
    (frame : ∀ {c l value}, op.run c = .ok (value,l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes) : KReady base tgt op := by
  intro c l v h ran
  obtain ⟨tasks,groups⟩ := frame ran
  exact ⟨h.1.tables tasks groups,mask h.2 ran⟩

private theorem setVsock {base : KernelData} {tgt : Tid} (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    KReady base tgt ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  apply sameTables (MaskSteps.Safe.setVsock id st)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem setPipe {base : KernelData} {tgt : Tid} (id : PipeId) (p : LinuxUser.Pipe) :
    KReady base tgt ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  apply sameTables (MaskSteps.Safe.setPipe id p)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem notifyReaders {base : KernelData} {tgt : Tid} (id : PipeId) :
    KReady base tgt ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  apply sameTables (MaskSteps.Safe.notifyReaders id)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

local macro "io_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.current
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.succeeds
  | with_reducible exact readOnly (Reads.errors _)
  | with_reducible exact withSetter (MaskSteps.Safe.readBuffers _ _ _) (SetterFrame.PipeIO.gather _ _ _)
  | with_reducible exact withSetter (MaskSteps.Safe.scatterCount _ _ _) (SetterFrame.PipeIO.scatter _ _ _)
  | with_reducible exact withSetter (MaskSteps.Safe.socketHeld _) (ProvableZdr.Gate.Proof.SetterFrame.VsockCall.held _)
  | with_reducible exact withSetter (MaskSteps.Safe.getPipe _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.held) _)
  | with_reducible exact withSetter (MaskSteps.Safe.pipeOf _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.lookup) _)
  | with_reducible exact withSetter (MaskSteps.Safe.block _) (SetterFrame.blocking _)
  | with_reducible exact withSetter (MaskSteps.Safe.notifyAfterWrite _ _) ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.SetterFrame.PipeIO.notify_after_write) _ _)
  | with_reducible apply signal
  | with_reducible apply setVsock
  | with_reducible apply setPipe
  | with_reducible apply notifyReaders
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
  | with_reducible refine rangeLoop _ _ _ (fun _ _ => ?_)
  | split)

private theorem socketWait {base : KernelData} {tgt : Tid} (it : SocketTransfer) (wait : VsockWait) :
    KReady base tgt ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' io_walk

private theorem receive {base : KernelData} {tgt : Tid} (it : SocketTransfer) (resuming : Bool) :
    KReady base tgt (Vsock.receive it resuming) := by
  have count : KReady base tgt readCount := by unfold readCount; repeat' io_walk
  unfold Vsock.receive
  repeat' first | with_reducible apply socketWait | with_reducible exact count | io_walk

private theorem firstSend {base : KernelData} {tgt : Tid} (it : SocketTransfer) : KReady base tgt (Vsock.send it) := by
  have broken (n flags) : KReady base tgt (Stream.brokenPipe n flags) := by
    unfold Stream.brokenPipe
    repeat' io_walk
  have dropped {α : Type} {op : SysM α} (keeps : KReady base tgt op) : KReady base tgt (discard op) := by
    rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
    repeat' first | exact keeps | io_walk
  have peek (m) : KReady base tgt (peekAnswers m) := by unfold peekAnswers; repeat' io_walk
  have gather (buffers n) : KReady base tgt (Message.gather buffers n) := by
    unfold Message.gather
    repeat' first | with_reducible exact peek _ | with_reducible apply dropped | io_walk
  have emit (id out) : KReady base tgt (Network.emit id out) := by rintro _ _ _ h ⟨⟩; exact h
  unfold Vsock.send
  repeat' first | with_reducible apply broken | with_reducible apply gather
                | with_reducible apply emit | with_reducible apply socketWait | io_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount {base : KernelData} {tgt : Tid} : KReady base tgt readCount := by unfold readCount; repeat' io_walk

private theorem pipeDrop {base : KernelData} {tgt : Tid} {α : Type} {op : SysM α} (keeps : KReady base tgt op) : KReady base tgt (discard op) := by
  show KReady base tgt (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | io_walk

private theorem pipeOfCount {base : KernelData} {tgt : Tid} (available n : Nat) : KReady base tgt (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' io_walk

private theorem pipePeek {base : KernelData} {tgt : Tid} (n : Nat) : KReady base tgt (peekAnswers n) := by unfold peekAnswers; repeat' io_walk

private theorem pipeWriteChoice {base : KernelData} {tgt : Tid} (chunks : Nat) : KReady base tgt (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | io_walk

set_option maxHeartbeats 1500000 in
private theorem writePass {base : KernelData} {tgt : Tid} (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (n written : Nat) (first : Bool) :
    KReady base tgt ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers n written first) := by
  have discardAnswer : KReady base tgt (discard readAnswer) := by
    rintro ⟨k,answers,ev,g,cpu⟩ _ _ h run
    cases answers <;> cases run; exact h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible exact discardAnswer | io_walk

private theorem firstPipe {base : KernelData} {tgt : Tid} (f opened id addr count) : KReady base tgt (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | io_walk

private theorem pipeVector {base : KernelData} {tgt : Tid} (f opened id addr count) :
    KReady base tgt (Pipe.vector f opened id addr count true) := by
  unfold Pipe.vector
  simp only [ite_true]
  repeat' first
    | with_reducible apply writePass
    | with_reducible apply readOnly (Reads.importIovecs ..)
    | io_walk


private abbrev State (base : KernelData) (tgt : Tid) (k : KernelData) := KillAt base tgt k ∧ MaskSteps.ReadyRows k

private theorem socketReceive {base : KernelData} {tgt : Tid} (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : State base tgt c.kernel)
    (ran : (Transfer.receive it addressed).run c = .ok (out,l)) : KillAt base tgt l.kernel := by
  unfold Transfer.receive at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : KReady base tgt _ from (act m tail).1
  repeat' first | with_reducible apply receive | with_reducible apply readOnly (Reads.errors _) | io_walk

private theorem socketSend {base : KernelData} {tgt : Tid} (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : State base tgt c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out,l)) : KillAt base tgt l.kernel := by
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : KReady base tgt _ from (act m tail).1
  repeat' first | with_reducible apply firstSend | with_reducible apply readOnly (Reads.errors _) | io_walk

private theorem socketVector {base : KernelData} {tgt : Tid} (f flags addr count writing) {c last : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : State base tgt c.kernel)
    (ran : (Transfer.vector f flags addr count writing).run c = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold Transfer.vector at ran
  obtain ⟨i,mid,look,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ look
  have ms : State base tgt mid.kernel := same ▸ m
  have ss : OnlyVsockSockets mid.kernel := same ▸ sockets
  cases i with
  | failed | empty => cases tail; exact ms.1
  | imported iovecs =>
    dsimp only at tail
    try simp only [pure_bind] at tail
    split at tail
    · exact socketSend _ _ ss ms tail
    · exact socketReceive _ _ ss ms tail

private theorem driverRead {base : KernelData} {tgt : Tid} {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : KWalk base tgt (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _
private theorem driverWrite {base : KernelData} {tgt : Tid} {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : KWalk base tgt (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget {base k : KernelData} {tgt : Tid} {table : FileTable} (saved : KillAt base tgt k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State base tgt ctx.kernel)
    (ran : (FileOperations.read d space buf count access).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact KillRegular.read saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact m.1.setter (SetterFrame.PipeIO.read _ _ _ _ _ ran)
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KWalk base tgt _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply KWalk.mapped
      | with_reducible apply KWalk.read (Reads.importIovecs ..)
      | kill_walk
  · split at ran
    · cases ran; exact m.1
    · exact socketReceive _ _ sockets m ran

private theorem writeTarget {base k : KernelData} {tgt : Tid} {table : FileTable} (saved : KillAt base tgt k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State base tgt ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact KillRegular.write saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact (firstPipe _ _ _ _ _ m ran).1
    | exact socketSend _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KWalk base tgt _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply KWalk.mapped
      | with_reducible apply KWalk.read (Reads.importIovecs ..)
      | kill_walk

private theorem readvTarget {base k : KernelData} {tgt : Tid} {table : FileTable} (saved : KillAt base tgt k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State base tgt ctx.kernel)
    (ran : (FileOperations.readv d space buf count).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact KWalk.mapped _ (KillRegular.readv saved d space buf count) m.1 ran
    | exact m.1.setter (SetterFrame.PipeIO.read_vector _ _ _ _ _ ran)
    | exact socketVector _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KWalk base tgt _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply KWalk.mapped
      | with_reducible apply KWalk.read (Reads.importIovecs ..)
      | kill_walk

private theorem writevTarget {base k : KernelData} {tgt : Tid} {table : FileTable} (saved : KillAt base tgt k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State base tgt ctx.kernel)
    (ran : (FileOperations.writev d space buf count access).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact KWalk.mapped _ (KillRegular.writev saved d space buf count) m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (pipeVector _ _ _ _ _ m ran).1
    | exact socketVector _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : KWalk base tgt _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply KWalk.mapped
      | with_reducible apply KWalk.read (Reads.importIovecs ..)
      | kill_walk

private abbrev Inputs (base : KernelData) (tgt : Tid) (k : KernelData) := State base tgt k ∧ OnlyVsockSockets k ∧ CallerTargets k

private theorem grow {base k : KernelData} {tgt : Tid} (h : Inputs base tgt k) (id addr count perm kind) :
    Inputs base tgt (StackGrowth.grow k id addr count perm kind) := by
  have q := Quiet.grow k id addr count perm kind
  refine ⟨⟨KWalk.grow h.1.1 id addr count perm kind,
    h.1.2.1.tables q.tasks q.processes,(Handled.of_quiet q).ready h.1.2.2⟩,?_,h.2.2.grow id addr count perm kind⟩
  unfold StackGrowth.grow
  split <;> exact h.2.1

private theorem readBody {base : KernelData} {tgt : Tid} (args : Read.Arguments) {ctx last : Context} {out} (h : Inputs base tgt ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs base tgt mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedRead _ _ _ _ check
    have p : Inputs base tgt c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact readTarget h.1.1 d plain space _ _ _ p.2.1 p.1 r

private theorem writeBody {base : KernelData} {tgt : Tid} (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs base tgt ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs base tgt mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : Inputs base tgt c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact writeTarget h.1.1 d plain space _ _ _ p.2.1 p.1 r

private theorem readvBody {base : KernelData} {tgt : Tid} (args : Readv.Arguments) {ctx last : Context} {out} (h : Inputs base tgt ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs base tgt mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedReadVector _ _ check
    have p : Inputs base tgt c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact readvTarget h.1.1 d space _ _ p.2.1 p.1 r

private theorem writevBody {base : KernelData} {tgt : Tid} (args : Writev.Arguments) {ctx last : Context} {out} (h : Inputs base tgt ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : KillAt base tgt last.kernel := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs base tgt mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWriteVector _ _ check
    have p : Inputs base tgt c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact writevTarget h.1.1 d plain space _ _ _ p.2.1 p.1 r

end KillIO

open KillIO in
theorem io_kill {base k : KernelData} {tgt : Tid} {nr raw answers cpu r} (m : KillAt base tgt k) (masks : MaskSteps.Rows k)
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (member : nr.toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : KillAt base tgt r.kernel := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c l : Context} {out}, Inputs base tgt c.kernel → (op raw).run c = .ok (out,l) → KillAt base tgt l.kernel)
      (run_ : Syscalls.execute k n raw answers cpu = .ok r) : KillAt base tgt r.kernel := by
    apply KWalk.dispatch m which _ run_
    intro last out accepted
    exact Contracts.Sink.growing_stacks_preserves _ (Inputs base tgt) (KillAt base tgt) (fun _ _ _ => body)
      (fun _ a b c d e h => grow h a b c d e) ⟨⟨m,masks,ready⟩,sockets,targets⟩ accepted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq
  · rw [show nr = 0 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Read.execute (.decode a)) 0 rfl (readBody _) ran
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Write.execute (.decode a)) 1 rfl (writeBody _) ran
  · rw [show nr = 19 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Readv.execute (.decode a)) 19 rfl (readvBody _) ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Writev.execute (.decode a)) 20 rfl (writevBody _) ran

end ProvableZdr.Gate.Proof.KfSigkill
