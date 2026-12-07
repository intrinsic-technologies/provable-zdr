import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentWalk
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyIO
import ProvableZdr.Gate.Proof.Faithful.PublicationTransfer

/-! # `ResumeKillStep` through `read`, `write`, `readv` and `writev` (0, 1, 19, 20)

Copy of the parent's `RkIO.lean` (itself a copy of `MaskSteps.IO.transfer_rows` and the regular-file
walks of `MasksReplyFile.lean`) with `ResumeKillStep tid base` in place of `Frame.Publication.ResumeKillStep tid base`.
The only change to a task's group is a fatal SIGPIPE, a staged non-SIGKILL group exit
(`Safe.fatal` of `ResumeKill.lean`, which needs the child to lead its group: `lead`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open Files.WriteActions (KernelKeeps)

/-- `op` keeps `ResumeKillStep tid base` and `MaskSteps.ReadyRows`. -/
abbrev RkReady (tid : Tid) (base : KernelData) {α : Type} (op : SysM α) :=
  KernelKeeps (fun k => ResumeKillStep tid base k ∧ MaskSteps.ReadyRows k) op

namespace RkRegular
open ProvableZdr.Gate.Proof.Files.WriteActions

private theorem stripped {tid : Tid} {base k : KernelData} (m : ResumeKillStep tid base k) (file cred) :
    ResumeKillStep tid base (k.removeFilePrivileges file cred) :=
  let q := Quiet.removePrivileges k file cred
  m.trans (.tables q.tasks q.processes)

private theorem signal {tid : Tid} {base : KernelData} : Rk tid base SendSignal.sendFileSizeSignal := by
  intro c last out m ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨t0, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare t0 t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) t0 t Signal.SI_USER _ _ _ prep
  have prior : ResumeKillStep tid base next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ m
  cases del with
  | dropped => cases r3; exact prior
  | fatal => cases r3; exact prior
  | queued info =>
    cases r3
    refine prior.trans (ResumeKillStep.of_views (fun p found => ⟨p, found, rfl, rfl⟩) ?_)
    rw [task?_modifyTask]
    split
    · rename_i same; subst same; simp only [Option.map_map, Function.comp_def]; rfl
    · rfl

theorem write {tid : Tid} {base k : KernelData} {table : FileTable} (m : ResumeKillStep tid base k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64) :
    Rk tid base (Write.executeFile d space buf count) := by
  intro c l out h ran
  obtain ⟨_,_,post⟩ := file_kernel_result (base := ResumeKillStep tid base) (post := fun _ => ResumeKillStep tid base) d space buf count signal
    (fun _ _ h => h) (fun _ _ cred => stripped m _ cred)
    (fun _ _ _ choice => m.trans (.setter (SetterFrame.RegularWrite.write_effect _ choice))) h ran
  exact post

private theorem iovecs {tid : Tid} {base : KernelData} (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) :
    Rk tid base (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | rk_walk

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
  | with_reducible apply Rk.read (Reads.importIovecs ..)
  | with_reducible apply Rk.mapped
  | rk_walk)

private theorem refusal {tid : Tid} {base k : KernelData} (m : ResumeKillStep tid base k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Rk tid base (check i)) :
    Rk tid base (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact stripped m _ _)
    | with_reducible exact reads _
    | regular_walk

private theorem writevChoice {tid : Tid} {base k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    Rk tid base (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Rk tid base (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' regular_walk

theorem writev {tid : Tid} {base k : KernelData} {table : FileTable} (m : ResumeKillStep tid base k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    Rk tid base (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible exact KernelKeeps.effect (m.trans (.setter (SetterFrame.RegularWrite.writev_effect ..)))
    | (with_reducible apply refusal m; intro n; exact iovecs ..)
    | with_reducible apply writevChoice
    | regular_walk

private theorem readChoice {tid : Tid} {base : KernelData} (call pos k ctx regular) :
    Rk tid base (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' regular_walk

private theorem offset {tid : Tid} {base k : KernelData} (m : ResumeKillStep tid base k) (id file pos) :
    ResumeKillStep tid base (k.setOpenFileOffset id file pos) :=
  m.trans (.tables rfl rfl)

private theorem readEffect {tid : Tid} {base k : KernelData} {table : FileTable} (m : ResumeKillStep tid base k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) :
    Rk tid base (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact offset (m.trans (.setter (SetterFrame.userCopy (by assumption)))) _ _ _)
    | (apply KernelKeeps.effect; exact m.trans (.setter (SetterFrame.userCopy (by assumption))))
    | regular_walk

theorem read {tid : Tid} {base k : KernelData} {table : FileTable} (m : ResumeKillStep tid base k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : Rk tid base (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first | with_reducible apply readEffect m | with_reducible apply readChoice | regular_walk

private theorem readvChoice {tid : Tid} {base k : KernelData} {table : FileTable} (c : Readv.Context k table) (reg) :
    Rk tid base (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' regular_walk

private theorem readvEffect {tid : Tid} {base k : KernelData} {table : FileTable} (m : ResumeKillStep tid base k) (c : Readv.Context k table)
    (ch : Readv.Choice k c) : Rk tid base (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect; exact offset (m.trans (.setter (SetterFrame.RegularRead.copy_iovecs (by assumption)))) _ _ _)
    | (apply KernelKeeps.effect; exact m.trans (.setter (SetterFrame.RegularRead.copy_iovecs (by assumption))))
    | regular_walk

theorem readv {tid : Tid} {base k : KernelData} {table : FileTable} (m : ResumeKillStep tid base k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : Rk tid base (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first | with_reducible apply readvEffect m | with_reducible apply readvChoice | regular_walk

end RkRegular

namespace RkIO

private theorem withSetter {tid : Tid} {base : KernelData} {α} {op : SysM α}
    (mask : MaskSteps.Safe op) (frame : SetterFrame.Action op) : RkReady tid base op :=
  fun h ran => ⟨h.1.trans (.setter (frame ran)),mask h.2 ran⟩

private theorem readOnly {tid : Tid} {base : KernelData} {α} {op : SysM α} (read : Reads op) : RkReady tid base op :=
  fun h ran => read ran ▸ h

private theorem listLoop {tid : Tid} {base : KernelData} {α β : Type} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (each : ∀ x a, RkReady tid base (f x a)) : RkReady tid base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact KernelKeeps.ret (base := fun k => ResumeKillStep tid base k ∧ MaskSteps.ReadyRows k) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply KernelKeeps.seq (base := fun k => ResumeKillStep tid base k ∧ MaskSteps.ReadyRows k) (each x z)
    rintro (_ | _) <;> first | exact KernelKeeps.ret (base := fun k => ResumeKillStep tid base k ∧ MaskSteps.ReadyRows k) _ | exact ih _

private theorem rangeLoop {tid : Tid} {base : KernelData} {β : Type} (r : Std.Legacy.Range) (z : β)
    (f : Nat → β → SysM (ForInStep β)) (each : ∀ i a, RkReady tid base (f i a)) : RkReady tid base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact listLoop _ z f each

private theorem signal {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (target : Tid) (receiver : Task) :
    RkReady tid base (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out h ran
  refine ⟨?_,MaskSteps.Safe.signal target receiver h.2 ran⟩
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  have prior : ResumeKillStep tid base mid.kernel := eq.symm ▸ h.1
  cases delivery with
  | dropped result => cases tail; exact prior
  | queued info =>
    obtain ⟨_,next,queued,done_⟩ := run_bind_ok tail
    cases done_; cases queued
    refine prior.trans (ResumeKillStep.of_views (fun p found => ⟨p, found, rfl, rfl⟩) ?_)
    rw [task?_modifyTask]
    split
    · rename_i same; subst same; simp only [Option.map_map, Function.comp_def]; rfl
    · rfl
  | fatal =>
    obtain ⟨caller,next,read,body⟩ := run_bind_ok tail
    obtain ⟨rfl,hit⟩ := run_getCurrentTask read
    unfold SendSignal.killCaller at body
    exact prior.trans (Safe.fatal (by decide) (leader_of prior lead) (eq.symm ▸ h.2.2) body).1

private theorem sameTables {tid : Tid} {base : KernelData} {α} {op : SysM α} (mask : MaskSteps.Safe op)
    (frame : ∀ {c l value}, op.run c = .ok (value,l) →
      l.kernel.tasks = c.kernel.tasks ∧ l.kernel.processes = c.kernel.processes) : RkReady tid base op := by
  intro c l v h ran
  obtain ⟨tasks,groups⟩ := frame ran
  exact ⟨h.1.trans (.tables tasks groups),mask h.2 ran⟩

private theorem setVsock {tid : Tid} {base : KernelData} (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    RkReady tid base ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  apply sameTables (MaskSteps.Safe.setVsock id st)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem setPipe {tid : Tid} {base : KernelData} (id : PipeId) (p : LinuxUser.Pipe) :
    RkReady tid base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  apply sameTables (MaskSteps.Safe.setPipe id p)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

private theorem notifyReaders {tid : Tid} {base : KernelData} (id : PipeId) :
    RkReady tid base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  apply sameTables (MaskSteps.Safe.notifyReaders id)
  rintro _ _ _ ⟨⟩
  exact ⟨rfl,rfl⟩

set_option hygiene false in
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
  | with_reducible apply signal lead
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

private theorem socketWait {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (it : SocketTransfer) (wait : VsockWait) :
    RkReady tid base ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' io_walk

private theorem receive {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (it : SocketTransfer) (resuming : Bool) :
    RkReady tid base (Vsock.receive it resuming) := by
  have count : RkReady tid base readCount := by unfold readCount; repeat' io_walk
  unfold Vsock.receive
  repeat' first | with_reducible apply socketWait lead | with_reducible exact count | io_walk

private theorem firstSend {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (it : SocketTransfer) : RkReady tid base (Vsock.send it) := by
  have broken (n flags) : RkReady tid base (Stream.brokenPipe n flags) := by
    unfold Stream.brokenPipe
    repeat' io_walk
  have dropped {α : Type} {op : SysM α} (keeps : RkReady tid base op) : RkReady tid base (discard op) := by
    show RkReady tid base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | io_walk
  have peek (m) : RkReady tid base (peekAnswers m) := by unfold peekAnswers; repeat' io_walk
  have gather (buffers n) : RkReady tid base (Message.gather buffers n) := by
    unfold Message.gather
    repeat' first | with_reducible exact peek _ | with_reducible apply dropped | io_walk
  have emit (id out) : RkReady tid base (Network.emit id out) := by rintro _ _ _ h ⟨⟩; exact h
  unfold Vsock.send
  repeat' first | with_reducible apply broken | with_reducible apply gather
                | with_reducible apply emit | with_reducible apply socketWait lead | io_walk


/-- The pipe passes (lean-x86): the reply's count, its bound, a discarded copy,
and the write pass's failure choice. -/
private theorem pipeCount {tid : Tid} {base : KernelData} : RkReady tid base readCount := by unfold readCount; repeat' io_walk

private theorem pipeDrop {tid : Tid} {base : KernelData} {α : Type} {op : SysM α} (keeps : RkReady tid base op) : RkReady tid base (discard op) := by
  show RkReady tid base (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | io_walk

private theorem pipeOfCount {tid : Tid} {base : KernelData} (available n : Nat) : RkReady tid base (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' io_walk

private theorem pipePeek {tid : Tid} {base : KernelData} (n : Nat) : RkReady tid base (peekAnswers n) := by unfold peekAnswers; repeat' io_walk

private theorem pipeWriteChoice {tid : Tid} {base : KernelData} (chunks : Nat) : RkReady tid base (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact pipePeek _ | with_reducible apply pipeDrop | io_walk

set_option maxHeartbeats 1500000 in
private theorem writePass {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (n written : Nat) (first : Bool) :
    RkReady tid base ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers n written first) := by
  have discardAnswer : RkReady tid base (discard readAnswer) := by
    rintro ⟨k,answers,ev,g,cpu⟩ _ _ h run
    cases answers <;> cases run; exact h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  repeat' first | with_reducible exact pipeCount | with_reducible apply pipeOfCount | with_reducible apply pipeWriteChoice | with_reducible apply pipeDrop | with_reducible exact discardAnswer | io_walk

private theorem firstPipe {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (f opened id addr count) : RkReady tid base (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass lead | io_walk

private theorem pipeVector {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (f opened id addr count) :
    RkReady tid base (Pipe.vector f opened id addr count true) := by
  unfold Pipe.vector
  simp only [ite_true]
  repeat' first
    | with_reducible apply writePass lead
    | with_reducible apply readOnly (Reads.importIovecs ..)
    | io_walk

private abbrev State (tid : Tid) (base k : KernelData) := ResumeKillStep tid base k ∧ MaskSteps.ReadyRows k

private theorem socketReceive {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : State tid base c.kernel)
    (ran : (Transfer.receive it addressed).run c = .ok (out,l)) : ResumeKillStep tid base l.kernel := by
  unfold Transfer.receive at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : RkReady tid base _ from (act m tail).1
  repeat' first | with_reducible apply receive lead | with_reducible apply readOnly (Reads.errors _) | io_walk

private theorem socketSend {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : State tid base c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out,l)) : ResumeKillStep tid base l.kernel := by
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : RkReady tid base _ from (act m tail).1
  repeat' first | with_reducible apply firstSend lead | with_reducible apply readOnly (Reads.errors _) | io_walk

private theorem socketVector {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (f flags addr count writing) {c last : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : State tid base c.kernel)
    (ran : (Transfer.vector f flags addr count writing).run c = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold Transfer.vector at ran
  obtain ⟨i,mid,look,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ look
  have ms : State tid base mid.kernel := same ▸ m
  have ss : OnlyVsockSockets mid.kernel := same ▸ sockets
  cases i with
  | failed | empty => cases tail; exact ms.1
  | imported iovecs =>
    dsimp only at tail
    try simp only [pure_bind] at tail
    split at tail
    · exact socketSend lead _ _ ss ms tail
    · exact socketReceive lead _ _ ss ms tail

private theorem driverRead {tid : Tid} {base : KernelData} {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : Rk tid base (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _
private theorem driverWrite {tid : Tid} {base : KernelData} {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : Rk tid base (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem readTarget {tid : Tid} {base k : KernelData} (lead : LeaderT tid base) {table : FileTable} (saved : ResumeKillStep tid base k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State tid base ctx.kernel)
    (ran : (FileOperations.read d space buf count access).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact RkRegular.read saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact m.1.trans (.setter (SetterFrame.PipeIO.read _ _ _ _ _ ran))
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Rk tid base _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply Rk.mapped
      | with_reducible apply Rk.read (Reads.importIovecs ..)
      | rk_walk
  · split at ran
    · cases ran; exact m.1
    · exact socketReceive lead _ _ sockets m ran

private theorem writeTarget {tid : Tid} {base k : KernelData} (lead : LeaderT tid base) {table : FileTable} (saved : ResumeKillStep tid base k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State tid base ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact RkRegular.write saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact (firstPipe lead _ _ _ _ _ m ran).1
    | exact socketSend lead _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Rk tid base _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply Rk.mapped
      | with_reducible apply Rk.read (Reads.importIovecs ..)
      | rk_walk

private theorem readvTarget {tid : Tid} {base k : KernelData} (lead : LeaderT tid base) {table : FileTable} (saved : ResumeKillStep tid base k)
    (d : DescriptorContext k table) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State tid base ctx.kernel)
    (ran : (FileOperations.readv d space buf count).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact Rk.mapped _ (RkRegular.readv saved d space buf count) m.1 ran
    | exact m.1.trans (.setter (SetterFrame.PipeIO.read_vector _ _ _ _ _ ran))
    | exact socketVector lead _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Rk tid base _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply Rk.mapped
      | with_reducible apply Rk.read (Reads.importIovecs ..)
      | rk_walk

private theorem writevTarget {tid : Tid} {base k : KernelData} (lead : LeaderT tid base) {table : FileTable} (saved : ResumeKillStep tid base k)
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : State tid base ctx.kernel)
    (ran : (FileOperations.writev d space buf count access).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact Rk.mapped _ (RkRegular.writev saved d space buf count) m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (pipeVector lead _ _ _ _ _ m ran).1
    | exact socketVector lead _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Rk tid base _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply Rk.mapped
      | with_reducible apply Rk.read (Reads.importIovecs ..)
      | rk_walk

private abbrev Inputs (tid : Tid) (base k : KernelData) := State tid base k ∧ OnlyVsockSockets k ∧ CallerTargets k

private theorem grow {tid : Tid} {base k : KernelData} (h : Inputs tid base k) (id addr count perm kind) :
    Inputs tid base (StackGrowth.grow k id addr count perm kind) := by
  have q := Quiet.grow k id addr count perm kind
  refine ⟨⟨Rk.grow h.1.1 id addr count perm kind,
    h.1.2.1.tables q.tasks q.processes,(Handled.of_quiet q).ready h.1.2.2⟩,?_,h.2.2.grow id addr count perm kind⟩
  unfold StackGrowth.grow
  split <;> exact h.2.1

private theorem readBody {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (args : Read.Arguments) {ctx last : Context} {out} (h : Inputs tid base ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs tid base mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedRead _ _ _ _ check
    have p : Inputs tid base c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact readTarget lead h.1.1 d plain space _ _ _ p.2.1 p.1 r

private theorem writeBody {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs tid base ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs tid base mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : Inputs tid base c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact writeTarget lead h.1.1 d plain space _ _ _ p.2.1 p.1 r

private theorem readvBody {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (args : Readv.Arguments) {ctx last : Context} {out} (h : Inputs tid base ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs tid base mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedReadVector _ _ check
    have p : Inputs tid base c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact readvTarget lead h.1.1 d space _ _ p.2.1 p.1 r

private theorem writevBody {tid : Tid} {base : KernelData} (lead : LeaderT tid base) (args : Writev.Arguments) {ctx last : Context} {out} (h : Inputs tid base ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : ResumeKillStep tid base last.kernel := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs tid base mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWriteVector _ _ check
    have p : Inputs tid base c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact writevTarget lead h.1.1 d plain space _ _ _ p.2.1 p.1 r

end RkIO

open RkIO in
theorem io_rk {tid : Tid} {base k : KernelData} {nr raw answers cpu r} (lead : LeaderT tid base) (m : ResumeKillStep tid base k) (masks : MaskSteps.Rows k)
    (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (member : nr.toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c l : Context} {out}, Inputs tid base c.kernel → (op raw).run c = .ok (out,l) → ResumeKillStep tid base l.kernel)
      (run_ : Syscalls.execute k n raw answers cpu = .ok r) : ResumeKillStep tid base r.kernel := by
    apply Rk.dispatch m which _ run_
    intro last out accepted
    exact Contracts.Sink.growing_stacks_preserves _ (Inputs tid base) (ResumeKillStep tid base) (fun _ _ _ => body)
      (fun _ a b c d e h => grow h a b c d e) ⟨⟨m,masks,ready⟩,sockets,targets⟩ accepted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq
  · rw [show nr = 0 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Read.execute (.decode a)) 0 rfl (readBody lead _) ran
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Write.execute (.decode a)) 1 rfl (writeBody lead _) ran
  · rw [show nr = 19 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Readv.execute (.decode a)) 19 rfl (readvBody lead _) ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Writev.execute (.decode a)) 20 rfl (writevBody lead _) ran

end ProvableZdr.Gate.Proof.KfSigkill
