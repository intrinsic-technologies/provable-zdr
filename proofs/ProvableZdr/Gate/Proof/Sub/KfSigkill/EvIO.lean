import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvConnect
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvSignal
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvRegular
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyIO
import ProvableZdr.Gate.Contracts.Reply.ReadEvents

/-! # `read`, `write`, `readv` and `writev` (0, 1, 19, 20) emit no exit

`read` keeps the events (the main proof's `readBodyEvents`). The writes reach `Exit.fatal` only through a
SIGPIPE (a socket whose peer or own write side is shut, a pipe without readers), which keeps the
events from a kernel with `Files.DeliveryReady` (`signal_ev`, `EvPipe.pass`). That fact is carried by
`MaskSteps.ReadyRows`, whose main-proof walks (`MaskSteps.Safe.*`, `MasksReplyIO.lean`) keep it along the
way: `EvR` pairs it with `NoExits`. The site facts are those of `MaskSteps.IO.transfer_rows`:
`MaskSteps.ReadyRows`, `OnlyVsockSockets` and `CallerTargets`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open Contracts.Reply.HandlerEvents
open Files.WriteActions (KernelKeeps)

/-- `op` keeps `MaskSteps.ReadyRows` and appends no exit. -/
def EvR {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, MaskSteps.ReadyRows ctx.kernel → op.run ctx = .ok (v,last) → NoExits ctx.events →
    MaskSteps.ReadyRows last.kernel ∧ NoExits last.events

namespace EvR

theorem of {α : Type} {op : SysM α} (mask : MaskSteps.Safe op) (ev : EvSafe op) : EvR op :=
  fun h ran old => ⟨mask h ran, ev ran old⟩

theorem keep {α : Type} {op : SysM α} (mask : MaskSteps.Safe op) (k : KeepsEvents op) : EvR op :=
  of mask (EvSafe.keeps k)

theorem seq {α β : Type} {x : SysM α} {f : α → SysM β} (one : EvR x) (two : ∀ v, EvR (f v)) :
    EvR (x >>= f) := by
  intro ctx v last h ran old
  obtain ⟨a,mid,first,rest⟩ := run_bind_ok ran
  obtain ⟨h',old'⟩ := one h first old
  exact two a h' rest old'

theorem ret {α : Type} (x : α) : EvR (pure x : SysM α) := of (KernelKeeps.ret x) (EvSafe.ret x)

theorem stop {α : Type} (e : Stop) : EvR (throw e : SysM α) := of (KernelKeeps.stop e) (EvSafe.stop e)

theorem branch (c : Prop) [Decidable c] {α : Type} {yes no : SysM α} (left : EvR yes) (right : EvR no) :
    EvR (if c then yes else no) := by
  split <;> assumption

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, EvR (f x a)) : EvR (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, EvR (f i a)) : EvR (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem signal (target : Tid) (receiver : Task) :
    EvR (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro ctx v last h ran old
  refine ⟨MaskSteps.Safe.signal target receiver h ran, ?_⟩
  rw [signal_ev target receiver h.2 ran]
  exact old

theorem pass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) :
    EvR ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  intro ctx v last h ran old
  refine ⟨MaskSteps.Safe.writePass file opened id buffers count written first h ran, ?_⟩
  rw [EvPipe.pass file opened id buffers count written first h.2 ran]
  exact old

theorem current : EvR getCurrent := keep MaskSteps.Safe.current (by repeat' keep_walk)

theorem task : EvR getCurrentTask := keep (MaskSteps.Safe.read Walk.Reads.task) (by repeat' keep_walk)

theorem getState : EvR (get : SysM Context) := keep (MaskSteps.Safe.read Walk.Reads.getState) keepGet

theorem answer : EvR readAnswer := keep (MaskSteps.Safe.read Walk.Reads.answer) keepAnswer

theorem errors (es : List Errno) : EvR (readErrorAnswer? es) :=
  keep (MaskSteps.Safe.read (Reads.errors _)) (by repeat' keep_walk)

theorem held (file : OpenFileId) :
    EvR ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) :=
  keep (MaskSteps.Safe.socketHeld file) (Contracts.Reply.TransferEvents.vsockHeld file)

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    EvR ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  keep (MaskSteps.Safe.setVsock id st)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.TransferEvents
      ProvableZdr.Gate.Contracts.Reply.TransferEvents.vsockSet) id st)

theorem wait (it : SocketTransfer) (w : VsockWait) :
    EvR ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) :=
  keep (MaskSteps.Safe.socketWait it w)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.TransferEvents
      ProvableZdr.Gate.Contracts.Reply.TransferEvents.vsockWait) it w)

theorem emit (id : SocketId) (out : Socket.NetworkOutput) : EvR (Network.emit id out) :=
  of (by rintro _ _ _ h ⟨⟩; exact h) (EvSafe.inetEmit id out)

theorem gather (buffers : List UserBuffer) (n : Nat) : EvR (Message.gather buffers n) := by
  refine keep ?_ ?_
  · have dropped {α : Type} {op : SysM α} (safe : MaskSteps.Safe op) : MaskSteps.Safe (discard op) := by
      show MaskSteps.Safe (op >>= fun _ => pure PUnit.unit); repeat' first | exact safe | mask_walk
    have peek (m) : MaskSteps.Safe (peekAnswers m) := by unfold peekAnswers; repeat' mask_walk
    unfold Message.gather
    repeat' first
      | with_reducible apply MaskSteps.Safe.readBuffers
      | with_reducible apply MaskSteps.Safe.read (Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | mask_walk
  · have peek (m) : KeepsEvents (peekAnswers m) := by unfold peekAnswers; repeat' keep_walk
    unfold Message.gather
    repeat' first
      | with_reducible apply EvPipe.read
      | with_reducible exact peek _
      | with_reducible apply Contracts.Reply.TransferEvents.keepDiscard
      | keep_walk

theorem importIovecs (v : BitVec 64) (c : Nat) : EvR (importUserIovecs v c) :=
  keep (MaskSteps.Safe.read (Reads.importIovecs v c)) (EvRegular.importIovecs v c)

end EvR

/-- The structural steps of an `EvR` walk. -/
local macro "evr_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact EvR.current
  | with_reducible exact EvR.task
  | with_reducible exact EvR.getState
  | with_reducible exact EvR.answer
  | with_reducible apply EvR.errors
  | with_reducible apply EvR.held
  | with_reducible apply EvR.setVsock
  | with_reducible apply EvR.wait
  | with_reducible apply EvR.emit
  | with_reducible apply EvR.gather
  | with_reducible apply EvR.importIovecs
  | with_reducible apply EvR.signal
  | with_reducible apply EvR.pass
  | with_reducible apply EvR.ret
  | with_reducible apply EvR.stop
  | with_reducible apply EvR.branch
  | with_reducible refine EvR.seq ?_ (fun _ => ?_)
  | with_reducible refine EvR.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine EvR.range _ _ _ (fun _ _ => ?_)
  | split)

namespace EvIO

private theorem broken (n : Nat) (flags : BitVec 32) : EvR (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' evr_walk

private theorem firstSend (it : SocketTransfer) : EvR (Vsock.send it) := by
  unfold Vsock.send
  repeat' first | with_reducible apply broken | evr_walk

private theorem firstPipe (f opened id addr count) : EvR (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' evr_walk

private theorem pipeVector (f opened id addr count) : EvR (Pipe.vector f opened id addr count true) := by
  unfold Pipe.vector
  simp only [ite_true]
  repeat' evr_walk

private theorem pipeReadVector (f opened id addr count) :
    KeepsEvents (Pipe.vector f opened id addr count false) := by
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ite_false]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply EvRegular.importIovecs
    | with_reducible apply (privconst% ProvableZdr.Gate.Contracts.Reply.TransferEvents
        ProvableZdr.Gate.Contracts.Reply.TransferEvents.pipeReadPass)
    | (run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf)))))
    | keep_walk

private theorem socketReceive (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel)
    (ran : (Transfer.receive it addressed).run c = .ok (out,l)) : l.events = c.events :=
  (privconst% ProvableZdr.Gate.Contracts.Reply.ReadEvents ProvableZdr.Gate.Contracts.Reply.socketReadEvents)
    it addressed sockets ran

private theorem socketSend (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : MaskSteps.ReadyRows c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out,l)) (old : NoExits c.events) : NoExits l.events := by
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : EvR _ from (act m tail old).2
  repeat' first | with_reducible apply firstSend | evr_walk

private theorem socketVector (f flags addr count writing) {c last : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : MaskSteps.ReadyRows c.kernel)
    (ran : (Transfer.vector f flags addr count writing).run c = .ok (out,last)) (old : NoExits c.events) :
    NoExits last.events := by
  unfold Transfer.vector at ran
  obtain ⟨i,mid,look,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ look
  have events := EvRegular.importIovecs _ _ look
  have ms : MaskSteps.ReadyRows mid.kernel := same ▸ m
  have ss : OnlyVsockSockets mid.kernel := same ▸ sockets
  have os : NoExits mid.events := events ▸ old
  cases i with
  | failed | empty => cases tail; exact os
  | imported iovecs =>
    dsimp only at tail
    try simp only [pure_bind] at tail
    split at tail
    · exact socketSend _ _ ss ms tail os
    · rw [socketReceive _ _ ss tail]; exact os

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : KeepsEvents (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact keepPure _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : KeepsEvents (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact keepPure _

/-- Close a `KeepsEvents` goal on a run. -/
private theorem byKeeps {α : Type} {op : SysM α} {ctx last : Context} {v} (ran : op.run ctx = .ok (v,last))
    (old : NoExits ctx.events) (keeps : KeepsEvents op) : NoExits last.events := by
  rw [keeps ran]; exact old

private theorem writeTarget {k : KernelData} {table : FileTable}
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : MaskSteps.ReadyRows ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out,last))
    (old : NoExits ctx.events) : NoExits last.events := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact byKeeps ran old (EvRegular.write d space buf count)
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact (firstPipe _ _ _ _ _ m ran old).2
    | exact socketSend _ _ sockets m ran old
    | (cases ran; done)
    | skip
  · refine byKeeps ran old ?_
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | keep_walk

private theorem readvTarget {k : KernelData} {table : FileTable}
    (d : DescriptorContext k table) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : MaskSteps.ReadyRows ctx.kernel)
    (ran : (FileOperations.readv d space buf count).run ctx = .ok (out,last))
    (old : NoExits ctx.events) : NoExits last.events := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact byKeeps ran old (keepMap _ (EvRegular.readv d space buf count))
    | exact byKeeps ran old (pipeReadVector _ _ _ _ _)
    | exact socketVector _ _ _ _ _ sockets m ran old
    | (cases ran; done)
    | skip
  · refine byKeeps ran old ?_
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply EvRegular.importIovecs
      | keep_walk

private theorem writevTarget {k : KernelData} {table : FileTable}
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : MaskSteps.ReadyRows ctx.kernel)
    (ran : (FileOperations.writev d space buf count access).run ctx = .ok (out,last))
    (old : NoExits ctx.events) : NoExits last.events := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact byKeeps ran old (keepMap _ (EvRegular.writev d space buf count))
    | exact (plain.1 _ (by assumption)).elim
    | exact (pipeVector _ _ _ _ _ m ran old).2
    | exact socketVector _ _ _ _ _ sockets m ran old
    | (cases ran; done)
    | skip
  · refine byKeeps ran old ?_
    unfold DriverFile.transferGap
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply EvRegular.importIovecs
      | keep_walk

/-- The kernel facts the transfer calls need. -/
abbrev Inputs (k : KernelData) := MaskSteps.ReadyRows k ∧ OnlyVsockSockets k ∧ CallerTargets k

theorem Inputs.grow {k : KernelData} (h : Inputs k) (id addr count perm kind) :
    Inputs (StackGrowth.grow k id addr count perm kind) := by
  have q := Quiet.grow k id addr count perm kind
  refine ⟨⟨h.1.1.tables q.tasks q.processes,(Handled.of_quiet q).ready h.1.2⟩,?_,h.2.2.grow id addr count perm kind⟩
  unfold StackGrowth.grow
  split <;> exact h.2.1

/-- The descriptor lookup at the front of a transfer call keeps the kernel and the events. -/
private theorem frontEv {ctx last : Context} {out : Outcome} {fd : Nat}
    {tail : (table : FileTable) → AddressSpace →
      Option (LinuxUser.Syscalls.Files.DescriptorContext ctx.kernel table) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      LinuxUser.Syscalls.Files.descriptorContext? ctx.kernel table fd >>= fun d =>
        tail table space d).run ctx = .ok (out, last)) :
    ∃ table space d mid, ctx.kernel.currentFileTable? = some table ∧ mid.kernel = ctx.kernel ∧
      mid.events = ctx.events ∧ (tail table space d).run mid = .ok (out, last) := by
  have descKeeps (k t n) : KeepsEvents (LinuxUser.Syscalls.Files.descriptorContext? k t n) := by
    repeat' keep_walk
  obtain ⟨table, c1, tableRan, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, ran⟩ := run_bind_ok ran
  obtain ⟨d, c3, dRan, ran⟩ := run_bind_ok ran
  exact ⟨table, space, d, c3, found, (Reads.descriptor _ _ _ dRan).trans (Reads.space spaceRan),
    (descKeeps _ _ _ dRan).trans (keepSpace spaceRan), ran⟩

local macro "check_keeps" : tactic => `(tactic| repeat' first
  | (unfold LinuxUser.Syscalls.Files.transferSupport)
  | keep_walk)

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out,last)) (old : NoExits ctx.events) : NoExits last.events := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, events, tail⟩ := frontEv tail
  have prior : Inputs mid.kernel := same ▸ h
  have po : NoExits mid.events := events ▸ old
  cases d with
  | none => cases tail; exact po
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have keeps : KeepsEvents (checkWrite "write" d (args.buffer.toNat) (args.count.toNat)) := by
      unfold checkWrite; check_keeps
    have p : Inputs c1.kernel := same' ▸ prior
    have pe : NoExits c1.events := (keeps check) ▸ po
    cases checked <;> dsimp only at r
    · cases r; exact pe
    · exact writeTarget d plain space _ _ _ p.2.1 p.1 r pe

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) (old : NoExits ctx.events) : NoExits last.events := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, events, tail⟩ := frontEv tail
  have prior : Inputs mid.kernel := same ▸ h
  have po : NoExits mid.events := events ▸ old
  cases d with
  | none => cases tail; exact po
  | some d =>
    dsimp only at tail
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedReadVector _ _ check
    have keeps : KeepsEvents (checkReadVector "readv" d) := by
      unfold checkReadVector; check_keeps
    have p : Inputs c1.kernel := same' ▸ prior
    have pe : NoExits c1.events := (keeps check) ▸ po
    cases checked <;> dsimp only at r
    · cases r; exact pe
    · exact readvTarget d space _ _ p.2.1 p.1 r pe

private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) (old : NoExits ctx.events) : NoExits last.events := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, events, tail⟩ := frontEv tail
  have prior : Inputs mid.kernel := same ▸ h
  have po : NoExits mid.events := events ▸ old
  cases d with
  | none => cases tail; exact po
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWriteVector _ _ check
    have keeps : KeepsEvents (checkWriteVector "writev" d) := by
      unfold checkWriteVector; check_keeps
    have p : Inputs c1.kernel := same' ▸ prior
    have pe : NoExits c1.events := (keeps check) ▸ po
    cases checked <;> dsimp only at r
    · cases r; exact pe
    · exact writevTarget d plain space _ _ _ p.2.1 p.1 r pe

end EvIO

open EvIO in
/-- `read`, `write`, `readv` and `writev` emit no exit, from a kernel with the transfer site facts. -/
theorem io_ev {k : KernelData} {nr raw answers cpu r} (ready : MaskSteps.ReadyRows k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k) (member : nr.toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : NoExits r.events := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c l : Context} {out}, Inputs c.kernel → (op raw).run c = .ok (out,l) →
        NoExits c.events → NoExits l.events)
      (run_ : Syscalls.execute k n raw answers cpu = .ok r) : NoExits r.events := by
    obtain ⟨last, body', events⟩ := Cleanup.OpenEvents.dispatch_outcome_events which run_
    rw [events]
    exact EvSafe.growingAt Inputs (fun _ a b c d e h => h.grow a b c d e) body
      ⟨ready,sockets,targets⟩ body' NoExits.nil
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq
  · rw [show nr = 0 from BitVec.eq_of_toNat_eq eq] at ran
    refine run (fun a => Read.execute (.decode a)) 0 rfl ?_ ran
    intro c l out h took old
    rw [(privconst% ProvableZdr.Gate.Contracts.Reply.ReadEvents ProvableZdr.Gate.Contracts.Reply.readBodyEvents)
      _ h.2.1 h.2.2 took]
    exact old
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Write.execute (.decode a)) 1 rfl (writeBody _) ran
  · rw [show nr = 19 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Readv.execute (.decode a)) 19 rfl (readvBody _) ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Writev.execute (.decode a)) 20 rfl (writevBody _) ran

end ProvableZdr.Gate.Proof.KfSigkill
