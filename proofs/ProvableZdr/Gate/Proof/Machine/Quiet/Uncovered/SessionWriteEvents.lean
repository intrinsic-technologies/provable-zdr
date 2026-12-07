import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvIO

/-! # `write` (1) emits no VSOCK close

Copy of the `write` half of `KfSigkill/EvIO.lean` (`EvR`, `writeTarget`, `writeBody`, `io_ev`)
with `NoCloses` in place of `NoExits`. The handler's only emitted events are the stream packets of
`Vsock.send` (`Network.emit id (.stream bytes)`); a SIGPIPE (`KfSigkill.signal_ev`,
`KfSigkill.EvPipe.pass`) and a SIGXFSZ (`KfSigkill.EvRegular.write`) keep the events from a kernel
with `Files.DeliveryReady`, which `MaskSteps.ReadyRows` carries along the walk. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket
open Contracts.Reply.HandlerEvents
open Files.WriteActions (KernelKeeps)

/-- No VSOCK close among the events. -/
def NoCloses (es : List Event) : Prop := ∀ id, Event.socketOutput id .vsockClose ∉ es

namespace NoCloses

theorem nil : NoCloses [] := fun _ => List.not_mem_nil

theorem stream {es : List Event} (old : NoCloses es) (id : SocketId) (bytes) :
    NoCloses (es ++ [.socketOutput id (.stream bytes)]) := by
  intro other mem
  rcases List.mem_append.mp mem with l | r
  · exact old other l
  · simp at r

theorem observed {es : List Event} (none : NoCloses es) (id : Nat) :
    SocketOp.close id ∉ es.filterMap installed.vsock.output := by
  intro seen
  obtain ⟨ev,member,emitted⟩ := List.mem_filterMap.mp seen
  cases ev <;> try contradiction
  rename_i sock output
  cases output <;> first | exact none _ member | simp [installed,vsockAPI] at emitted

end NoCloses

/-- `op` keeps `MaskSteps.ReadyRows` and appends no VSOCK close (a copy of `KfSigkill.EvR`). -/
def EvC {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, MaskSteps.ReadyRows ctx.kernel → op.run ctx = .ok (v,last) → NoCloses ctx.events →
    MaskSteps.ReadyRows last.kernel ∧ NoCloses last.events

namespace EvC

theorem keep {α : Type} {op : SysM α} (mask : MaskSteps.Safe op) (k : KeepsEvents op) : EvC op :=
  fun h ran old => ⟨mask h ran, (k ran) ▸ old⟩

theorem seq {α β : Type} {x : SysM α} {f : α → SysM β} (one : EvC x) (two : ∀ v, EvC (f v)) :
    EvC (x >>= f) := by
  intro ctx v last h ran old
  obtain ⟨a,mid,first,rest⟩ := run_bind_ok ran
  obtain ⟨h',old'⟩ := one h first old
  exact two a h' rest old'

theorem ret {α : Type} (x : α) : EvC (pure x : SysM α) := keep (KernelKeeps.ret x) (keepPure x)

theorem stop {α : Type} (e : Stop) : EvC (throw e : SysM α) := keep (KernelKeeps.stop e) (keepThrow e)

theorem branch (c : Prop) [Decidable c] {α : Type} {yes no : SysM α} (left : EvC yes) (right : EvC no) :
    EvC (if c then yes else no) := by
  split <;> assumption

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, EvC (f x a)) : EvC (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, EvC (f i a)) : EvC (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem signal (target : Tid) (receiver : Task) :
    EvC (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro ctx v last h ran old
  refine ⟨MaskSteps.Safe.signal target receiver h ran, ?_⟩
  rw [KfSigkill.signal_ev target receiver h.2 ran]
  exact old

theorem pass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) :
    EvC ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  intro ctx v last h ran old
  refine ⟨MaskSteps.Safe.writePass file opened id buffers count written first h ran, ?_⟩
  rw [KfSigkill.EvPipe.pass file opened id buffers count written first h.2 ran]
  exact old

theorem current : EvC getCurrent := keep MaskSteps.Safe.current (by repeat' keep_walk)

theorem task : EvC getCurrentTask := keep (MaskSteps.Safe.read Walk.Reads.task) (by repeat' keep_walk)

theorem getState : EvC (get : SysM Context) := keep (MaskSteps.Safe.read Walk.Reads.getState) keepGet

theorem answer : EvC readAnswer := keep (MaskSteps.Safe.read Walk.Reads.answer) keepAnswer

theorem errors (es : List Errno) : EvC (readErrorAnswer? es) :=
  keep (MaskSteps.Safe.read (Reads.errors _)) (by repeat' keep_walk)

theorem held (file : OpenFileId) :
    EvC ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) :=
  keep (MaskSteps.Safe.socketHeld file) (Contracts.Reply.TransferEvents.vsockHeld file)

theorem setVsock (id : SocketId) (st : LinuxUser.Socket.VsockState) :
    EvC ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  keep (MaskSteps.Safe.setVsock id st)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.TransferEvents
      ProvableZdr.Gate.Contracts.Reply.TransferEvents.vsockSet) id st)

theorem wait (it : SocketTransfer) (w : VsockWait) :
    EvC ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) :=
  keep (MaskSteps.Safe.socketWait it w)
    ((privconst% ProvableZdr.Gate.Contracts.Reply.TransferEvents
      ProvableZdr.Gate.Contracts.Reply.TransferEvents.vsockWait) it w)

/-- The one emitting step: a stream packet, never a close. -/
theorem emitStream (id : SocketId) (bytes) : EvC (Network.emit id (.stream bytes)) := by
  rintro ctx v last h ⟨⟩ old
  exact ⟨h, old.stream id bytes⟩

theorem gather (buffers : List UserBuffer) (n : Nat) : EvC (Message.gather buffers n) := by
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
      | with_reducible apply KfSigkill.EvPipe.read
      | with_reducible exact peek _
      | with_reducible apply Contracts.Reply.TransferEvents.keepDiscard
      | keep_walk

end EvC

/-- The structural steps of an `EvC` walk. -/
local macro "evc_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact EvC.current
  | with_reducible exact EvC.task
  | with_reducible exact EvC.getState
  | with_reducible exact EvC.answer
  | with_reducible apply EvC.errors
  | with_reducible apply EvC.held
  | with_reducible apply EvC.setVsock
  | with_reducible apply EvC.wait
  | with_reducible apply EvC.emitStream
  | with_reducible apply EvC.gather
  | with_reducible apply EvC.signal
  | with_reducible apply EvC.pass
  | with_reducible apply EvC.ret
  | with_reducible apply EvC.stop
  | with_reducible apply EvC.branch
  | with_reducible refine EvC.seq ?_ (fun _ => ?_)
  | with_reducible refine EvC.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine EvC.range _ _ _ (fun _ _ => ?_)
  | split)

namespace WriteEvents

private theorem broken (n : Nat) (flags : BitVec 32) : EvC (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' evc_walk

set_option maxHeartbeats 2000000 in
/-- `Vsock.send`, first or resumed. -/
theorem send (it : SocketTransfer) : EvC (Vsock.send it) := by
  unfold Vsock.send
  repeat' first | with_reducible apply broken | evc_walk

/-- A resumed send (`Vsock.resumeTransfer` with `sending`): an interrupt stops it, else it is
`Vsock.send`. -/
theorem resumeSend (it : SocketTransfer) (intr : Bool) : EvC (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  repeat' first | with_reducible apply send | evc_walk

private theorem firstPipe (f opened id addr count) : EvC (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' evc_walk

private theorem socketSend (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : MaskSteps.ReadyRows c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out,l)) (old : NoCloses c.events) : NoCloses l.events := by
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : EvC _ from (act m tail old).2
  repeat' first | with_reducible apply send | evc_walk

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : KeepsEvents (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact keepPure _

private theorem byKeeps {α : Type} {op : SysM α} {ctx last : Context} {v} (ran : op.run ctx = .ok (v,last))
    (old : NoCloses ctx.events) (keeps : KeepsEvents op) : NoCloses last.events := by
  rw [keeps ran]; exact old

private theorem writeTarget {k : KernelData} {table : FileTable}
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : MaskSteps.ReadyRows ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out,last))
    (old : NoCloses ctx.events) : NoCloses last.events := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact byKeeps ran old (KfSigkill.EvRegular.write d space buf count)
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

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out} (h : KfSigkill.EvIO.Inputs ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out,last)) (old : NoCloses ctx.events) : NoCloses last.events := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, events, tail⟩ := frontEv tail
  have prior : KfSigkill.EvIO.Inputs mid.kernel := same ▸ h
  have po : NoCloses mid.events := events ▸ old
  cases d with
  | none => cases tail; exact po
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have keeps : KeepsEvents (checkWrite "write" d (args.buffer.toNat) (args.count.toNat)) := by
      unfold checkWrite; check_keeps
    have p : KfSigkill.EvIO.Inputs c1.kernel := same' ▸ prior
    have pe : NoCloses c1.events := (keeps check) ▸ po
    cases checked <;> dsimp only at r
    · cases r; exact pe
    · exact writeTarget d plain space _ _ _ p.2.1 p.1 r pe

/-- Copy of `KfSigkill.EvSafe.growingAt` for `NoCloses`. -/
theorem growingAt {α : Type} {op : SysM α} (site : KernelData → Prop)
    (grow : ∀ k id start count perm kind, site k → site (StackGrowth.grow k id start count perm kind))
    (body : ∀ {ctx v last}, site ctx.kernel → op.run ctx = .ok (v,last) → NoCloses ctx.events → NoCloses last.events)
    {ctx v last} (start : site ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last))
    (old : NoCloses ctx.events) : NoCloses last.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize hf : ctx.answers.length + 1 = fuel at ran
  generalize hk : ctx.kernel = k at ran start
  generalize ha : ctx.answers = ans at ran
  clear hf hk ha
  induction fuel generalizing k ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> first | exact ih _ (grow _ _ _ _ _ _ start) _ ran | contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) (last := mid) start ok old
    · contradiction

end WriteEvents

open WriteEvents in
/-- `write` emits no VSOCK close, from a kernel with the transfer site facts. -/
theorem write_no_close {k raw answers cpu r} (ready : MaskSteps.ReadyRows k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : NoCloses r.events := by
  obtain ⟨last, body, events⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun a => growingStacks (Write.execute (.decode a))) rfl ran
  rw [events]
  exact growingAt KfSigkill.EvIO.Inputs (fun _ a b c d e h => h.grow a b c d e) (writeBody _)
    ⟨ready,sockets,targets⟩ body NoCloses.nil

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
