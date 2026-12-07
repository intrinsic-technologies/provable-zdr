import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeer
import ProvableZdr.Gate.Proof.Machine.ParentSocketRead
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitTables
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KillFrame

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer
open LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open Files.WriteActions

/-- Every connected socket that survives the transfer retains its remote address. -/
def Keeps (op : SysM Outcome) : Prop :=
  ∀ {c l : Context} {v}, Files.DeliveryReady c.kernel → OnlyVsockSockets c.kernel →
    op.run c = .ok (v,l) → ConnectedSurvivors c.kernel l.kernel

private abbrev Tracks (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) {α : Type} (op : SysM α) :=
  KernelKeeps (fun k => Files.DeliveryReady k ∧ ReadParts.PeerAt k id peer) op

private theorem keeps_of_tracks {op : SysM Outcome} (allRows : ∀ id peer, Tracks id peer op) :
    Keeps op := fun ready _ ran id peer prior _ => (allRows id peer ⟨ready, prior⟩ ran).2

section
variable {watched : SocketId} {remote : LinuxUser.Socket.VsockAddress}
local notation "Track" => Tracks watched remote

private theorem readOnly {α : Type} {op : SysM α} (r : Walk.Reads op) : Track op :=
  fun old ran => r ran ▸ old

local macro "transfer_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine Sub.CatalogFrames.keeps_forIn _ _ (fun _ _ => ?_)
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem dropped {α : Type} {op : SysM α} (t : Track op) : Track (discard op) := by
  intro c l v old ran
  obtain ⟨_, _, first, rest⟩ := Contracts.Attempt.run_bind_ok
    (show (op >>= fun _ => pure PUnit.unit).run c = _ from ran)
  cases rest
  exact t old first

private theorem gather (bs n) : Track (Message.gather bs n) := by
  have buffers (fault) : Track (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
    unfold LinuxUser.Syscalls.Files.readBuffers
    repeat' first
      | with_reducible exact readOnly Walk.Reads.space
      | with_reducible apply KernelKeeps.access
      | transfer_step
  have peek (m) : Track (peekAnswers m) := by unfold peekAnswers; repeat' transfer_step
  unfold Message.gather
  repeat' first
    | with_reducible exact buffers _
    | with_reducible exact peek _
    | with_reducible apply dropped
    | with_reducible apply KernelKeeps.succeeds
    | transfer_step

/-- The scatter copies each buffer with `writeUserBytesEnd`, a store into user memory. -/
private theorem scatter (bs bytes n) : Track (LinuxUser.Syscalls.Files.scatterWithCount bs bytes n) := by
  have copied {k u : KernelData} (old : Files.DeliveryReady k ∧ ReadParts.PeerAt k watched remote)
      (edits : KernelFrame.StoreEdits k u) : Files.DeliveryReady u ∧ ReadParts.PeerAt u watched remote := by
    have frame := Procs.MemoryFrame.of_stores edits
    cases frame
    exact ⟨⟨old.1.root, old.1.init, old.1.actions⟩, old.2⟩
  have inspect {β : Type} {f : Context → SysM β}
      (rest : ∀ c : Context, Files.DeliveryReady c.kernel ∧ ReadParts.PeerAt c.kernel watched remote →
        Track (f c)) : Track (get >>= f) :=
    fun {c _ _} h ran => rest c h h (Transfers.run_get_bind ran)
  have short (p q) : Track (checkShortCopyFault p q) := by
    unfold checkShortCopyFault; repeat' transfer_step
  have ended (a xs m full) : Track (writeUserBytesEnd a xs m full) := by
    unfold writeUserBytesEnd
    repeat' first
      | (with_reducible apply inspect; intro c0 old0)
      | (rintro _ _ _ _ ⟨⟩; exact copied old0 (.copy ‹_›))
      | with_reducible apply short
      | with_reducible exact readOnly Walk.Reads.space
      | with_reducible apply KernelKeeps.access
      | transfer_step
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible apply ended | transfer_step

private theorem waitFor (it : SocketTransfer) (w : VsockWait) :
    Track ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  have blockWait (reason : Wait) : Track (block reason) := by
    intro c l v old ran
    obtain ⟨_, _, _, _, _, _, _, eq⟩ := Contracts.Attempt.block_run_frame ran
    exact ⟨(Walk.blocking reason ran).ready old.1, eq ▸ old.2⟩
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply blockWait | transfer_step

/-- A one-row edit can inspect whether it touched the socket whose peer is being tracked. -/
private theorem edit {k : KernelData} (id : SocketId) (f : LinuxUser.Socket → LinuxUser.Socket)
    (same : ∀ s q, id = watched → s.protocolState = .vsock (.connected remote q) →
      ∃ q', (f s).protocolState = .vsock (.connected remote q'))
    (prior : ReadParts.PeerAt k watched remote) : ReadParts.PeerAt (k.modifySocket id f) watched remote := by
  obtain ⟨s, q, row, state⟩ := prior
  have lookup := (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel
    ProvableZdr.Gate.Proof.ReadParts.socket?_modifySocket) k id watched f
  by_cases hit : id = watched
  · obtain ⟨q', state'⟩ := same s q hit state
    exact ⟨f s, q', by simpa only [hit, ite_true, row, Option.map_some] using lookup, state'⟩
  · exact ⟨s, q, by simpa only [hit, ite_false, row] using lookup, state⟩

private theorem setConnected (id : SocketId) (peer : LinuxUser.Socket.VsockAddress)
    (q : LinuxUser.Socket.VsockStream) (agrees : id = watched → peer = remote) :
    Track ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState)
      id (.connected peer q)) := by
  rintro c _ _ old ⟨⟩
  refine ⟨⟨old.1.root, old.1.init, old.1.actions⟩, ?_⟩
  exact edit id (fun s => {s with protocolState := .vsock (.connected peer q)})
    (fun _ _ hit _ => ⟨q, by rw [agrees hit]⟩) old.2

/-- The held descriptor supplies the remote used by every subsequent queue update. -/
private theorem afterHeld {α : Type} {file : OpenFileId}
    {f : SocketId × LinuxUser.Socket × LinuxUser.Socket.VsockState → SysM α}
    (tail : ∀ id sock st, (∀ p q, st = .connected p q → id = watched → p = remote) →
      Track (f (id, sock, st))) : Track (Contracts.Wire.vsockHeld file >>= f) := by
  intro c l v old ran
  obtain ⟨⟨id, sock, st⟩, mid, got, rest⟩ := Contracts.Attempt.run_bind_ok ran
  obtain ⟨rfl, _, row, proto⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentSocketRead
    ProvableZdr.Gate.Proof.vsockHeld_lookup) got
  apply tail id sock st _ old rest
  rintro p q rfl rfl
  obtain ⟨s, q', found, state⟩ := old.2
  cases Option.some.inj (row.symm.trans found)
  exact (LinuxUser.Socket.VsockState.connected.inj
    (LinuxUser.Socket.ProtocolState.vsock.inj (proto.symm.trans state))).1

private theorem signal (tid : Tid) (task : Task) :
    Track (Tkill.send tid task Signal.SIGPIPE Signal.SI_USER) := by
  intro c l v old ran
  refine ⟨((Walk.Ends.signal old.1 tid task _ _ (.refl _) ran).1).ready old.1, ?_⟩
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := Contracts.Attempt.run_bind_ok ran
  have eq := io_prepare_kernel (Or.inl rfl) tid task Signal.SI_USER c mid delivery prep
  have row : ReadParts.PeerAt mid.kernel watched remote := eq ▸ old.2
  cases delivery with
  | dropped result => cases tail; exact row
  | queued info =>
    obtain ⟨_, next, queued, done_⟩ := Contracts.Attempt.run_bind_ok tail
    cases done_; cases queued; exact row
  | fatal =>
    obtain ⟨caller, next, got, body⟩ := Contracts.Attempt.run_bind_ok tail
    obtain ⟨rfl, _⟩ := run_getCurrentTask got
    obtain ⟨init, found, group⟩ := Option.map_eq_some_iff.mp old.1.init
    have frame := Files.fatal_with_init (pid := caller.process) (eq ▸ old.1.root)
      (eq ▸ ⟨init, found, group⟩) body
    simpa only [ReadParts.PeerAt, KernelData.socket?, frame.sockets] using row

private theorem broken (n flags) : Track (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact KernelKeeps.current | transfer_step

private theorem sendRow (it : SocketTransfer) : Track (Vsock.send it) := by
  have emit (id out) : Track (Network.emit id out) := by rintro _ _ _ old ⟨⟩; exact old
  unfold Vsock.send
  apply afterHeld
  intro id sock st agrees
  cases st <;> dsimp only
  repeat' first
    | with_reducible apply setConnected _ _ _ (agrees _ _ rfl)
    | with_reducible apply broken
    | with_reducible apply waitFor
    | with_reducible apply readOnly (Walk.Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | rw [Std.Legacy.Range.forIn_eq_forIn_range']
    | transfer_step

private theorem receiveRow (it : SocketTransfer) (resuming : Bool) : Track (Vsock.receive it resuming) := by
  have count : Track readCount := by unfold readCount; repeat' transfer_step
  unfold Vsock.receive
  apply afterHeld
  intro id sock st agrees
  cases st <;> dsimp only
  repeat' first
    | with_reducible apply setConnected _ _ _ (agrees _ _ rfl)
    | with_reducible apply waitFor
    | with_reducible exact count
    | with_reducible apply scatter
    | transfer_step

private theorem resumeRow (it : SocketTransfer) (sending interrupt : Bool) :
    Track (Vsock.resumeTransfer it sending interrupt) := by
  have held : Track (Contracts.Wire.vsockHeld it.file) := by
    rintro c l ⟨id, sock, st⟩ old ran
    obtain ⟨rfl, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentSocketRead
      ProvableZdr.Gate.Proof.vsockHeld_lookup) ran
    exact old
  unfold Vsock.resumeTransfer
  repeat' first
    | with_reducible apply sendRow
    | with_reducible apply receiveRow
    | exact held
    | transfer_step

end

theorem resumeTransfer (it : SocketTransfer) (sending interrupt : Bool) :
    Keeps (Vsock.resumeTransfer it sending interrupt) :=
  keeps_of_tracks fun _ _ => resumeRow it sending interrupt

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer
