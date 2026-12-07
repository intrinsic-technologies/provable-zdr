import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerConnect
open LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket Files.WriteActions

variable {watched : SocketId} {remote : LinuxUser.Socket.VsockAddress}
local notation "Track" => KernelKeeps (fun k => Files.DeliveryReady k ∧ ReadParts.PeerAt k watched remote)

private theorem set (id : SocketId) (state : LinuxUser.Socket.VsockState)
    (same : id = watched → ∃ q, state = .connected remote q) :
    Track ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id state) := by
  rintro c _ _ old ⟨⟩
  refine ⟨⟨old.1.root, old.1.init, old.1.actions⟩, ?_⟩
  apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer.edit) id _ _ old.2
  intro s q hit _
  obtain ⟨q',eq⟩ := same hit
  exact ⟨q', congrArg LinuxUser.Socket.ProtocolState.vsock eq⟩

private theorem park (w : Wait) : Track (block w) := by
  intro c l out old ran
  have rdy := (Walk.blocking w ran).ready old.1
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  exact ⟨rdy,eq ▸ old.2⟩

private theorem connectRow (file : OpenFileId) (intr : Bool) : Track (Vsock.resumeConnect file intr) := by
  unfold Vsock.resumeConnect
  intro c l out old ran
  obtain ⟨⟨id, sock, st⟩, m, got, tail⟩ := Contracts.Attempt.run_bind_ok ran
  obtain ⟨rfl, _, found, protocol⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentSocketRead
    ProvableZdr.Gate.Proof.vsockHeld_lookup) got
  have atId : id = watched → ∃ q, st = .connected remote q := by
    rintro rfl
    obtain ⟨s, q, row, state⟩ := old.2
    cases Option.some.inj (found.symm.trans row)
    exact ⟨q, LinuxUser.Socket.ProtocolState.vsock.inj (protocol.symm.trans state)⟩
  apply (show Track _ from ?_) old tail
  clear old found protocol got ran tail
  cases st <;> dsimp only
  repeat' first
    | contradiction
    | (with_reducible apply set; intro hit; obtain ⟨q,eq⟩ := atId hit; first | contradiction | (refine ⟨_, ?_⟩; congr 1 <;> grind))
    | with_reducible apply park
    | with_reducible exact KernelKeeps.task
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.stop
    | with_reducible apply KernelKeeps.branch
    | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
    | (try dsimp only) <;> split
  all_goals
    apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
      ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer.setConnected)
    intro hit
    obtain ⟨q, eq⟩ := atId hit
    have address := (LinuxUser.Socket.VsockState.connected.inj eq).1
    simp_all only [LinuxUser.Socket.VsockState.connected.injEq, and_self, true_and]

/-- Resuming connect can unbind a failed attempt. If its held socket was already connected,
the reset branch updates its queue while preserving the remote address. -/
theorem connect (file : OpenFileId) (intr : Bool) : VsockTransfer.Keeps (Vsock.resumeConnect file intr) :=
  fun rdy _ ran id peer row _ => (connectRow (watched := id) (remote := peer) file intr ⟨rdy,row⟩ ran).2

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerConnect
