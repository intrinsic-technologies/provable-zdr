import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentVsock

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

variable {base : KernelData}
local notation "Acts" => ParentAction (ParentState base)

private theorem withSocket {α : Type} (file : OpenFileId) (f : SocketId × LinuxUser.Socket → SysM α)
    (good : ∀ id sock st, sock.protocolState = .vsock st → Acts (f (id,sock))) :
    Acts (heldSocket file >>= f) := by
  have read : Acts (heldSocket file) := by
    unfold heldSocket
    repeat' first | (apply ParentAction.stop; intro _ _ _ _; nofun) | parent_buffer
  constructor
  · intro c last out held ran
    obtain ⟨⟨id,sock⟩,mid,lookup,rest⟩ := run_bind_ok ran
    obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol held.sockets lookup
    exact (good id sock st kind).ok held rest
  · intro c id start n rem held fail
    rcases KWalk.run_bind_error fail with first | ⟨⟨fd,sock⟩,mid,lookup,rest⟩
    · exact read.grew held first
    obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol held.sockets lookup
    exact (good fd sock st kind).grew held rest

/-- The VSOCK-only receive (lean-x86): `addressed` when the caller asks for the source. -/
theorem transfer_receive (it : SocketTransfer) (addressed : Bool) : Acts (Transfer.receive it addressed) := by
  unfold Transfer.receive
  apply withSocket
  intro id sock st kind
  dsimp only
  try rw [kind]
  try dsimp only
  repeat' first | with_reducible apply socketReceive | with_reducible apply ParentAction.branch | parent_buffer

/-- The VSOCK-only send (lean-x86): `addressed` when the caller gives a destination. -/
theorem transfer_send (it : SocketTransfer) (addressed : Bool) : Acts (Transfer.send it addressed) := by
  unfold Transfer.send
  apply withSocket
  intro id sock st kind
  dsimp only
  try rw [kind]
  try dsimp only
  repeat' first | with_reducible apply socketSend | with_reducible apply ParentAction.branch | parent_buffer

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentState
