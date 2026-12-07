import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockReceive
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.SocketWrite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

/-- lean-x86: `SocketTransfer` has no `messageCall` (main has no `recvmsg`), and
`Socket.Transfer.receive` takes the transfer and whether the caller asked for the source address
(an addressed receive is a gap), with no policy-error answer first. -/
theorem transferReceive {c last : Context} {out f id} (it : SocketTransfer) {addressed : Bool}
    (vs : OnlyVsockSockets c.kernel) (file : c.kernel.openFiles.openFiles.get? it.file = some f)
    (target : f.target = .socket id) (run : (Socket.Transfer.receive it addressed).run c = .ok (out,last)) :
    VsockFrame id c.kernel last.kernel := by
  unfold Socket.Transfer.receive at run
  obtain ⟨⟨watched,sock⟩,mid,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol vs held
  dsimp only at tail
  try simp only [kind] at tail
  split at tail <;> first | contradiction | exact receive it false file target tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
