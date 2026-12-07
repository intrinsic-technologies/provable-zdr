import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.VsockSend
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.SocketWrite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

/-- lean-x86: `SocketTransfer` has no `messageCall` (main has no `sendmsg`), and
`Socket.Transfer.send` takes the transfer and whether the caller gave a destination (an addressed
send is a gap), with no policy-error answer first. -/
theorem transferSend {c last : Context} {out f id} (it : SocketTransfer) {addressed : Bool}
    (vs : OnlyVsockSockets c.kernel) (file : c.kernel.openFiles.openFiles.get? it.file = some f)
    (target : f.target = .socket id) (run : (Socket.Transfer.send it addressed).run c = .ok (out,last))
    (alive : out ≠ .exits) :
    VsockFrame id c.kernel last.kernel := by
  unfold Socket.Transfer.send at run
  obtain ⟨⟨watched,sock⟩,mid,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol vs held
  dsimp only at tail
  try simp only [kind] at tail
  split at tail <;> first | contradiction | exact send it file target tail alive

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.VsockFrame
