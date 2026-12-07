import LinuxUser.KernelState
import ProvableZdr.Gate.Proof.BootModel

/-! # `KernelData.socketForTarget?` (lean-x86)

lean-x86 (the minimal AF_VSOCK socket table) dropped
`KernelData.socketForTarget?`. The Spec now reads the peer of a socket description as
`let .socket id := f.target | none; s.external.socket? id`. The gate's frame proofs name the socket
of a file target through `socketForTarget?`, so this module restores it with its old definition,
and `peer_eq` gives the Spec's peer observer in the old form. -/

namespace LinuxUser.KernelData

/-- The socket object a file target names: a socket target's socket, no socket otherwise. -/
def socketForTarget? (s : KernelData) : OpenTarget → Option Socket
  | .socket id => s.socket? id
  | _ => none

end LinuxUser.KernelData

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser ProvableZdr.Gate.Proof

/-- The installed VSOCK peer observer, read through `socketForTarget?`. -/
theorem peer_eq (s : KernelState) (f : OpenFile) :
    installed.vsock.peer s f = (do
      let sock ← s.external.socketForTarget? f.target
      let .connected remote _ ← sock.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) := by
  change (do
      let .socket id := f.target | none
      let sock ← s.external.socket? id
      let .connected remote _ ← sock.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) = _
  generalize f.target = target
  cases target <;> rfl

end ProvableZdr.Gate.LinuxLemmas
