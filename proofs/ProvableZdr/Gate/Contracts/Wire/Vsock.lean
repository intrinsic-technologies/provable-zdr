import LinuxUser.Syscalls.Socket.Vsock
import ProvableZdr.Gate.Proof.Wire

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls
open LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message

/-- `Vsock.held`, which is private to LinuxUser. AF_VSOCK is the only protocol of the
socket table, so the match cannot fail. -/
def vsockHeld (file : OpenFileId) : SysM (SocketId × LinuxUser.Socket × VsockState) := do
  let (id, sock) ← heldSocket file
  let .vsock st := sock.protocolState
  return (id, sock, st)

structure Connected (ctx : Context) (iter : SocketTransfer) (id : SocketId)
    (sock : LinuxUser.Socket) (peer : VsockAddress) (q : VsockStream) : Prop where
  file : ∃ f, ctx.kernel.openFiles.openFiles.get? iter.file = some f ∧ f.target = .socket id
  socket : ctx.kernel.socket? id = some sock
  connection : sock.protocolState = .vsock (.connected peer q)

theorem Connected.held {ctx iter id sock peer q} (c : Connected ctx iter id sock peer q) :
    (vsockHeld iter.file).run ctx = .ok ((id, sock, .connected peer q), ctx) := by
  obtain ⟨f, fd, target⟩ := c.file
  simp only [vsockHeld, heldSocket, StateT.run_bind, StateT.run_get, pure_bind,
    fd, target, OpenTarget.testSocket, c.socket, StateT.run_pure, c.connection]
  rfl

theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- All supported outbound encodings fit in one transport packet when credit
permits. A wake after a credit stall may still transfer a stricter prefix. -/
theorem packet_bound (f : ProvableZdr.Spec.Gate.Frame) (max : f.body.size ≤ 13881) :
    f.encode.size ≤ vsockMaxPacket := by
  rw [ProvableZdr.Gate.Proof.wire_size]
  unfold vsockMaxPacket
  omega

end ProvableZdr.Gate.Contracts.Wire
