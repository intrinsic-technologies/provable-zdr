import ProvableZdr.Gate.Contracts.Wire.SendRetryShutdown
import ProvableZdr.Gate.Contracts.Wire.WriteLivePost

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open LinuxUser.Syscalls.Socket.Message

/-- At shutdown the pinned send takes the broken-pipe branch (pid1 drops
SIGPIPE), consuming no answer and leaving the socket table unchanged. -/
theorem first_send_shutdown {ctx iter id sock peer q} (conn : Connected ctx iter id sock peer q)
    (current : ctx.kernel.current = some pid1) (facts : Pid1ProcessFacts ctx.kernel)
    (quiet : Cleanup.Pid1SignalsQuiet ctx.kernel) (actions : Proof.Files.defaultActions ctx.kernel)
    (closed : (sock.shutdown.write || q.peerReadShut) = true) (initial : iter.completed = 0) :
    ∃ (err : Errno) (sockets : SocketTable), (Vsock.send iter).run ctx =
      .ok (.returns err.result,{ctx with kernel := {ctx.kernel with sockets := sockets}}) := by
  have broken := pid1_broken_pipe iter.flags current facts quiet actions
  refine ⟨Errno.EPIPE,ctx.kernel.sockets,?_⟩
  unfold Vsock.send
  change (vsockHeld iter.file >>= _).run ctx = _
  rw [StateT.run_bind,conn.held,ok_bind]
  simp only [closed,ite_true,initial]
  exact broken

end ProvableZdr.Gate.Contracts.Wire
