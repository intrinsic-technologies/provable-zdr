import ProvableZdr.Gate.Contracts.Wire.Queue
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls
open LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message

-- `Vsock.anyPort` (private): the port that names no destination.
expose_eqn LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.anyPort as anyPort_def

/-- The blocking write's continuation after consuming all currently available
credit. A signal, a nonblocking description and an ordinary blocked transfer
are distinguished by the LinuxUser handler. -/
def waitForCredit (iter : SocketTransfer) : SysM Outcome := do
  if iter.flags &&& MSG_DONTWAIT != 0 then
    return .returns (if iter.completed == 0 then Errno.EAGAIN.result else BitVec.ofNat 64 iter.completed)
  if (← getCurrentTask).signalPending then
    return .returns (if iter.completed == 0 then Errno.ERESTARTSYS.result else BitVec.ofNat 64 iter.completed)
  block (.socket (.vsock (.send iter)))

/-- One invocation of the pinned send handler, either on entry or resumption.
The remaining frame fits a single packet, but available credit may be smaller.
The stream event is committed before the kernel can suspend the caller. -/
theorem send_packet_on_stream {ctx iter id sock peer q} (c : Connected ctx iter id sock peer q)
    (socketOpen : sock.shutdown.write = false) (peerOpen : q.peerReadShut = false)
    (port : (peer.port == -1) = false)
    (room : iter.remaining ≤ vsockMaxPacket)
    (positive : 0 < min iter.remaining q.sendSpace)
    {allocated copied : Context} (alloc :
      (readErrorAnswer? [.ENOMEM]).run ctx = .ok (none, allocated))
    {bytes : List UInt8} (copy :
      (gather iter.buffers (min iter.remaining q.sendSpace)).run allocated = .ok (some bytes, copied)) :
    let n := min iter.remaining q.sendSpace
    let next := advance iter n
    let st := VsockState.connected peer {q with sendSpace := q.sendSpace - n}
    let sent := {copied with
      events := copied.events ++ [.socketOutput id (.stream bytes)]
      kernel := copied.kernel.modifySocket id ({· with protocolState := .vsock st})}
    (Vsock.send iter).run ctx =
      if next.remaining = 0 then .ok (.returns (BitVec.ofNat 64 next.completed), sent)
      else (waitForCredit next).run sent := by
  intro n next st sent
  have count : (min iter.remaining q.sendSpace + vsockMaxPacket - 1) / vsockMaxPacket = 1 := by
    unfold vsockMaxPacket at *
    omega
  have small : min vsockMaxPacket (min iter.remaining q.sendSpace) = min iter.remaining q.sendSpace :=
    Nat.min_eq_right (Nat.le_trans (Nat.min_le_left ..) room)
  have hp : peer.port ≠ 4294967295#32 := by simpa using port
  unfold Vsock.send
  change (vsockHeld iter.file >>= _).run ctx = _
  rw [StateT.run_bind, c.held, ok_bind]
  simp_all [anyPort_def,List.forIn_cons,StateT.run_bind,ok_bind,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals
    by_cases full : (iter.advance (min iter.remaining q.sendSpace)).remaining = 0 <;>
      simp [full, next, n, st, sent, hp, small, alloc, copy, peerOpen, Network.emit, advance_eq] <;> rfl

/-- Exhausted peer credit enters the blocking/nonblocking/signal decision
without allocating a packet or emitting any bytes. -/
theorem send_no_credit_on_stream {ctx iter id sock peer q} (c : Connected ctx iter id sock peer q)
    (openSock : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ 4294967295#32) (remaining : iter.remaining ≠ 0)
    (credit : q.sendSpace = 0) :
    (Vsock.send iter).run ctx = (waitForCredit iter).run ctx := by
  unfold Vsock.send
  change (vsockHeld iter.file >>= _).run ctx = _
  rw [StateT.run_bind, c.held, ok_bind]
  simp_all [anyPort_def,vsockMaxPacket,Std.Legacy.Range.forIn_eq_forIn_range'] <;> rfl

/-- A failed allocation at the next packet returns the errno or the previous
positive progress, using the pre-copy context with the allocation answer consumed. -/
theorem send_allocation_error_on_stream {ctx iter id sock peer q} (c : Connected ctx iter id sock peer q)
    (openSock : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ 4294967295#32) (room : iter.remaining ≤ vsockMaxPacket)
    (positive : 0 < min iter.remaining q.sendSpace) {err after}
    (alloc : (readErrorAnswer? [.ENOMEM]).run ctx = .ok (some err, after)) :
    (Vsock.send iter).run ctx =
      .ok (.returns (if iter.completed == 0 then err.result else BitVec.ofNat 64 iter.completed), after) := by
  have count : (min iter.remaining q.sendSpace + vsockMaxPacket - 1) / vsockMaxPacket = 1 := by
    unfold vsockMaxPacket at *; omega
  unfold Vsock.send
  change (vsockHeld iter.file >>= _).run ctx = _
  rw [StateT.run_bind, c.held, ok_bind]
  simp_all [anyPort_def,List.forIn_cons,StateT.run_bind,ok_bind,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals
    change Except.ok (Outcome.returns (if iter.completed == 0 then err.result else BitVec.ofNat 64 iter.completed), after) = _
    simp

/-- When gathering the next packet fails, the virtio transport reports ENOMEM
at byte zero or returns the number of bytes already sent. No new packet is emitted. -/
theorem send_copy_error_on_stream {ctx iter id sock peer q} (c : Connected ctx iter id sock peer q)
    (openSock : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ 4294967295#32) (room : iter.remaining ≤ vsockMaxPacket)
    (positive : 0 < min iter.remaining q.sendSpace) {allocated after}
    (alloc : (readErrorAnswer? [.ENOMEM]).run ctx = .ok (none, allocated))
    (failed : (gather iter.buffers (min iter.remaining q.sendSpace)).run allocated = .ok (none,after)) :
    (Vsock.send iter).run ctx =
      .ok (.returns (if iter.completed == 0 then Errno.ENOMEM.result else BitVec.ofNat 64 iter.completed),after) := by
  have count : (min iter.remaining q.sendSpace + vsockMaxPacket - 1) / vsockMaxPacket = 1 := by
    unfold vsockMaxPacket at *; omega
  have small : min vsockMaxPacket (min iter.remaining q.sendSpace) = min iter.remaining q.sendSpace :=
    Nat.min_eq_right (Nat.le_trans (Nat.min_le_left ..) room)
  unfold Vsock.send
  change (vsockHeld iter.file >>= _).run ctx = _
  rw [StateT.run_bind, c.held, ok_bind]
  simp_all [anyPort_def,List.forIn_cons,StateT.run_bind,ok_bind,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals
    change Except.ok (Outcome.returns (if iter.completed == 0 then Errno.ENOMEM.result else BitVec.ofNat 64 iter.completed), after) = _
    simp

end ProvableZdr.Gate.Contracts.Wire
