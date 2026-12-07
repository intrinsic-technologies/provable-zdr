import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteSocketLoop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadSocket
import ProvableZdr.Gate.Contracts.Wire.WriteShutdown

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Contracts.Wire

private theorem vsockAttempt {it : SocketTransfer} {f id sock st t entry sp} (c : Context)
    (fd : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (found : c.kernel.socket? id = some sock) (proto : sock.protocolState = .vsock st)
    (initial : it.completed = 0) (on : c.kernel.current = some pid1) (row : c.kernel.currentTask? = some t)
    (phase : t.phase = .syscall entry) (space : c.kernel.currentSpace? = some sp)
    (ranges : copyRanges c.kernel t .read it.buffers it.completed it.remaining)
    (facts : Pid1ProcessFacts c.kernel) (quiet : Cleanup.Pid1SignalsQuiet c.kernel)
    (actions : ProvableZdr.Gate.Proof.Files.defaultActions c.kernel) (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none) :
    AttemptResult c ((Socket.Vsock.send it).run c) := by
  have held : (vsockHeld it.file).run c = .ok ((id,sock,st),c) := by
    simp only [vsockHeld,Socket.heldSocket,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,pure_bind,fd,target,found,proto,StateT.run_pure]
    rfl
  cases st with
  | unconnected | connecting | failed =>
    unfold Socket.Vsock.send
    change AttemptResult c ((vsockHeld it.file >>= _).run c)
    rw [StateT.run_bind,held,ok_bind]
    exact ⟨t,row,clean⟩
  | connected peer q =>
    have conn : Connected c it id sock peer q := ⟨⟨_,fd,target⟩,found,proto⟩
    by_cases closed : (sock.shutdown.write || q.peerReadShut) = true
    · obtain ⟨err,sockets,done_⟩ := first_send_shutdown conn on facts quiet actions closed initial
      rw [done_]
      exact ⟨t,row,clean.files,clean.vms⟩
    have ⟨sw,pw⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr closed)
    by_cases port : peer.port = -1
    · unfold Socket.Vsock.send
      change AttemptResult c ((vsockHeld it.file >>= _).run c)
      rw [StateT.run_bind,held,ok_bind]
      simp only [sw,pw,port,anyPort_def,beq_self_eq_true,Bool.false_or,Bool.or_self,Bool.false_eq_true,ite_true,ite_false]
      exact ⟨t,row,clean⟩
    exact initialSendPackets c conn sw pw port on row phase space ranges clean active

/-- The scalar socket write checks its flags, then the held VSOCK
description determines its transfer method. -/
theorem scalarSocketWrite {c : Context} {it : SocketTransfer} {f id sock st t entry sp}
    (fd : c.kernel.openFiles.openFiles.get? it.file = some f) (target : f.target = .socket id)
    (found : c.kernel.socket? id = some sock) (proto : sock.protocolState = .vsock st)
    (initial : it.completed = 0)
    (flags : it.flags &&& ~~~(Socket.Message.MSG_DONTWAIT ||| Socket.Message.MSG_NOSIGNAL) = 0)
    (on : c.kernel.current = some pid1) (row : c.kernel.currentTask? = some t)
    (phase : t.phase = .syscall entry) (space : c.kernel.currentSpace? = some sp)
    (ranges : copyRanges c.kernel t .read it.buffers it.completed it.remaining)
    (facts : Pid1ProcessFacts c.kernel) (quiet : Cleanup.Pid1SignalsQuiet c.kernel)
    (actions : ProvableZdr.Gate.Proof.Files.defaultActions c.kernel) (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none) :
    AttemptResult c ((Socket.Transfer.send it).run c) := by
  have held : (Socket.heldSocket it.file).run c = .ok ((id,sock),c) := by
    simp only [Socket.heldSocket,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,pure_bind,fd,target,found,StateT.run_pure]; rfl
  unfold Socket.Transfer.send
  rw [StateT.run_bind,held,ok_bind]
  simp only [proto,flags,bne_self_eq_false,Bool.false_or,Bool.false_eq_true,ite_false]
  exact vsockAttempt c fd target found proto initial on row phase space ranges facts quiet actions clean active

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
