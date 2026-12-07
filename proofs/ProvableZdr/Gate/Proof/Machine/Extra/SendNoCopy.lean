import ProvableZdr.Gate.Proof.Machine.Extra.TransferReturn
import ProvableZdr.Gate.Contracts.Wire.SendRetryShutdown

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A blocked send can reach its first user-buffer copy only on an open
connection with a destination and positive credit. -/
def sendCanCopy (k : KernelData) (file : OpenFileId) : Bool :=
  (k.sockets.waitSocket? k.openFiles file).any fun sock => sock.vsockState?.any fun
    | .connected peer q => !sock.shutdown.write && !q.peerReadShut &&
        peer.port != -1 && q.sendSpace != 0
    | _ => false

theorem send_no_copy_stop {s : KernelState} {h t entry it answers why} (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.socket (.vsock (.send it))))
    (normal : answers.head? ≠ some Answer.interrupt) (noCopy : sendCanCopy s.external it.file = false)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨⟨pos,flags⟩,opened,id,sock,peer,q,file,target,socket,proto,waited⟩ :=
    transfer_socket_source field true found blocked
  let active := transferCaller ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ t entry
  have conn : Contracts.Wire.Connected active it id sock peer q := ⟨⟨_,file,target⟩,socket,proto⟩
  have body : (Socket.Vsock.resumeTransfer it true false).run active = (Socket.Vsock.send it).run active :=
    Contracts.Wire.quiet_resume_send _ _ _ _ _ _ (mi.pid1.pid1Quiet.not_pending found)
  have bound := (field.blocked _ _ _ _ found blocked (.inl rfl)).1.1
  have parked (v) (ord : Errno.restartCode? v = none)
      (returned : (Socket.Vsock.send it).run active = .ok (.returns v,active)) : Boot.QuietStop why :=
    immediate_transfer_stop (sending := true) mi field found blocked normal file target socket proto ord (body.trans returned) raw
  by_cases shut : (sock.shutdown.write || q.peerReadShut) = true
  · have returned := Contracts.Wire.resumed_send_shutdown found mi.pid1.pid1Process mi.pid1.pid1Quiet
        mi.defaultActions conn shut
    exact parked _ (by split <;> first | decide | exact transfer_count_ordinary bound) returned
  · obtain ⟨wr,rd⟩ : sock.shutdown.write = false ∧ q.peerReadShut = false := by simpa using shut
    by_cases port : peer.port = -1
    · apply parked Errno.EDESTADDRREQ.result (by decide)
      unfold Socket.Vsock.send
      change (Contracts.Wire.vsockHeld it.file >>= _).run active = _
      rw [StateT.run_bind,conn.held,Contracts.Wire.ok_bind]
      simp only [wr,rd,Bool.or_self,Bool.false_eq_true,↓reduceIte,Contracts.Wire.anyPort_def,port,beq_self_eq_true]
      rfl
    · have space : q.sendSpace = 0 := by
        change peer.port ≠ 4294967295#32 at port
        simpa [sendCanCopy,waited,LinuxUser.Socket.vsockState?,proto,wr,rd,port] using noCopy
      exact transfer_reblock_stop (sending := true) mi found blocked normal
        ⟨opened,id,sock,peer,q,file,target,socket,proto,Nat.ne_of_gt pos,flags,wr,rd,port,space⟩ raw

end ProvableZdr.Gate.Proof.Extra.KernelStop
