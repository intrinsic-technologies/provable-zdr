import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SessionFd
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CarriedStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectResume

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude Extra.KernelStop

private theorem file_target {f : OpenFile} {id : Nat} (sid : installed.vsock.socketId f = some id) :
    f.target = .socket id := by
  change (match f.target with | .socket i => some i | _ => none) = some id at sid
  split at sid <;> simp_all

/-- A successful connect retry resolves the wait's file in the only boot socket slot.
The target address for that descriptor was recorded when connect emitted. -/
theorem Carried.connectLive {h s w d u es task entry file id fd port}
    (k : Carried h s w d u es task entry) (connected : K2c.ConnectedFile s.external file)
    (bound : SockFd s fd id) (address : PeerFd s fd port) : LivePeerFd s fd port := by
  obtain ⟨opened, sid, sock, peer, stream, lookup, target, got, proto⟩ := connected
  obtain ⟨slot, slotAt⟩ := k.socketStorage.2 file opened sid lookup target
  have stored : descriptorFile? s pid1 slot = some opened := by
    rw [descriptor_lookup, show descriptorId s pid1 slot = some file from slotAt]
    exact lookup
  obtain ⟨f, atFd, atSock⟩ := Option.bind_eq_some_iff.mp bound
  have eq := (socketSlotOne k.parts.machine.fds.1 atFd (file_target atSock)).trans
    (socketSlotOne k.parts.machine.fds.1 stored target).symm
  subst slot
  have remote : installed.vsock.peer s opened = some (peer.cid.toNat, peer.port.toNat) := by
    simp [vsock_peer_eq, target, KernelData.socketForTarget?, got, Socket.vsockState?, proto,
      bind, Option.bind, pure]
  exact ⟨opened, sid, stored, target, remote.trans (congrArg some (address.1 opened stored _ remote))⟩

end ProvableZdr.Gate.Proof.Boot
