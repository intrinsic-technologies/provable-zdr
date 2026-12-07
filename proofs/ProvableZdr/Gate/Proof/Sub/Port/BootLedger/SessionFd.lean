import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

theorem descriptor_lookup (s : KernelState) (fd : Nat) :
    descriptorFile? s pid1 fd = (descriptorId s pid1 fd).bind s.external.openFiles.openFiles.get? := by
  simp only [descriptorFile?, descriptorId, bind, Option.bind_assoc]
  rfl

/-- Recover the descriptor, its actual open file description and its session socket together. -/
theorem sessionFd_of_live {s : KernelState} {fd id : Nat} (bound : SockFd s fd id)
    (live : LivePeerFd s fd 5000) : ∃ ch : SessionFd, ch.fd = fd ∧ ch.socket = id ∧ ch.live installed s := by
  obtain ⟨f, sid, atFd, target, peer⟩ := live
  have idAt : installed.vsock.socketId f = some id := by simpa [SockFd, atFd] using bound
  rw [descriptor_lookup] at atFd
  obtain ⟨ofd, slotAt, fileAt⟩ := Option.bind_eq_some_iff.mp atFd
  exact ⟨⟨fd, ofd, id⟩, rfl, rfl, slotAt, f, fileAt, idAt, peer⟩

end ProvableZdr.Gate.Proof.Boot
