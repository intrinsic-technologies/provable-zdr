import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SessionFd

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine

/-- The only boot row containing the last gate_main initialization store is its session row. -/
theorem sessionAtIngress {h s} (positions : Pid1Positions (bootRow h s) s)
    (active : Control.selected s) (pc : s.RIP.toNat = 0x400b56) :
    ∃ ch : SessionFd, (Stage.sessionConnected ch.socket).Holds h ∧ ch.live installed s ∧
      ((s.regValue .r15).setWidth 32).toNat = ch.fd := by
  have row := positions.1 active
  have rp : (ThreadContext.capture s).RIP.toNat = 0x400b56 := pc
  have main : SessionAt h s (reg32 (ThreadContext.capture s) .r15) := by
    unfold bootRow at row
    split at row
    · simp [entryRow, rp] at row
    · simpa [mainRow, rp] using row
    · simp [connectRow, rp] at row
    · simp [connectRow, rp] at row
    · simp [heartbeatRow, rp] at row
    · unfold wrapperRow at row
      split at row <;> simp [rp] at row
  obtain ⟨id, st, fd, peer⟩ := main
  obtain ⟨ch, num, sock, live⟩ := sessionFd_of_live fd peer
  refine ⟨ch, sock ▸ st, live, ?_⟩
  rw [num]
  change ((s.regValue .r15).setWidth 32).toNat = (s.regValue .r15).toNat % 2^32
  simp [BitVec.toNat_setWidth]

theorem BootState.of_rows {h s} (only : LinuxUserProofs.VM.OnlyTask s pid1)
    (phase : (monAt installed h).session.phase = .attest) (rows : Pid1Positions (bootRow h s) s)
    (session : rawAt installed h = .empty) (pending : (monAt installed h).session.pending = .empty) :
    BootState h s :=
  ⟨only, phase, rows, session, pending, fun active pc => ⟨pending, sessionAtIngress rows active pc⟩⟩

end ProvableZdr.Gate.Proof.Boot
