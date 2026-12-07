import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WriterStores
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx

/-! # `rbx` at `gate_phase`'s two state-byte writers (`writerValues_of`'s hypothesis; the stores are in
`WriterStores.lean`) -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census

/-- The hypothesis `rbxAt` of `writerValues_of` from `Sub.Kept.Session.rbx_session`
(both PCs lie in spans with chain `[]` on `rbxRow.live`). Carries that supplier's axioms. -/
theorem rbxAtWriters : ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (s.RIP.toNat = 0x402d77 ∨ s.RIP.toNat = 0x4032bb) → s.regValue .rbx = 0x44e040 := by
  intro h s w inv active pc
  rcases pc with pc | pc
  · exact Sub.Kept.Session.rbx_session inv active (lo := 0x402bdf) (hi := 0x4030d6)
      (by decide +kernel) (by omega) (by omega)
  · exact Sub.Kept.Session.rbx_session inv active (lo := 0x403111) (hi := 0x4032bb)
      (by decide +kernel) (by omega) (by omega)

end ProvableZdr.Gate.Proof.Pid1Entries.State
