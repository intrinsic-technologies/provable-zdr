import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoRegs
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc

/-! # `rbx` at the three session-pointer `lea`s

`CryptoRegs.RbxAnchors` from the source facts. The `Kept.Session.rbxRow` keeps `rbx`
from `gate_phase`'s `mov %rdi,%rbx` (`0x4011b1`) through each of the three `lea`s `0x40122f`,
`0x4012e0`, `0x40136d` (spans `[0x4011b4, 0x40122f]`, `[0x4012ad, 0x4012e7]`,
`[0x40133a, 0x4013a2]`), and `Session.Src.rbx_at` reads `rbx = 0x44e040` off it from
`SourceFacts` (no `Machine.Invariant` import). -/

namespace ProvableZdr.Gate.Proof.KfSigkill.CryptoRbx
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86Proofs CallSetup Census Sub.Kept CryptoRegs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- `rbx = 0x44e040` at a live position of `Session.rbxRow`. -/
private theorem rbx_on_session {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (on : ∃ p ∈ Session.rbxRow.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rbx = 0x44e040 :=
  Session.Src.rbx_at h.length (Nat.le_refl _) inv src _ (PhaseSrc.here_of sel) on

/-- `CryptoRegs.RbxAnchors`, from the source facts. -/
theorem rbxAnchors : RbxAnchors := by
  intro h s w inv src sel pc
  rcases pc with ip | ip | ip
  · exact rbx_on_session inv src sel
      (on_of_ip (lo := 0x4011b4) (hi := 0x40122f) (by simp [Session.rbxRow, Session.rbxLive]) ip
        (by decide) (by decide))
  · exact rbx_on_session inv src sel
      (on_of_ip (lo := 0x40133a) (hi := 0x4013a2) (by simp [Session.rbxRow, Session.rbxLive]) ip
        (by decide) (by decide))
  · exact rbx_on_session inv src sel
      (on_of_ip (lo := 0x4012ad) (hi := 0x4012e7) (by simp [Session.rbxRow, Session.rbxLive]) ip
        (by decide) (by decide))

end ProvableZdr.Gate.Proof.KfSigkill.CryptoRbx
