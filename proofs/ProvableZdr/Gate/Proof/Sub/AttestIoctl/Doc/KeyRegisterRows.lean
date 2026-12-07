import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerRows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.KeyRegister
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept
open Pid1Entries.Phase

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- R14 holds the literal outside the five encoder calls, and again after each restore. -/
def literal : Row where
  anchors := [Span.at 0x402db4 [],
    Span.at 0x406403 [0x402df9],
    Span.at 0x406403 [0x402e47],
    Span.at 0x406573 [0x402e68],
    Span.at 0x406403 [0x402e89],
    Span.at 0x406573 [0x402eab]]
  live := [⟨0x402dbe, 0x402f52, []⟩,
    ⟨0x4000e0, 0x4000f8, [0x402efc]⟩,
    ⟨0x4063b0, 0x4063b2, [0x402df9]⟩,
    ⟨0x406405, 0x406407, [0x402df9]⟩,
    ⟨0x4063b0, 0x4063b2, [0x402e47]⟩,
    ⟨0x406405, 0x406407, [0x402e47]⟩,
    ⟨0x406520, 0x406522, [0x402e68]⟩,
    ⟨0x406575, 0x406577, [0x402e68]⟩,
    ⟨0x4063b0, 0x4063b2, [0x402e89]⟩,
    ⟨0x406405, 0x406407, [0x402e89]⟩,
    ⟨0x406520, 0x406522, [0x402eab]⟩,
    ⟨0x406575, 0x406577, [0x402eab]⟩]
  regs := [.r14]

private theorem literal_closed : literal.closed = true := by kept_closed literal

def saved : Row where
  anchors := [Span.at 0x4063b2 [0x402df9],
    Span.at 0x4063b2 [0x402e47],
    Span.at 0x406522 [0x402e68],
    Span.at 0x4063b2 [0x402e89],
    Span.at 0x406522 [0x402eab]]
  live := [⟨0x4063b4, 0x406403, [0x402df9]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402df9]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402df9]⟩,
    ⟨0x4063b4, 0x406403, [0x402e47]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402e47]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e47]⟩,
    ⟨0x406524, 0x406573, [0x402e68]⟩,
    ⟨0x406410, 0x406516, [0x406536, 0x402e68]⟩,
    ⟨0x4067f0, 0x40681e, [0x406560, 0x402e68]⟩,
    ⟨0x4063b4, 0x406403, [0x402e89]⟩,
    ⟨0x406410, 0x406516, [0x4063c6, 0x402e89]⟩,
    ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e89]⟩,
    ⟨0x406524, 0x406573, [0x402eab]⟩,
    ⟨0x406410, 0x406516, [0x406536, 0x402eab]⟩,
    ⟨0x4067f0, 0x40681e, [0x406560, 0x402eab]⟩]
  bytes := [(0x4479b8, 0x4479c0)]

private theorem saved_closed : saved.closed = true := by kept_closed saved

theorem literal_holds {h s w} (iv : Invariant installed h s w) : literal.Holds h s :=
  Row.holds_regs literal literal_closed (by simp [literal]) rfl (by simp [literal]) iv

theorem saved_holds {h s w} (iv : Invariant installed h s w) : saved.Holds h s :=
  Caller.holds saved_closed rfl rfl (by decide +kernel) iv

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.KeyRegister
