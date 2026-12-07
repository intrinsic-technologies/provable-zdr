import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Facts
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # F1 `PrepFlagAtRead`

At the clock call's CONFIG read `0x4036ab`, a set `r13b` means the session records a preparation
error (`failed_at_read`, `NoChild/PrepFailWalk.lean`). The active attempt is the one that error is
recorded on (`Failed.flag`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser X86Proofs

/-- F1 from source facts at every reachable state. -/
theorem prepFlagAtRead_of (facts : Facts) : PrepFlagAtRead := by
  intro h s w inv sel pc _ i q active atQ flag
  exact (failed_at_read facts inv sel pc flag).flag inv active atQ

/-- F1 from the main proof's source facts. -/
theorem prepFlagAtRead : PrepFlagAtRead := prepFlagAtRead_of (fun inv => inv.sourceFacts)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
