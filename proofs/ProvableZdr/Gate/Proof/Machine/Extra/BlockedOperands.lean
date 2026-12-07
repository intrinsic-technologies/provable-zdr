import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- At the source of an archived edge PID 1 cannot be blocked on open. -/
theorem pid1_open_not_blocked_at {h s} (src : SourceFacts h s) {edge : Edge} (member : edge ∈ h)
    {t entry wait} (found : edge.before.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) : (Engine.syscallNumber entry.context).toNat ≠ 2 := by
  obtain ⟨_, held⟩ := History.EarlierAt.mem src.past member
  exact held.2.stop.pid1_open_not_blocked found phase

end ProvableZdr.Gate.Proof.Extra.KernelStop
