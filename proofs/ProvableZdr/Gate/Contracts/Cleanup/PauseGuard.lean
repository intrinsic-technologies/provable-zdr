import ProvableZdr.Gate.Contracts.Cleanup.PauseFrame
import ProvableZdr.Gate.Contracts.Cleanup.Close
import ProvableZdr.Gate.Contracts.Cleanup.PauseEffect
import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Control

/-- The pending entry carries the terminal guard up to the accepted empty
reply. The resulting full Effect has no additional phase or history premise. -/
theorem pid1_pause_effect {h s w u} (inv : Invariant installed h s w) (site : siteAt h s = .cleanup)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (step : Engine.step P s (.reply []) = .next u []) :
    Effect installed h w ⟨s,.reply [],u,[]⟩ w := by
  apply (pid1_pause_effect_iff inv site pending nr step).mpr
  exact inv.endpoint.refined.machine.scrub.pauseGuard
    (.inr ⟨c.task,c.entry,Option.get_mem c.present,.inl (phase_of_pending c),nr⟩)

end ProvableZdr.Gate.Proof.Cleanup
