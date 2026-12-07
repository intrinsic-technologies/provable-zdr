import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ParentHistory
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.WaitLive
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareAttempts
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadPeers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKinds

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

theorem waitAttempts : WaitAttempts := by
  intro h s w d u es c n i q f inv step cs nr result row arr _ parent
  have src := inv.sourceFacts
  refine ⟨attempts_of_edit inv cs.active arr ?_,waitLifetime inv src step cs nr result row parent⟩
  have facts := ordinaryRow inv cs (by omega) (by omega) fun tid child =>
    stableParentWindow inv cs child (waitCut inv src step cs nr
      ((inv.endpoint.refined.attempts.processes i q cs.active.2).child tid child).1 _)
  apply facts.kept
  cases row <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
