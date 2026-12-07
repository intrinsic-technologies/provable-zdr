import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndTruncate
import ProvableZdr.Gate.Proof.Sub.MTruncate.LiveOpen

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection Extra.EngineReplay

/-- File 7 has its launch length while the recorded child still has a task. -/
theorem file7_end_of_source {h j w i q run joint b req weights loaded} (inv : Invariant installed h j w)
    (src : SourceFacts h j) (record : Recorded h i q run joint) (current : Current h i q run.tid)
    (alive : (j.external.task? run.tid).isSome = true)
    (launch : runqLaunch gateElf b req weights run loaded) :
    fileEndFacts j.external 7 = (false, some weights.toList.length) := by
  have child : run.tid ≠ pid1 :=
    fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg Tid.val eq)
  exact (file7_end_or_archived_truncate inv src.machine src.prefixMachine record.projection
    record.started child launch).resolve_right
    (MTruncate.no_archived_truncate inv (MTruncate.truncateGone_of_region inv src) current.2.1 alive)

/-- The archived extent argument of `runGapReplayAt` at a live engine checkpoint. -/
theorem archiveEnd_of_source {h j w tid}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (image : EngineAt j tid) :
    ∀ {i q run joint b req weights loaded}, run.tid = tid →
      Recorded h i q run joint → Current h i q run.tid → Origin h j b →
      runqLaunch gateElf b req weights run loaded →
      fileEndFacts j.external 7 = (false, some weights.toList.length) := by
  intro i q run joint b req weights loaded who record current _ launch
  apply file7_end_of_source inv src record current _ launch
  rw [who]
  cases row : j.external.task? tid with
  | some t => rfl
  | none => simp [EngineAt, row] at image

end ProvableZdr.Gate.Proof.Sub.KfFields
