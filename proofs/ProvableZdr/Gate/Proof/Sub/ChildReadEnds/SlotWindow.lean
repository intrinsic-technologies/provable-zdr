import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.LiveSlot
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.RequestPointer
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SetupSiteWindow

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs Kept
open Pid1OpenSites.Launch (headerAt Prepare)

/-- A resumable setup child witnesses its physical task. Its birth bounds its
PID, so the process domain identifies it as the outstanding child. -/
theorem setupSiteLaunch (cleanup : CleanupNonzeroBranch) {pre fork past e tid p j w}
    (birth : Extra.ChildTrack.Birth pre fork tid p)
    (_walk : Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p fork.after past (.setup j) (e : Edge).before)
    (inv : Invariant installed ((pre ++ [fork]) ++ past) e.before w)
    (src : SourceFacts ((pre ++ [fork]) ++ past) e.before)
    (resume : ∃ r, Extra.taskResume? e.before tid = some r) :
    siteAt ((pre ++ [fork]) ++ past) e.before = .launch ∧ ¬ Prepare ((pre ++ [fork]) ++ past) e.before := by
  obtain ⟨r, resumed⟩ := resume
  cases task : e.before.external.task? tid with
  | none => simp [Extra.taskResume?, task, bind, Option.bind] at resumed
  | some t =>
    have out : outstandingChild ((pre ++ [fork]) ++ past) = some tid := by
      rcases inv.endpoint.refined.lifetime.domain.task tid
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some task)) with one | tracked
      · have low := birth.2.1
        have n : tid.val = 1 := congrArg Tid.val one
        omega
      · exact tracked.symm
    obtain ⟨site, header⟩ := liveChild_header cleanup inv src out task
    exact ⟨site, fun prepare => by rw [Prepare, header] at prepare; contradiction⟩

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
