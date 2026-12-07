import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineLaunchSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputWalk
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineWaiting
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineStoreValue
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuter
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

/-- At the REP copy the stored clock deadline is the one in the current waiting phase. -/
theorem replyDeadlineBytes : ReplyDeadlineBytes := by
  intro h s w inv sel pc site k idx due f phase
  obtain ⟨pre,e,tail,v,i,cut,before,selected,ip,dec,bytes,quiet⟩ :=
    deadlineCopyOrigin_of_kept (SaveCalls.phaseSaveApart_of Pid1Prov.outputSpill) inv sel pc site
  have step := (after_edge (cut ▸ inv.reached)).1
  rw [dec] at step
  obtain ⟨n,⟨attempt,time,sample,eq⟩,read⟩ :=
    DeadlineProof.valueAtStore (fun ia => ia.sourceFacts) Pid1Prov.outputSpill before selected ip step
  have current : SampledReply h n := by
    refine ⟨attempt,time,?_,eq⟩
    rw [cut]
    exact DeadlineProof.sampled_along sample (fun y mem c call who => (quiet y mem c call who).elim)
  rw [← DeadlineProof.sampledReply_eq_waiting inv phase current]
  exact timespec_shift bytes rfl rfl read

/-- Either cleanup arm carries the launch outcome and its waiting phase to the REP copy. -/
theorem waitingAtCopy_of_childHeader (child : WaitingAtChildHeader) : Sub.ReplySite.WaitingAtCopy :=
  waitingAtCopy_of_child (SaveCalls.phaseSaveApart_of Pid1Prov.outputSpill)
    (Plain.noChildPhase_of_spill Pid1Prov.outputSpill) child

/-- At the measured REP copy, both cleanup predecessors have a recorded reply waiting for release. -/
theorem waitingAtCopy : Sub.ReplySite.WaitingAtCopy := by
  apply waitingAtCopy_of_childHeader
  intro h s w inv selected ip
  have pipe (marked : Bool) : Plain.ReadPipeAt marked :=
    fun before saved _ _ => Sub.PostForkRows.launchReadPipe before saved
  exact Plain.waitingAtChildJoin_of_pipes (fun before => before.sourceFacts) Plain.callReturns_holds
    killPhase_holds Sub.PostForkRows.postForkSilent ChildAssembly.waitSite (pipe false) (pipe true) inv selected ip

end ProvableZdr.Gate.Proof.Sub.SealSite
