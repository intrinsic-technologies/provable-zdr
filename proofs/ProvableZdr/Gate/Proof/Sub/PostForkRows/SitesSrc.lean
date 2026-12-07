import ProvableZdr.Gate.Proof.Sub.PostForkRows.LaunchReadSrc
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.PostForkNumbersSrc
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReplyQuietCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.RetryNumbersCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKindsCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.QuietResume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepResume
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Silent
import ProvableZdr.Gate.Contracts.Attempt.Derive
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! # `PostForkSilent` on the source facts

`postForkSilent` (`Sites.lean`) with a `SourceFacts` argument in place of `inv.sourceFacts`, so the
module stays below `Machine/HistoryInduction`:

* the call numbers from `ChildAssembly.postForkNumbers_at`;
* the read pipe from `launchReadPipe_src` and the closed pipe from a `ParentCloseSite` premise on
  the source facts;
* the reply case from `HandlerWalks.replyQuiet` (`ReplyQuietCore.lean`);
* the resume case from `HandlerWalks.retry_numbers_src`, `wait4_retry_reason_src` and
  `sleep_retry_reason_src`, and the armed read from `HandlerWalks.armWait_of_history` with the reader
  words of `Pid1FdSources.*Reader_at_load_of_history`. -/

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Kept Pid1OpenSites Pid1OpenSites.Launch Contracts

/-- `ParentCloseSite` at a state with source facts. -/
abbrev ParentCloseSiteSrc : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 3 →
    ¬ Prepare h s → ∀ file, savedFile s task entry = some file → ∃ id, file.target = .pipe id

/-- `PostForkSilent` at a state with source facts. -/
def PostForkSilentAt : Prop :=
  ∀ {h s w d u es c j q}, Invariant installed h s w → SourceFacts h s →
    siteAt h s = .launch ∧ ¬ Prepare h s → Engine.step P s d = .next u es →
    (Edge.mk s d u es).call = some c → c.tid = pid1 → Active h j q → Silent h ⟨s,d,u,es⟩ c j q

/-- Post-fork read, close, kill, sleep and wait edges leave the wire and NSM log quiet, at a state
with source facts. -/
theorem postForkSilent_of_close (closeSite : ParentCloseSiteSrc) : PostForkSilentAt := by
  intro h s w d u es c j q inv src site step seen who act
  let e := Edge.mk s d u es
  obtain ⟨t,en,saved,_,file⟩ := HandlerWalks.saved_of_call (e := e) site.1 seen who
  have number := ChildAssembly.postForkNumbers_at inv src saved site.2
  have pipes (num : c.nr ∈ [0,3]) (f : OpenFile) (got : e.callFile c = some f) : ∃ id, f.target = .pipe id := by
    rcases (by simpa using num : c.nr = 0 ∨ c.nr = 3) with rd | cl
    · obtain ⟨file',id,look,tar⟩ := launchReadPipe_src inv src (rd ▸ saved)
      cases Option.some.inj (got.symm.trans (file.trans look))
      exact ⟨id,tar⟩
    · exact closeSite inv src (cl ▸ saved) site.2 f (file.symm.trans got)
  suffices quiet : es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests from
    ⟨⟨seen,who,act⟩,quiet.1,quiet.2⟩
  rcases Attempt.call_cases seen with ⟨a,choice,_⟩ | ⟨a,choice⟩
  · change d = .reply a at choice
    subst d
    exact HandlerWalks.replyQuiet _ number a inv src.machine step seen who rfl pipes
  · have choice' : d = .resume pid1 a := choice.trans (congrArg (fun tid => Decision.resume tid a) who)
    have retry := HandlerWalks.retry_numbers_src inv src seen who number pid1 a choice'
    subst d
    obtain ⟨_,t',en',wait,found,phase,num,_,_⟩ := Attempt.call_resume rfl seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at retry
    suffices es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests from ⟨by simp [this.1],this.2⟩
    rcases retry with read | waited | slept
    · have saved' : SavedCall h s t' en' 0 := ⟨site.1,found,.inr ⟨_,phase⟩,num.symm.trans read⟩
      have bss : Pid1FdSources.BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
      have marker : HandlerWalks.ReaderAtPrefix h 0x4038b9 0x451090 := fun cut prior sel pc =>
        Pid1FdSources.markerReader_at_load_of_history bss prior (src_prefix src cut) sel pc
      have output : HandlerWalks.ReaderAtPrefix h 0x403910 0x451088 := fun cut prior sel pc =>
        Pid1FdSources.outputReader_at_load_of_history bss prior (src_prefix src cut) sel pc
      obtain ⟨fd,held⟩ := HandlerWalks.armWait_of_history marker output inv
        (fun cut => Kept.parts_of_src (src_prefix src cut)) (launchReadCallers_src inv src saved')
        found phase (BitVec.eq_of_toNat_eq saved'.number)
      rcases held with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
        exact (HandlerWalks.pipe_retry_frame inv found phase rfl trivial (fun _ => rfl) step).imp_right And.left
    · obtain ⟨_,_,_,rfl⟩ := HandlerWalks.wait4_retry_reason_src inv src found phase (num.symm.trans waited)
      exact HandlerWalks.child_retry_quiet inv found phase step
    · obtain ⟨_,rfl⟩ := HandlerWalks.sleep_retry_reason_src inv src found phase (num.symm.trans slept)
      obtain ⟨_,ev,log,_⟩ := HandlerWalks.sleep_resume_frame inv src.machine found phase (num.symm.trans slept) step
      exact ⟨ev,log⟩

end ProvableZdr.Gate.Proof.Sub.PostForkRows
