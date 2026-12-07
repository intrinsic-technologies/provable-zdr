import ProvableZdr.Gate.Proof.PublicSiteEmissions
import ProvableZdr.Gate.Proof.SealedSiteIssues

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- The issue census for all four writing sites, including the absolute
release sleep that belongs to REP. -/
theorem writing_site_issues (start : Receive.Pid1OnlyStartEntersMain) (live : Coverage.Pid1LiveFramesOwn)
    (aligned : Receive.Pid1RetAlignedOwn) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (frames : SealCallerFrames) : WritingSiteIssues := by
  intro h s w inv active writes sys
  have ret : PublicReturnFrames := public_machine_returns start live aligned machine
  change siteAt h s ∈ [Site.document,.ready,.fail,.reply] at writes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at writes
  rcases writes with doc | ready | fail | reply
  · exact .inl (document_site_issue machine ret inv doc active sys)
  · rcases sealed_site_issue false machine kept ret live aligned frames inv ready active sys with write | ⟨bad,_⟩
    · exact .inl write
    · cases bad
  · exact .inl (fail_site_issue machine ret inv fail active sys)
  · rcases sealed_site_issue true machine kept ret live aligned frames inv reply active sys with write | ⟨_,sleep⟩
    · exact .inl write
    · exact .inr ⟨reply,sleep⟩

/-- Classify the initial Linux reply and each credit retry by its original
SYSCALL row. With a writing site as owner, a silent decision can only be
an emitting exception if a child notification is pending. -/
theorem writing_site_calls (start : Receive.Pid1OnlyStartEntersMain) (live : Coverage.Pid1LiveFramesOwn)
    (aligned : Receive.Pid1RetAlignedOwn) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (frames : SealCallerFrames) : WritingSiteCalls := by
  apply writing_site_calls_of_issues (writing_site_issues start live aligned machine kept frames)
    (savedEntryIssue_of_machine machine)
  intro h s w d u es inv mi net turn writes step call
  have off := Site.writes_ne_launch writes
  rcases Receive.site_census_of_not_exec off (fun _ m t => m.pid1.settled.not_exec t)
    inv mi net turn rfl step call with quiet | notify
  · exact .inl (Receive.not_emitting_of_census off rfl step call quiet)
  · exact .inr notify

/-- READY's measured syscall is always a write. This takes the REP sleep
out of the proof of the READY emission. -/
theorem ready_site_emission_of_frames (start : Receive.Pid1OnlyStartEntersMain) (live : Coverage.Pid1LiveFramesOwn)
    (aligned : Receive.Pid1RetAlignedOwn) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (frames : SealCallerFramesAt false)
    (history : PendingWriteHistory) (retained : WriteWaitDescriptorRetained) : SiteEmission MachineInv .ready := by
  apply scalar_writing_site_emission (by simp [Site.writes]) _ (savedEntryIssue_of_machine machine) _ history retained
  · intro h s w inv tag selected sys
    rcases sealed_site_issue_at false machine kept (public_machine_returns start live aligned machine)
      live aligned frames inv tag selected sys with write | ⟨bad,_⟩
    · exact write
    · cases bad
  · intro h s w d u es inv mi net turn tag step call
    have off : Site.ready ≠ .launch := by decide
    rcases Receive.site_census_of_not_exec off (fun _ m t => m.pid1.settled.not_exec t)
      inv mi net turn tag step call with quiet | notify
    · exact .inl (Receive.not_emitting_of_census off tag step call quiet)
    · exact .inr notify

end ProvableZdr.Gate.Proof
