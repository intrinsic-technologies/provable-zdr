import ProvableZdr.Gate.Proof.PublicSiteIssues
import ProvableZdr.Gate.Proof.PublicMachineReturns
import ProvableZdr.Gate.Proof.ScalarSiteEmission
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.ReceiveRunSilent

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- At either public send site a returning call and every credit retry
belong to the measured write. The no-call case uses the same kernel
census as the receive sites. -/
theorem public_site_emission {site : Site} (atSite : site = .fail ∨ site = .document)
    (start : Receive.Pid1OnlyStartEntersMain) (live : Coverage.Pid1LiveFramesOwn)
    (aligned : Receive.Pid1RetAlignedOwn) (machine : Receive.ReachedMachineInv) (history : PendingWriteHistory)
    (retained : WriteWaitDescriptorRetained) : SiteEmission MachineInv site := by
  have ret : PublicReturnFrames := public_machine_returns start live aligned machine
  have writes : site.writes := by rcases atSite with rfl | rfl <;> simp [Site.writes]
  refine scalar_writing_site_emission writes ?_ (savedEntryIssue_of_machine machine)
    ?_ history retained
  · intro h s w inv tag active sys
    rcases atSite with rfl | rfl
    · exact fail_site_issue machine ret inv tag active sys
    · exact document_site_issue machine ret inv tag active sys
  · intro h s w d u es inv mi network turn tag step call
    have off := Site.writes_ne_launch writes
    rcases Receive.site_census_of_not_exec off (fun _ m t => m.pid1.settled.not_exec t) inv mi network turn tag step call with quiet | notify
    · exact .inl (Receive.not_emitting_of_census off tag step call quiet)
    · exact .inr notify

end ProvableZdr.Gate.Proof
