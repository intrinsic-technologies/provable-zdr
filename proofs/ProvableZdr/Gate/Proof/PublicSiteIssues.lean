import ProvableZdr.Gate.Contracts.Wire.DocumentSiteIssue
import ProvableZdr.Gate.Contracts.Wire.PublicReturnFrames
import ProvableZdr.Gate.Proof.PublicStraightRows

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup Contracts.Wire

/-- Every measured syscall reached under a FAIL marker is the write wrapper.
Both fail headers and the shared scrub loop use the certified census rows. -/
theorem fail_site_issue (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (returns : PublicReturnFrames) {h s w} (inv : Invariant installed h s w)
    (owner : siteAt h s = .fail) (active : Control.selected s) (sys : s.RIP ∈ syscallPCs) : s.RIP = 0x40016e :=
  fail_site_issue_of_rows machine @fail_straight_rows @returns inv owner active sys

/-- Every measured syscall reached under the DOC marker is the write wrapper,
including paths through the common scrub loop and the cold bounds-error callees. -/
theorem document_site_issue (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (returns : PublicReturnFrames) {h s w} (inv : Invariant installed h s w)
    (owner : siteAt h s = .document) (active : Control.selected s) (sys : s.RIP ∈ syscallPCs) : s.RIP = 0x40016e := by
  refine document_site_issue_of_rows machine @document_straight_rows (fun inv sel loc step clear =>
    fail_region_step @fail_straight_rows @returns inv sel loc step clear) ?_ inv owner active sys
  intro h s w source sel ret
  obtain ⟨f,tail,head,top,_⟩ := returns source sel (.inl ret)
  exact ⟨f,tail,head,top⟩

end ProvableZdr.Gate.Proof
