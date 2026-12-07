import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupWriteResult

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser Kept Pid1OpenSites.Launch

namespace Setup

private def closeRow : Row where
  anchors := [Span.at 0x4033ef]
  live := [⟨0x4033f6,0x403409,[]⟩]

private theorem closeClosed : closeRow.closed = true := by kept_closed closeRow

/-- The successful write's fall-through reaches the input's close without another setup syscall. -/
theorem atCloseCall : AtPC 0x403409 := by
  intro h s w inv sel pc
  apply rowFrom (r := closeRow) inv (Row.holds_regs_src closeRow closeClosed (by simp [closeRow]) rfl
    (by simp [closeRow]) inv inv.sourceFacts) (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x4033f6,0x403409,[]⟩,by decide,by change 0x4033f6 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x403409; omega,List.nil_prefix⟩ (by decide +kernel)
  exact fun prior on hit => writePassed prior on (anchorPC (r := closeRow) rfl rfl hit)

end Setup

/-- Every saved PID-1 fork belongs to the fully prepared, sampled attempt. -/
theorem forkSite : ForkSite := forkSite_of_clearSetup (Setup.clear_of_closeCall Setup.atCloseCall)

end ProvableZdr.Gate.Proof.Sub.PostForkRows
