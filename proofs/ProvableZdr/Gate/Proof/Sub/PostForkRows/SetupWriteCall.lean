import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupPipes
import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupWriteRetry

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open Kept Pid1Prov Pid1OpenSites.NoChild

private def formatRow : Row where
  anchors := [Span.at 0x402c4d]
  live := [⟨0x402c55,0x402d1b,[]⟩,⟨0x4032c7,0x403367,[]⟩,⟨0x4066d0,0x406714,[0x402c62]⟩]

set_option maxRecDepth 100000 in
private theorem formatClosed : formatRow.closed = true := by kept_closed formatRow

private theorem afterFormat : AtPC 0x403367 := by
  intro h s w inv sel pc
  apply rowFrom (r := formatRow) inv (Row.holds_regs_src formatRow formatClosed (by simp [formatRow]) rfl
    (by simp [formatRow]) inv inv.sourceFacts) (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x4032c7,0x403367,[]⟩,by decide,by change 0x4032c7 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x403367; omega,List.nil_prefix⟩ (by decide +kernel)
  exact fun prior on hit => afterPipes prior on (anchorPC (r := formatRow) rfl rfl hit)

private theorem beforeWrite : AtPC 0x403370 := by
  intro h s w inv sel pc
  apply clearBack (target := 0x403370) inv sel (BitVec.eq_of_toNat_eq pc) (by decide +kernel)
    (fun _ => True) (fun _ _ => trivial) _ trivial
  intro pre t v i u es _ before on _ mem ran
  have sources : preds (0x403370 : BitVec 64).toNat = [0x403367,0x403382,0x40339a] := by decide +kernel
  rw [sources] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ip | alt
  · obtain ⟨_,_,ext⟩ := F4011a0P08.row403367.step before.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) ran
    exact ⟨by unfold KernelTables; rw [ext],fun _ _ => afterFormat before on ip⟩
  · obtain ⟨tables,ne⟩ := noWriteRetry before on (alt.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq) ran
    exact ⟨tables,fun hit _ => (ne hit).elim⟩

/-- The input write starts with a clean preparation record. -/
theorem atWriteCall : AtPC 0x403379 :=
  nextPC (p := 0x403376) (nextPC (p := 0x403373) (nextPC beforeWrite))

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
