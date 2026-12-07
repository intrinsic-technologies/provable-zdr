import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterStores
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs CallSetup Census WriteCensus Sub.Kept

/-- These five instructions update the child PID, descriptors and deadline at fixed
offsets below the record. The fork and wait wrappers preserve the session base. -/
private theorem base_store (source : ReachedSource) {pc disp : BitVec 64} {width : Nat}
    (spec : WriteSpec pc (.regDisp 3 disp width)) (low : 0x4036a8 ≤ pc.toNat)
    (high : pc.toNat ≤ 0x403928) (bound : 0x44e040 + disp.toNat + width ≤ 0x5510f1) :
    OwnStepKeeps RecA pc.toNat := by
  apply (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterStores
    ProvableZdr.Gate.Proof.Sub.SealSite.Plain.before_record) (r := RecA) rfl spec bound
  intro h s w inv _ sel actual
  have bx : RowHolds Bx := fun i => Row.holds_regs_src Bx Bx_closed (by simp [Bx]) rfl (by simp [Bx]) i (source i)
  exact rbx_on source bx inv sel ⟨⟨0x4036a8,0x403928,[]⟩,by simp [Bx],
    by change 0x4036a8 ≤ s.RIP.toNat; rwa [actual],
    by change s.RIP.toNat ≤ 0x403928; rwa [actual],List.nil_prefix⟩

/-- Only the stack-scratch caller of memset is live after the marker read. -/
private theorem scratch_rep {pc : Nat} (ok : LibStores.repTableOK pc 0x402bfc = true)
    (caller : (RecA.live.all fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) ||
      p.chain == [0x40390a]) = true) : OwnStepKeeps RecA pc := by
  intro h s w i u es inv parts _ sel actual on step a q
  rcases LibStores.table_split ok inv parts sel actual step with stack | top
  · exact stack a (.inr (by have := record_start (r := RecA) rfl q; omega))
  · obtain ⟨xs,eq⟩ := chain_of_on caller actual on
    obtain ⟨ys,ne⟩ := LibStores.chain_of_top top
    cases eq.trans ne.symm

set_option maxRecDepth 65536 in
theorem recA_stores (source : ReachedSource) : ∀ pc ∈ RecA.byHand, OwnStepKeeps RecA pc := by
  intro pc mem
  simp only [RecA,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base_store source W4011a0P09.write4037bc (by decide) (by decide) (by decide)
  · exact base_store source W4011a0P09.write4037ca (by decide) (by decide) (by decide)
  · exact base_store source W4011a0P09.write4037ee (by decide) (by decide) (by decide)
  · exact base_store source W4011a0P09.write403812 (by decide) (by decide) (by decide)
  · exact base_store source W4011a0P10.write403874 (by decide) (by decide) (by decide)
  all_goals apply scratch_rep <;> decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
