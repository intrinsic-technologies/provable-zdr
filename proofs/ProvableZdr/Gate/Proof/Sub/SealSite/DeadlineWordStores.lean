import ProvableZdr.Gate.Proof.Sub.Kept.CleanupLoop
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineSnapshot
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainScratch
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordOperands

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Plain
set_option maxRecDepth 100000

/-- Every saved deadline word lies between the cleanup wait status and the read scratch. -/
def StackWord (r : Row) : Prop := ∀ a, r.Q a → 0x4479a0 ≤ a ∧ a < 0x447ba8

private theorem stackWord_of_interval {r : Row} {l u : Nat} (bytes : r.bytes = [(l,u)])
    (lo : 0x4479a0 ≤ l) (hi : u ≤ 0x447ba8) : StackWord r := by
  rintro a ⟨b,mem,l₁,u₁⟩
  rw [bytes] at mem
  cases List.mem_singleton.mp mem
  exact ⟨Nat.le_trans lo l₁, Nat.lt_of_lt_of_le u₁ hi⟩

theorem stackedR12_word : StackWord stackedR12 := stackWord_of_interval rfl (by decide) (by decide)
theorem stackedHigh_word : StackWord stackedHigh := stackWord_of_interval rfl (by decide) (by decide)
theorem spilledHigh_word : StackWord spilledHigh := stackWord_of_interval rfl (by decide) (by decide)

theorem cleanupStore {r} (bounds : StackWord r) : OwnStepKeeps r 0x400487 := by
  intro h s w i u es inv parts past sel pc on run a q
  exact LibStores.cleanup_400487 inv parts past sel pc run a (.inl (by have := (bounds a q).2; omega))

private theorem childSlot_store (source : ReachedSource) : OwnStepKeeps spilledHigh 0x403874 := by
  intro h s w i u es inv parts past sel pc on run a q
  have bx : RowHolds Bx := fun j => Row.holds_regs_src Bx Bx_closed (by simp [Bx]) rfl (by simp [Bx]) j (source j)
  have reg : gpr64 s 3 = 0x44e040 := rbx_on source bx inv sel ⟨⟨0x4036a8,0x403928,[]⟩,by simp [Bx],
    by change 0x4036a8 ≤ s.RIP.toNat; rw [pc]; decide,
    by change s.RIP.toNat ≤ 0x403928; rw [pc]; decide,List.nil_prefix⟩
  have hi := (spilledHigh_word a q).2
  apply (W4011a0P10.write403874 inv sel (BitVec.eq_of_toNat_eq pc) run).1 a
  rintro ⟨j,lt,rfl⟩
  rw [reg,BitVec.toNat_add,BitVec.toNat_ofNat] at hi
  change (0x451098 + j % (2^64)) % (2^64) < 0x447ba8 at hi
  omega

private theorem scratch_store (source : ReachedSource) {pc : BitVec 64} {width : Nat}
    (spec : WriteSpec pc (.rep width)) (small : width ≤ 8) (member : pc.toNat ∈ [0x406704,0x406709,0x40670f])
    (caller : spilledHigh.live.all (fun p => !(decide (p.lo ≤ pc.toNat) && decide (pc.toNat ≤ p.hi)) ||
      p.chain == [0x40390a]) = true) : OwnStepKeeps spilledHigh pc.toNat := by
  intro h s w i u es inv _ _ sel atPC on run a q
  have touching := (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.PlainScratch
    ProvableZdr.Gate.Proof.Sub.SealSite.Plain.scratch_lower) source inv sel (atPC ▸ member) (chain_of_on caller atPC on)
  refine (spec inv sel (BitVec.toNat_inj.mp atPC) run).1 a ?_
  intro may
  have bounds := spilledHigh_word a q
  rcases LibStores.rep_addr touching small may with below | above <;> omega

theorem spilledHigh_stores (source : ReachedSource) : ∀ pc ∈ spilledHigh.byHand, OwnStepKeeps spilledHigh pc := by
  intro pc mem
  simp only [spilledHigh,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact cleanupStore spilledHigh_word
  · exact childSlot_store source
  · exact scratch_store source SpecialRows.w406704 (by decide) (by decide) (by decide +kernel)
  · exact scratch_store source SpecialRows.w406709 (by decide) (by decide) (by decide +kernel)
  · exact scratch_store source SpecialRows.w40670f (by decide) (by decide) (by decide +kernel)

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
