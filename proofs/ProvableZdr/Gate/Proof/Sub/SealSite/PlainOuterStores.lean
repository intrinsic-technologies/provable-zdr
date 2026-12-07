import ProvableZdr.Gate.Proof.Sub.SealSite.PlainTail
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSteps
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupLoop
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept

/-- All bytes protected in either outer row are at or above the plaintext start. -/
theorem record_start {r : Row} (bytes : r.bytes = recordBytes) {a : Nat}
    (q : r.Q a) : 0x5510f1 ≤ a := by
  obtain ⟨interval, mem, lo, _⟩ := q
  rw [bytes] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact lo

/-- A store through the session base ends before the first plaintext byte. -/
private theorem before_record {r : Row} (bytes : r.bytes = recordBytes) {pc : BitVec 64}
    {disp : BitVec 64} {width : Nat} (spec : WriteSpec pc (.regDisp 3 disp width))
    (bound : 0x44e040 + disp.toNat + width ≤ 0x5510f1)
    (base : ∀ {h s w}, Invariant installed h s w → Parts h s → Control.selected s →
      s.RIP.toNat = pc.toNat → s.regValue .rbx = 0x44e040) : OwnStepKeeps r pc.toNat := by
  intro h s w i u es inv parts _ active at_ _ step a q
  have low := record_start bytes q
  have reg : gpr64 s 3 = 0x44e040 := base inv parts active at_
  apply (spec inv active (BitVec.eq_of_toNat_eq at_) step).1 a
  rintro ⟨j, jlt, rfl⟩
  rw [reg, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at low
  change 0x5510f1 ≤ ((0x44e040 + disp.toNat) % (2 ^ 64) + j % (2 ^ 64)) % (2 ^ 64) at low
  omega

private theorem session_store {pc disp : BitVec 64} {width : Nat}
    (row : pc.toNat ∈ sessionBlock) (listed : (gateTable pc.toNat).isSome)
    (spec : WriteSpec pc (.regDisp 3 disp width))
    (bound : 0x44e040 + disp.toNat + width ≤ 0x5510f1) : OwnStepKeeps F2 pc.toNat := by
  apply before_record (r := F2) rfl spec bound
  intro h s w inv parts active at_
  apply sessionBase_of_table (ctx := ThreadContext.capture s)
  · change s.RIP.toNat ∈ sessionBlock
    rwa [at_]
  · apply parts.table.1 active
    change (gateTable s.RIP.toNat).isSome
    rwa [at_]

set_option maxRecDepth 65536 in
theorem tail_stores : ∀ pc ∈ F2.byHand, OwnStepKeeps F2 pc := by
  intro pc mem
  simp only [F2, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · intro h s w i u es inv parts past active at_ _ step a q
    exact LibStores.cleanup_400487 inv parts past active at_ step a
      (.inr (by have := record_start (r := F2) rfl q; omega))
  · exact @session_store 0x403a81 _ _ (by decide) (by decide +kernel) W4011a0P10.write403a81 (by decide)
  · exact @session_store 0x403a88 _ _ (by decide) (by decide +kernel) W4011a0P10.write403a88 (by decide)
  · exact @session_store 0x403a99 _ _ (by decide) (by decide +kernel) W4011a0P10.write403a99 (by decide)
  · exact @session_store 0x403aaa _ _ (by decide) (by decide +kernel) W4011a0P10.write403aaa (by decide)

private theorem prepare_fd : OwnStepKeeps Prep 0x4033f6 := by
  apply before_record (r := Prep) rfl W4011a0P08.write4033f6 (by decide)
  intro h s w inv _ active at_
  apply Session.rbx_at _ (Nat.le_refl _) inv _ (Pid1Entries.Phase.here_of active)
  exact ⟨⟨0x4032c7, 0x4033f6, []⟩, by simp [Session.rbxRow, Session.rbxLive],
    by change 0x4032c7 ≤ s.RIP.toNat; exact at_ ▸ (by decide),
    by change s.RIP.toNat ≤ 0x4033f6; exact Nat.le_of_eq at_, List.nil_prefix⟩

/-- Only the stack-scratch caller of memset occurs on the prepare row. -/
private theorem prepare_rep {pc : Nat} (ok : LibStores.repTableOK pc 0x402bfc = true)
    (caller : (Prep.live.all fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi)) ||
      p.chain == [0x402c62]) = true) : OwnStepKeeps Prep pc := by
  intro h s w i u es inv parts _ active at_ on step a q
  rcases LibStores.table_split ok inv parts active at_ step with stack | top
  · exact stack a (.inr (by have := record_start (r := Prep) rfl q; omega))
  · obtain ⟨xs, eq⟩ := chain_of_on caller at_ on
    obtain ⟨ys, ne⟩ := LibStores.chain_of_top top
    have same := eq.trans ne.symm
    cases same

set_option maxRecDepth 65536 in
theorem prepare_stores : ∀ pc ∈ Prep.byHand, OwnStepKeeps Prep pc := by
  intro pc mem
  simp only [Prep, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact @prepare_fd
  all_goals apply prepare_rep <;> decide +kernel

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
