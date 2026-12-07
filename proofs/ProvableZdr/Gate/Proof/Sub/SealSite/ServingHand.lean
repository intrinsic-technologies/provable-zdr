import ProvableZdr.Gate.Proof.Sub.SealSite.ServingRow
import ProvableZdr.Gate.Proof.Sub.SealSite.ServCalls
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupLoop
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P06
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08

/-! # `servRow`'s stores by hand, its call buffers and its dead spans

* `serv_hand`: the seven `byHand` stores keep the serving bytes. `0x402c02` and `0x4033f6` store
  through `rbx = 0x44e040` (`Session.rbx_at`) at `0x5510f1` and `0x451084`; `memset`'s three
  `rep stos` keep `LibStores.RepClear`, which holds the serving bytes (`LibStores.rep_keeps`);
  `Request::cleanup` stores at `0x451098` (`0x40042e`, as `LibStores.cleanup_40042e`) and in the
  pipe pair `[0x451080, 0x451098)` (`0x400487`, `LibStores.cleanup_400487`).
* `serv_calls`: the copy-out of every PID-1 call misses the serving bytes (`ServCalls.servIssue`,
  premise `SlotCalls.OutputSpill`); the row has no crypto call.
* `serv_never`: the dead spans are the other arms of `gate_phase` (`otherArms_never`). -/

namespace ProvableZdr.Gate.Proof
namespace Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (here_of)
open ServCalls (Served)

theorem serv_Q : servRow.Q = Served := by
  funext a; apply propext; simp [Row.Q, servRow, Served]

theorem served_rep {a : Nat} (q : Served a) : LibStores.RepClear a := by
  unfold Served at q; unfold LibStores.RepClear; omega

theorem own_of_store {pc : Nat} (k : LibStores.StoreKeepsQ Served pc) : OwnStepKeeps servRow pc := by
  intro h s w i u es inv parts past sel at_ _ step a q
  rw [serv_Q] at q
  exact k inv parts past sel at_ step a q

/-- `mov DWORD PTR [rbx+0x1030b1], imm` writes `[0x5510f1, 0x5510f5)`. -/
theorem store402c02 : LibStores.StoreKeepsQ Served 0x402c02 := by
  intro h s w i u es inv _ _ active at_ step a q
  have rb : s.regValue .rbx = 0x44e040 :=
    Session.rbx_at _ (Nat.le_refl _) inv _ (here_of active)
      ⟨⟨0x402bdf, 0x4030d6, []⟩, by simp [Session.rbxRow, Session.rbxLive], by show 0x402bdf ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
  refine (W4011a0P06.write402c02 inv active (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jlt, rfl⟩
  have g : gpr64 s 3 = 0x44e040 := rb
  rw [g] at q
  unfold Served at q
  have e : ((0x44e040 : BitVec 64) + 0x1030b1 + BitVec.ofNat 64 j).toNat = 0x5510f1 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ((0x44e040 : BitVec 64) + 0x1030b1).toNat = 0x5510f1 := by decide
    rw [this]
    omega
  rw [e] at q
  omega

/-- `mov DWORD PTR [rbx+0x3044], …` writes `[0x451084, 0x451088)`. -/
theorem store4033f6 : LibStores.StoreKeepsQ Served 0x4033f6 := by
  intro h s w i u es inv _ _ active at_ step a q
  have rb : s.regValue .rbx = 0x44e040 :=
    Session.rbx_at _ (Nat.le_refl _) inv _ (here_of active)
      ⟨⟨0x4032c7, 0x4033f6, []⟩, by simp [Session.rbxRow, Session.rbxLive], by show 0x4032c7 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x4033f6; omega, List.nil_prefix⟩
  refine (W4011a0P08.write4033f6 inv active (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jlt, rfl⟩
  have g : gpr64 s 3 = 0x44e040 := rb
  rw [g] at q
  unfold Served at q
  have e : ((0x44e040 : BitVec 64) + 0x3044 + BitVec.ofNat 64 j).toNat = 0x451084 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ((0x44e040 : BitVec 64) + 0x3044).toNat = 0x451084 := by decide
    rw [this]
    omega
  rw [e] at q
  omega

/-- Copy of `LibStores.cleanup_40042e` for the serving bytes: `movq $0,0x18(%rbp)` writes
`[0x451098, 0x4510a0)`. -/
theorem store40042e : LibStores.StoreKeepsQ Served 0x40042e := by
  intro h s w i u es inv _ _ active at_ step a q
  have rb := LibStores.rbp_body inv active (by omega) (by omega)
  refine (W400400.write40042e inv active (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jlt, rfl⟩
  have g : gpr64 s 5 = 0x451080 := rb
  rw [g] at q
  unfold Served at q
  have e : ((0x451080 : BitVec 64) + 0x18 + BitVec.ofNat 64 j).toNat = 0x451098 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ((0x451080 : BitVec 64) + 0x18).toNat = 0x451098 := by decide
    rw [this]
    omega
  rw [e] at q
  omega

theorem serv_hand : ∀ pc ∈ servRow.byHand, OwnStepKeeps servRow pc := by
  intro pc mem
  have rep : ∀ pc ∈ LibStores.repStorePCs, OwnStepKeeps servRow pc := fun pc m =>
    @own_of_store _ (LibStores.keepsQ_mono (fun _ => served_rep) (LibStores.rep_keeps pc m))
  simp only [servRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @own_of_store _ store402c02
  · exact @own_of_store _ store4033f6
  · exact @rep _ (by decide)
  · exact @rep _ (by decide)
  · exact @rep _ (by decide)
  · exact @own_of_store _ store40042e
  · exact @own_of_store _ (LibStores.keepsQ_mono (fun a q => by unfold Served at q; omega)
      LibStores.cleanup_400487)

/-! ### Call buffers and dead spans -/

theorem serv_noCrypto : servRow.live.all Pid1Entries.Phase.noCrypto = true := by decide +kernel

theorem serv_calls (spill : SlotCalls.OutputSpill) : ∀ p ∈ servRow.live, CallMisses servRow p := by
  intro p mem
  have ops : SlotCalls.Operands := ⟨SlotCalls.ioctlRbx, spill⟩
  have nc : Pid1Entries.Phase.noCrypto p = true := List.all_eq_true.mp serv_noCrypto p mem
  exact {
    pending := fun inv _ call _ => by
      rw [serv_Q]
      exact CallsCarrier.pendingCall_q (ServCalls.servIssue ops) inv inv.sourceFacts call
    blocked := fun inv _ _ _ _ found phase _ => by
      rw [serv_Q]
      exact CallsCarrier.blocked_q (ServCalls.servIssue ops) inv inv.sourceFacts found phase
    crypto := fun _ _ call on => (Pid1Entries.Phase.crypto_off nc call on).elim }

theorem serv_never : ∀ p ∈ servRow.dead, Never p := by
  intro p mem h s w inv parts past ctx here on
  exact otherArms_never inv parts past here ⟨p, mem, on⟩

end Sub.SealSite
end ProvableZdr.Gate.Proof
