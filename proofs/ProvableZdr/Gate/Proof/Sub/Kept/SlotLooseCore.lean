import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore

/-! # Loose stores through the session pointer, source-facts form

`rbxStorePCs` (for `ACTIVE` and the child slot) and `fdRbxStorePCs` (for the descriptor bytes):
measured `k(%rbx)` stores on `gate_phase`'s own frame of `Session.rbxRow`, where
`rbx = 0x44e040` (`Session.Src.rbx_at`), each clear of the bytes by one kernel check per PC
(`rbxStores_ok`, `fdRbxStores_ok`). This file is below `Machine/Invariant.lean`: the keeps
lemmas take `SourceFacts` (`StoreKeepsS`, `FdStoreKeepsS`); `SlotLoose.lean` and `FdLoose.lean`
keep the `Parts` forms. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Census.Prov WriteCensus Sub.Kept
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of)

/-! ## `ACTIVE` and the child slot -/

def rbxStorePCs : List Nat :=
  [0x4012c5, 0x4012d9, 0x4012e7, 0x402976, 0x40297d, 0x402984, 0x40298b, 0x402992, 0x402999,
   0x4029a0, 0x4029a7, 0x4029ae, 0x4029b5, 0x4029bc, 0x4029c3, 0x4029ca, 0x4029d1, 0x4029d8,
   0x4029df, 0x4029e6, 0x4029ed, 0x4029f4, 0x4029fb, 0x402a02, 0x402a09, 0x402a10, 0x402a17,
   0x402a1e, 0x402a25, 0x402a2c, 0x402a33, 0x402a3a, 0x402a41, 0x402a48, 0x402a4f, 0x402a6f,
   0x402a76, 0x402a7d, 0x402a84, 0x402a90, 0x402a9c, 0x402aa8, 0x402ab5, 0x402ac2, 0x402acf,
   0x402adc, 0x402ae9, 0x402af6, 0x402b06, 0x402b16, 0x402b25, 0x402b34, 0x402b43, 0x402b52,
   0x402b5e, 0x402b6a, 0x402b76, 0x402b82, 0x402b8e, 0x402b95, 0x402b9c, 0x402ba3, 0x402baa,
   0x402bb0, 0x402bb6, 0x402bbc, 0x402bc3, 0x402bca, 0x402bd1, 0x402c02, 0x402d4b, 0x402d52,
   0x402d61, 0x402d70, 0x402d77, 0x403216, 0x403227, 0x40322e, 0x403235, 0x40323c, 0x403243,
   0x40324a, 0x403251, 0x403258, 0x40325f, 0x403266, 0x40326d, 0x403274, 0x40327b, 0x403282,
   0x403289, 0x403290, 0x40329e, 0x4032bb, 0x4033f6]

/-- The PC is measured, lies on a span of `gate_phase`'s own frame on `Session.rbxRow`, and its
census entries are `k(%rbx)` stores clear of the slot when `rbx = 0x44e040`. -/
def rbxStoreOK (pc : Nat) : Bool :=
  ReleasePC.reached pc && Session.rbxLive.any (fun p => p.chain.isEmpty && p.has pc) &&
    All.allEntries.all fun row => row.1.toNat != pc ||
      match row.2 with
      | .none => true
      | .regDisp reg disp w =>
          decide (reg = 3) && decide (0x44e040 + disp.toNat + w < 2 ^ 64) &&
            decide (0x44e040 + disp.toNat + w ≤ 0x451098 ∨ 0x4510a0 ≤ 0x44e040 + disp.toNat)
      | _ => false

set_option maxRecDepth 100000 in
theorem rbxStores_ok : rbxStorePCs.all rbxStoreOK = true := by decide +kernel

theorem rbxStoreOK_keepsS {pc : Nat} (ok : rbxStoreOK pc = true) : StoreKeepsS pc := by
  intro h s w i u es inv sf active at_ step a addr
  unfold rbxStoreOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lo, hi⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv sf (ctxOf s) (here_of active)
      ⟨p, pmem, lo, hi, by rw [nil]; exact List.nil_prefix⟩
  obtain ⟨wk, row, spec⟩ := All.writeSpec_of_reached (pc := s.RIP) reach
  have e := List.all_eq_true.mp entries _ row
  simp only [bne_self_eq_false, Bool.false_or] at e
  refine (spec inv active rfl step).1 a ?_
  unfold Sub.MTruncate.ChildSlotAddress at addr
  cases wk with
  | none => exact fun may => may
  | regDisp reg disp wd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨r3, nowrap⟩, miss⟩ := e
    subst r3
    rintro ⟨j, hj, eq⟩
    have g : gpr64 s 3 = 0x44e040 := rb
    rw [g] at eq
    have addrEq : ((0x44e040 : BitVec 64) + disp + BitVec.ofNat 64 j).toNat =
        0x44e040 + disp.toNat + j := by
      have k : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, k]
      omega
    rw [addrEq] at eq
    omega
  | _ => simp at e

theorem rbx_stores_keepS : ∀ pc ∈ rbxStorePCs, StoreKeepsS pc := fun pc mem =>
  rbxStoreOK_keepsS (List.all_eq_true.mp rbxStores_ok pc mem)

/-! ## The descriptor bytes -/

def fdRbxStorePCs : List Nat := rbxStorePCs.filter fun pc => pc != 0x40329e && pc != 0x4033f6

/-- The PC is measured, lies on a span of `gate_phase`'s own frame on `Session.rbxRow`, and its
census entries are `k(%rbx)` stores clear of the descriptor bytes when `rbx = 0x44e040`. -/
def fdRbxStoreOK (pc : Nat) : Bool :=
  ReleasePC.reached pc && Session.rbxLive.any (fun p => p.chain.isEmpty && p.has pc) &&
    All.allEntries.all fun row => row.1.toNat != pc ||
      match row.2 with
      | .none => true
      | .regDisp reg disp w =>
          decide (reg = 3) && decide (0x44e040 + disp.toNat + w < 2 ^ 64) &&
            decide (0x44e040 + disp.toNat + w ≤ 0x451080 ∨
              (0x451098 ≤ 0x44e040 + disp.toNat ∧ 0x44e040 + disp.toNat + w ≤ 0x5510dc) ∨
              0x5510e0 ≤ 0x44e040 + disp.toNat)
      | _ => false

set_option maxRecDepth 100000 in
theorem fdRbxStores_ok : fdRbxStorePCs.all fdRbxStoreOK = true := by decide +kernel

theorem fdRbxStoreOK_keepsS {pc : Nat} (ok : fdRbxStoreOK pc = true) : FdStoreKeepsS pc := by
  intro h s w i u es inv sf active at_ step a addr
  unfold fdRbxStoreOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lo, hi⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv sf (ctxOf s) (here_of active)
      ⟨p, pmem, lo, hi, by rw [nil]; exact List.nil_prefix⟩
  obtain ⟨wk, row, spec⟩ := All.writeSpec_of_reached (pc := s.RIP) reach
  have e := List.all_eq_true.mp entries _ row
  simp only [bne_self_eq_false, Bool.false_or] at e
  refine (spec inv active rfl step).1 a ?_
  unfold BssFdAddress at addr
  cases wk with
  | none => exact fun may => may
  | regDisp reg disp wd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨r3, nowrap⟩, miss⟩ := e
    subst r3
    rintro ⟨j, hj, eq⟩
    have g : gpr64 s 3 = 0x44e040 := rb
    rw [g] at eq
    have addrEq : ((0x44e040 : BitVec 64) + disp + BitVec.ofNat 64 j).toNat =
        0x44e040 + disp.toNat + j := by
      have k : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, k]
      omega
    rw [addrEq] at eq
    omega
  | _ => simp at e

theorem fd_rbx_stores_keepS : ∀ pc ∈ fdRbxStorePCs, FdStoreKeepsS pc := fun pc mem =>
  fdRbxStoreOK_keepsS (List.all_eq_true.mp fdRbxStores_ok pc mem)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
