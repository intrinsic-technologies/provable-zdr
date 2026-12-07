import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census WriteCensus
open Sub.Kept
open Sub.Kept.PhaseSrc (ctxOf here_of)

/-- Check a protected interval against the address of each store through the session pointer. -/
def rbxClearIn (lo hi pc : Nat) : Bool :=
  ReleasePC.reached pc && Session.rbxLive.any (fun p => p.chain.isEmpty && p.has pc) &&
    All.allEntries.all fun row => row.1.toNat != pc ||
      match row.2 with
      | .none => true
      | .regDisp reg disp w =>
          decide (reg = 3) && decide (0x44e040 + disp.toNat + w < 2 ^ 64) &&
            decide (0x44e040 + disp.toNat + w ≤ lo ∨ hi ≤ 0x44e040 + disp.toNat)
      | _ => false

theorem rbxClearIn_keeps {lo hi pc : Nat} (ok : rbxClearIn lo hi pc = true) :
    LibStores.StoreKeepsQS (fun a => lo ≤ a ∧ a < hi) pc := by
  intro h s w i u es inv sf active at_ step a addr
  unfold rbxClearIn at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lower, upper⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv sf (ctxOf s) (here_of active)
      ⟨p, pmem, lower, upper, by rw [nil]; exact List.nil_prefix⟩
  obtain ⟨wk, row, spec⟩ := All.writeSpec_of_reached (pc := s.RIP) reach
  have e := List.all_eq_true.mp entries _ row
  simp only [bne_self_eq_false, Bool.false_or] at e
  refine (spec inv active rfl step).1 a ?_
  change lo ≤ a ∧ a < hi at addr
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

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
