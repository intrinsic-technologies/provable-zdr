import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
import ProvableZdr.Gate.Proof.Sub.Kept.FdStep

/-! # Loose stores of `BssFdSlotsStep` that miss the descriptor bytes

`SlotLoose.lean`'s two families for `BssFdAddress` (`ACTIVE`, the pipe array
`[0x451080, 0x451098)`, the model descriptor `[0x5510dc, 0x5510e0)`):
* `fdRbxStorePCs`: `rbxStorePCs` without the two descriptor writers `0x40329e` and `0x4033f6`;
  with `rbx = 0x44e040` each store lies below the pipe array, between it and the model
  descriptor, or above it (one kernel check per PC);
* the exit wipe: `rax` in `[0x4510c0, 0x5510dc)`, below the model descriptor. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (ctxOf here_of)

theorem fdRbxStoreOK_keeps {pc : Nat} (ok : fdRbxStoreOK pc = true) : FdStoreKeeps pc := by
  intro h s w i u es inv _ _ active at_ step a addr
  unfold fdRbxStoreOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lo, hi⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.rbx_at _ (Nat.le_refl _) inv (ctxOf s) (here_of active)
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

theorem fd_rbx_stores_keep : ∀ pc ∈ fdRbxStorePCs, FdStoreKeeps pc := fun pc mem =>
  fdRbxStoreOK_keeps (List.all_eq_true.mp fdRbxStores_ok pc mem)

theorem fd_wipe_stores_keep : ∀ pc ∈ wipeStorePCs, FdStoreKeeps pc := by
  intro pc mem h s w i u es inv _ _ active ip step x addr
  exact wipe_stores_frame pc mem inv (wipe_walk inv) active ip step x (fd_outside_wipe addr)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
