import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsKeySpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsReadyResult

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup
open Census.Prov WriteCensus Sub.Kept

set_option maxRecDepth 100000

theorem keyBounds {a} (q : weightsKeys.Q a) : 0x451060 ≤ a ∧ a < 0x451080 := by
  obtain ⟨p, mem, lo, hi⟩ := q
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨lo, hi⟩

/-- The two scrub loops address bytes above the key slots. The unrolled loops need eight
bytes of headroom even on the last iteration. -/
private theorem mainPointer (apart : PhaseSaveApart) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ SlotLoops.scrubPCs 0x400dca) :
    0x4510c0 ≤ (gpr64 s 1).toNat ∧ (gpr64 s 1).toNat + 8 < 2^64 := by
  have pos : s.RIP.toNat = 0x400dda ∨ 0x400df2 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x400e0d :=
    List.all_eq_true.mp (by decide : (SlotLoops.scrubPCs 0x400dca).all
      (fun n => decide (n = 0x400dda ∨ 0x400df2 ≤ n ∧ n ≤ 0x400e0d)) = true) _ pc |>
      of_decide_eq_true
  change 0x4510c0 ≤ (s.regValue .rcx).toNat ∧ (s.regValue .rcx).toNat + 8 < 2^64
  have F := SlotLoops.scrub_400dca apart
  rcases pos with atTail | ⟨lo,hi⟩
  · obtain ⟨_, sum, _, rem⟩ := SlotLoops.a_at F inv sel atTail
    omega
  · obtain ⟨low, high, _⟩ := SlotLoops.c_at F inv sel lo hi
    have endBound := (s.regValue .rdx).isLt
    omega

private theorem exitPointer {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ SlotLoose.wipeStorePCs) :
    0x4510c0 ≤ (gpr64 s 0).toNat ∧ (gpr64 s 0).toNat + 8 < 2^64 := by
  have clause := SlotLoose.wipe_walk inv (Phase.ctxOf s) (Control.activeContext sel.1 sel.2)
  have shapes := List.all_eq_true.mp (by decide : SlotLoose.wipeStorePCs.all (fun n =>
    decide (Wipe.postTable.lookup n = some (.reg .tail) ∨ Wipe.postTable.lookup n = some (.reg .word))) = true) _ pc
  change 0x4510c0 ≤ (Wipe.vals (Phase.ctxOf s)).a ∧ (Wipe.vals (Phase.ctxOf s)).a + 8 < 2^64
  rcases of_decide_eq_true shapes with tl | wd
  · obtain ⟨low, bound⟩ := SlotLoose.tailLow _ (Wipe.source tl clause)
    omega
  · obtain ⟨low, bound⟩ := SlotLoose.wordLow 7 (by decide) _ (Wipe.source wd clause)
    omega

private def regKeyOK (pc : Nat) : Bool :=
  ReleasePC.reached pc && All.allEntries.all fun row => row.1.toNat != pc ||
    match row.2 with
    | .regDisp reg disp wd =>
      if pc < 0x401000 then decide (reg = 1 ∧ disp.toNat + wd ≤ 8)
      else if pc < 0x402000 then decide (reg = 0 ∧ disp.toNat + wd ≤ 8)
      else decide (reg = 3 ∧ 0x451080 ≤ 0x44e040 + disp.toNat ∧ 0x44e040 + disp.toNat + wd < 2^64)
    | _ => false

private theorem keyStoreGroups : weightsKeys.byHand.all (fun pc => LibStores.repStorePCs.contains pc ||
    (regKeyOK pc && (if pc < 0x401000 then (SlotLoops.scrubPCs 0x400dca).contains pc
      else if pc < 0x402000 then SlotLoose.wipeStorePCs.contains pc
      else decide (0x403216 ≤ pc ∧ pc ≤ 0x4032bb)))) = true := by decide +kernel

/-- Every instruction which needed a manual range proof preserves the key slots. -/
theorem keyStores (apart : PhaseSaveApart) : ∀ pc ∈ weightsKeys.byHand, OwnStepKeeps weightsKeys pc := by
  intro pc mem h s w i u es inv parts past sel ip _ run a q
  have group := List.all_eq_true.mp keyStoreGroups _ mem
  rw [Bool.or_eq_true] at group
  rcases group with lib | reg
  · have bound := keyBounds q
    exact LibStores.rep_keeps pc (List.contains_iff_mem.mp lib) inv parts past sel ip run a
      ⟨by omega, by omega, .inr (by omega)⟩
  rw [Bool.and_eq_true] at reg
  obtain ⟨ok, group⟩ := reg
  unfold regKeyOK at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨reached, rows⟩ := ok
  subst pc
  obtain ⟨kind, member, spec⟩ := All.writeSpec_of_reached (pc := s.RIP) reached
  have checked := List.all_eq_true.mp rows _ member
  simp only [bne_self_eq_false, Bool.false_or] at checked
  cases kind with
  | regDisp reg disp wd =>
    have base : 0x451080 ≤ (gpr64 s reg).toNat + disp.toNat ∧
        (gpr64 s reg).toNat + disp.toNat + wd < 2^64 := by
      change (if s.RIP.toNat < 0x401000 then decide (reg = 1 ∧ disp.toNat + wd ≤ 8)
        else if s.RIP.toNat < 0x402000 then decide (reg = 0 ∧ disp.toNat + wd ≤ 8)
        else decide (reg = 3 ∧ 0x451080 ≤ 0x44e040 + disp.toNat ∧ 0x44e040 + disp.toNat + wd < 2^64)) = true at checked
      split at checked
      · rename_i main
        simp only [ite_eq_left main] at group
        obtain ⟨rfl, small⟩ := of_decide_eq_true checked
        have := mainPointer apart inv sel (List.contains_iff_mem.mp group)
        omega
      · rename_i afterMain
        simp only [ite_eq_right afterMain] at group
        split at checked
        · rename_i exit
          simp only [ite_eq_left exit] at group
          obtain ⟨rfl, small⟩ := of_decide_eq_true checked
          have := exitPointer inv sel (List.contains_iff_mem.mp group)
          omega
        · rename_i session
          simp only [ite_eq_right session, decide_eq_true_eq] at group
          obtain ⟨rfl, lower, upper⟩ := of_decide_eq_true checked
          have rb : gpr64 s 3 = 0x44e040 :=
            Session.rbx_session inv sel (lo := 0x403111) (hi := 0x4032bb) (by decide +kernel) (by omega) group.2
          rw [rb]
          exact ⟨lower, upper⟩
    apply (spec inv sel rfl run).1 a
    rintro ⟨j, hj, eq⟩
    have exactAddr : (gpr64 s reg + disp).toNat = (gpr64 s reg).toNat + disp.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [add_toNat_of_lt (by rw [exactAddr]; omega), exactAddr] at eq
    have := keyBounds q
    omega
  | _ => contradiction

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
