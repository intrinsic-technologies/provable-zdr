import ProvableZdr.Gate.Proof.Sub.Kept.WipeStoreCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlot
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry

/-! # Loose stores of `ChildSlot` that miss the slot

Two families of `slotLoosePCs`, each a `StoreKeeps` (the body of `SlotLooseStores`):
* `rbxStorePCs`: 95 stores `k(%rbx)` of `gate_phase` on `Session.rbxRow`'s spans of its own
  frame. There `rbx = 0x44e040` (`Session.rbx_at`), so each writes `0x44e040 + k ..`, clear of
  `0x44e001` and of `[0x451098, 0x4510a0)` (one kernel check per PC, `rbxStoreOK`);
* `wipeStorePCs`: the exit wipe `0x4013c0`, `0x4013d0 .. 0x4013eb`. The walk
  (`Pid1Entries.Wipe`, over `walkPremises`) puts `rax` in `[0x4510c0, 0x5510dc)` there. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Census.Prov WriteCensus Sub.Kept
open Pid1Entries.Phase (ctxOf here_of)

/-- One loose store keeps `ACTIVE` and the child slot. -/
def StoreKeeps (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a

/-! ## Stores through the session pointer -/

theorem rbxStoreOK_keeps {pc : Nat} (ok : rbxStoreOK pc = true) : StoreKeeps pc := by
  intro h s w i u es inv _ _ active at_ step a addr
  unfold rbxStoreOK at ok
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

theorem rbx_stores_keep : ∀ pc ∈ rbxStorePCs, StoreKeeps pc := fun pc mem =>
  rbxStoreOK_keeps (List.all_eq_true.mp rbxStores_ok pc mem)

/-! ## The exit wipe -/

/-- The exit-wipe walk at every reachable state. -/
theorem wipe_walk {h s w} (inv : Invariant installed h s w) :
    Pid1Entries.Wipe.Inv Pid1Entries.Wipe.postTable s :=
  Pid1Entries.Wipe.inv_of_ok Pid1Entries.walkPremises Pid1Entries.Wipe.postTable
    Pid1Entries.Wipe.postSrc
    (Pid1Entries.Wipe.postSteps (Pid1Entries.Phase.atCont_of
      (Pid1Entries.Wipe.atCall_of Pid1Entries.walkPremises Pid1Entries.Phase.rbxExit)))
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
      ProvableZdr.Gate.Proof.Pid1Entries.Wipe.postSweep)
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
      ProvableZdr.Gate.Proof.Pid1Entries.Wipe.postCalls)
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe
      ProvableZdr.Gate.Proof.Pid1Entries.Wipe.postOk) inv

theorem wipe_stores_keep : ∀ pc ∈ wipeStorePCs, StoreKeeps pc := by
  intro pc mem h s w i u es inv _ _ active ip step x addr
  exact wipe_stores_frame pc mem inv (wipe_walk inv) active ip step x (child_outside_wipe addr)

end ProvableZdr.Gate.Proof.Sub.Kept.SlotLoose
