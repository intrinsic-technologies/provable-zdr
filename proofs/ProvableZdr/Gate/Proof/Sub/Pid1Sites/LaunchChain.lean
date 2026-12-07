import ProvableZdr.Gate.Proof.Sub.Pid1Sites.CleanupControl
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # The call chain at the launch return

At `0x400ecf` in `gate_main`, PID 1's `RSP` is `0x44bfa0` (`rspRange`) and the top live slot is
`RSP + 88 = 0x44bff8` (`topSpec`, `Pid1Chain.visible`). The CALL that pushed that slot ran with
`RSP = 0x44c000`, and among the census CALL rows only `0x40000a` (`_start` calling `gate_main`)
admits that `RSP` (`rootCall_checked`). Its `topSpec` is `.empty`, so no frame lies below it
(`Pid1Chain.linked`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Sites
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open Sub.Pid1Stack

/-- The rows of an RSP table. -/
def rspEntries : RspBST → List (Nat × Nat × Nat)
  | .leaf => []
  | .node k lo hi l r => (k, lo, hi) :: (rspEntries l ++ rspEntries r)

theorem rspEntries_of_lookup {x : Nat} {v : Nat × Nat} :
    ∀ {t : RspBST}, t.lookup x = some v → (x, v.1, v.2) ∈ rspEntries t
  | .leaf, hit => by cases hit
  | .node k lo hi l r, hit => by
    unfold RspBST.lookup at hit
    simp only [rspEntries, List.mem_cons, List.mem_append]
    split at hit
    · exact .inr (.inl (rspEntries_of_lookup hit))
    · split at hit
      · rename_i eq
        cases hit
        exact .inl (by rw [beq_iff_eq.mp eq])
      · exact .inr (.inr (rspEntries_of_lookup hit))

set_option maxRecDepth 65536 in
/-- Among the RSP rows in the BSS stack, only the boot CALL at `0x40000a` admits `0x44c000` and
is a CALL. -/
theorem rootCall_checked :
    (rspEntries (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspTable
        ProvableZdr.Gate.Proof.Sub.Pid1Stack.rspTree)).all (fun e =>
      !(decide (0x408008 ≤ e.2.1) && decide (e.2.1 ≤ 0x44c000) && decide (0x44c000 ≤ e.2.2)) ||
        e.1 == 0xa || (gateCallLength (e.1 + 0x400000)).isNone) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem root_call {c n : Nat} (len : gateCallLength c = some n)
    (lo8 : 0x408008 ≤ (rspIn c).1) (lo : (rspIn c).1 ≤ 0x44c000) (hi : 0x44c000 ≤ (rspIn c).2) :
    c = 0x40000a := by
  unfold rspIn at lo8 lo hi
  cases r : rspRange c with
  | none => rw [r] at lo8; simp at lo8
  | some v =>
    rw [r] at lo8 lo hi
    simp only [Option.getD_some] at lo8 lo hi
    unfold rspRange at r
    split at r
    · rename_i bounds
      have mem := rspEntries_of_lookup r
      have chk := List.all_eq_true.mp rootCall_checked _ mem
      have hb : (decide (0x408008 ≤ v.1) && decide (v.1 ≤ 0x44c000) &&
          decide (0x44c000 ≤ v.2)) = true := by
        rw [decide_eq_true lo8, decide_eq_true lo, decide_eq_true hi]; rfl
      dsimp only at chk
      rw [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at chk
      exact chk.elim (fun k => by omega) (fun none => by
        rw [Nat.sub_add_cancel bounds.1, len] at none
        exact absurd none (by simp))
    · cases r

/-- `LaunchReturnChain`: at `0x400ecf` the sole live frame is the boot CALL at `0x40000a`. -/
theorem launchReturnChain : LaunchReturnChain := by
  intro h s w inv sel ipN
  obtain ⟨_, rspB, chain, _, _⟩ := inv.sourceFacts.extra.pid1Frames
  have scrub := Control.activeContext sel.1 sel.2
  have ripC : (Machine.ThreadContext.capture s).RIP.toNat = 0x400ecf := ipN
  have rsp := (rspB.visible _ scrub).1 0x44bfa0 0x44bfa0
    (by rw [ripC]; decide +kernel)
  have top := chain.visible _ scrub
  unfold TopOk at top
  rw [ripC, show topSpec 0x400ecf = .offs [88] by decide +kernel] at top
  obtain ⟨f, tail, cs, d, dm, slot⟩ := top
  rw [List.mem_singleton] at dm
  subst dm
  have slotV : f.slot.toNat = 0x44bff8 := by rw [slot]; omega
  have mem : f ∈ callStack h := cs ▸ List.mem_cons_self
  have arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1RspBounds pre x.before := by
    intro pre x tail split
    obtain ⟨_, src⟩ := Sub.Kept.inv_split inv split
    exact src.sourceFacts.extra.pid1Frames.2.1
  obtain ⟨rowOk, lo, hi⟩ := frame_source inv arch mem
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
  have lo8 : 0x408008 ≤ (rspIn f.edge.before.RIP.toNat).1 := by
    simp only [callRowOk, Bool.and_eq_true, decide_eq_true_eq] at rowOk
    exact rowOk.1.1.1.1.2
  have slotN : f.slot.toNat = (X86Proofs.stackPtr f.edge.before).toNat - 8 := sub8_toNat (by omega)
  have sp : (X86Proofs.stackPtr f.edge.before).toNat = 0x44c000 := by omega
  have chk := root_call len lo8 (by omega) (by omega)
  have link := chain.linked
  rw [cs] at link
  cases tail with
  | nil => rw [cs]; simp [chainOf, chk]
  | cons g t =>
    obtain ⟨⟨ds, spec, _⟩, _⟩ := link
    have empty : topSpec (callPC f) = .empty := by
      unfold callPC; rw [chk]; decide +kernel
    rw [empty] at spec
    cases spec

end ProvableZdr.Gate.Proof.Sub.Pid1Sites
