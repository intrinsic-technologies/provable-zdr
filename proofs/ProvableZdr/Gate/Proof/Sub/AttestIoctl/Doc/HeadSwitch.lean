import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadSplit
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Special

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include inv sel step

theorem s_ee8 (src : HPos.ee8.holds E x) : Next E .eec x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, wide⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ee8 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ee8 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ee8 inv.endpoint.refined.machine sel pc step rfl
  have cf : (fl y).CF = (cmpSpec ((x.regValue .r8).setWidth 32) 3).CF := eff.flags.1
  have zf : (fl y).ZF = (cmpSpec ((x.regValue .r8).setWidth 32) 3).ZF := eff.flags.2.2.2.1
  have flags : condHolds 7 (fl y) = decide (3 < E.hd % 32 - 24) := by
    rw [AttestEnc.condHolds_7, cf, zf, cmp_cf_eq, cmp_zf_eq, r8]
    exact (by decide +kernel : ∀ h : Fin 256,
      (!(decide (((BitVec.ofNat 64 (h.val%32-24)).setWidth 32).toNat < (3 : BitVec 32).toNat) ||
        decide (((BitVec.ofNat 64 (h.val%32-24)).setWidth 32).toNat = (3 : BitVec 32).toNat))) =
        decide (3 < h.val%32-24)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, n7, n6, wide, flags⟩ <;> fin

/-- The four read-only jump-table entries select one-, two-, four- and eight-byte arguments. -/
theorem s_ef2 (src : HPos.ef2.holds E x) :
    Next E .efa x y i es ∨ ∃ t : TS, Next E (.l0 t) x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, lo, hi⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _, dest⟩ := Census.SpecialRows.step405ef2 inv sel pc step
  have ks := Sub.Kept.RegRows.Special.reg405ef2 inv sel (by rw [pc]; rfl) step
  have ms := fun z => (WriteCensus.SpecialRows.w405ef2 inv sel pc step).1 z (fun bad => bad)
  have idx : (GateJumpTable.panicFormat.index x).toNat = E.hd%32-24 := by
    change (x.regValue .r8).toNat = _
    rw [r8, toNat_ofNat_lt (by omega)]
  have rip := (dest (by rw [idx]; change E.hd%32-24 < 4; omega)).1
  rw [idx] at rip
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  have scanY := Scan.of ks (by decide) ms scan
  have bxY := (ks .rbx (by decide)).trans bx
  have on := selected_of_row row sel
  rcases (by omega : E.hd%32 = 24 ∨ E.hd%32 = 25 ∨ E.hd%32 = 26 ∨ E.hd%32 = 27)
    with ai | ai | ai | ai
  · rw [ai] at rip
    exact .inl ⟨keep, on, rip.trans (by decide +kernel), comY, erY, scanY, bxY, n7, n6, ai⟩
  · rw [ai] at rip
    exact .inr ⟨.k2, keep, on, rip.trans (by decide +kernel), comY, erY,
      scanY.1, scanY.2.1, bxY, ai, n6, n7⟩
  · rw [ai] at rip
    exact .inr ⟨.k4, keep, on, rip.trans (by decide +kernel), comY, erY,
      scanY.1, scanY.2.1, bxY, ai, n6, n7⟩
  · rw [ai] at rip
    exact .inr ⟨.k8, keep, on, rip.trans (by decide +kernel), comY, erY,
      scanY.1, scanY.2.1, bxY, ai, n6, n7⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
