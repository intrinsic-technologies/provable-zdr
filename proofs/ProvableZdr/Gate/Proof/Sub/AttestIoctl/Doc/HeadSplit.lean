import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadValues

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include inv sel step

theorem s_e9a (src : HPos.e9a.holds E x) : Next E .e9d x y i es := by
  obtain ⟨pc, com, er, scan, r8⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e9a inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e9a inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e9a inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rbx = ((x.regValue .r8).setWidth 32).setWidth 64 := eff.writes
  have changed : y.regValue .rbx = BitVec.ofNat 64 (E.hd) := by
    rw [wr, r8]
    exact (by decide +kernel : ∀ h : Fin 256, ((BitVec.ofNat 64 (h.val)).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (h.val)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, changed⟩ <;> fin

theorem s_e9d (src : HPos.e9d.holds E x) : Next E .ea0 x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405e9d inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405e9d inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405e9d inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rbx = (((x.regValue .rbx).setWidth 32) >>> 5).setWidth 64 := eff.writes
  have changed : y.regValue .rbx = BitVec.ofNat 64 (E.hd / 32) := by
    rw [wr, bx]
    exact (by decide +kernel : ∀ h : Fin 256, (((BitVec.ofNat 64 (h.val)).setWidth 32) >>> 5).setWidth 64 =
      BitVec.ofNat 64 (h.val / 32)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, changed⟩ <;> fin

theorem s_ea0 (src : HPos.ea0.holds E x) : Next E .ea4 x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ea0 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ea0 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ea0 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .r8 = (((x.regValue .r8).setWidth 32) &&& 31).setWidth 64 := eff.writes
  have changed : y.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) := by
    rw [wr, r8]
    exact (by decide +kernel : ∀ h : Fin 256, (((BitVec.ofNat 64 (h.val)).setWidth 32) &&& 31).setWidth 64 =
      BitVec.ofNat 64 (h.val % 32)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, changed, ?_⟩ <;> fin

theorem s_ee0 (src : HPos.ee0.holds E x) : Next E .ee4 x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, big⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ee0 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ee0 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ee0 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .r8 = (((x.regValue .r8).setWidth 8).setWidth 32).setWidth 64 := eff.writes
  have changed : y.regValue .r8 = BitVec.ofNat 64 (E.hd % 32) := by
    rw [wr, r8]
    exact (by decide +kernel : ∀ h : Fin 256, (((BitVec.ofNat 64 (h.val % 32)).setWidth 8).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (h.val % 32)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, changed, ?_, n7, n6, big⟩ <;> fin

theorem s_ee4 (src : HPos.ee4.holds E x) : Next E .ee8 x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, big⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ee4 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ee4 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ee4 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .r8 = (((x.regValue .r8).setWidth 32) + 0xffffffe8).setWidth 64 := eff.writes
  have changed : y.regValue .r8 = BitVec.ofNat 64 (E.hd % 32 - 24) := by
    rw [wr, r8]
    exact (by decide +kernel : ∀ h : Fin 256, 24 ≤ h.val % 32 → (((BitVec.ofNat 64 (h.val % 32)).setWidth 32) + 0xffffffe8).setWidth 64 =
      BitVec.ofNat 64 (h.val % 32 - 24)) ⟨E.hd, E.at_lt _⟩ big
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, changed, ?_, n7, n6, big⟩ <;> fin

theorem s_ec5 (src : HPos.ec5.holds E x) : Next E .ec9 x y i es := by
  obtain ⟨pc, com, er, hp, pos, r8, seven⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ec5 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ec5 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ec5 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rax = ((x.regValue .r8 + BitVec.ofNat 64 0xffffffffffffffec).setWidth 32).setWidth 64 := eff.writes
  have changed : (y.regValue .rax).setWidth 8 = BitVec.ofNat 8 (E.hd % 32 + 236) := by
    rw [wr, r8]
    exact (by decide +kernel : ∀ h : Fin 256, (((BitVec.ofNat 64 (h.val % 32) + BitVec.ofNat 64 0xffffffffffffffec).setWidth 32).setWidth 64).setWidth 8 =
      BitVec.ofNat 8 (h.val % 32 + 236)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, hp, ?_, ?_, seven, changed⟩ <;> fin

theorem s_ea4 (src : HPos.ea4.holds E x) : Next E .ea7 x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ea4 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ea4 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ea4 inv.endpoint.refined.machine sel pc step rfl
  have raw : (fl y).ZF = (cmpSpec ((x.regValue .rbx).setWidth 32) 7).ZF := eff.flags.2.2.2.1
  have flags : (fl y).ZF = decide (E.hd / 32 = 7) := by
    rw [raw, cmp_zf_eq, bx]
    exact (by decide +kernel : ∀ h : Fin 256,
      decide (((BitVec.ofNat 64 (h.val / 32)).setWidth 32).toNat = (7 : BitVec 32).toNat) =
      decide (h.val / 32 = 7)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, flags⟩ <;> fin

theorem s_ea9 (src : HPos.ea9.holds E x) : Next E .eac x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ea9 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ea9 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ea9 inv.endpoint.refined.machine sel pc step rfl
  have raw : (fl y).ZF = (cmpSpec ((x.regValue .rbx).setWidth 32) 6).ZF := eff.flags.2.2.2.1
  have flags : (fl y).ZF = decide (E.hd / 32 = 6) := by
    rw [raw, cmp_zf_eq, bx]
    exact (by decide +kernel : ∀ h : Fin 256,
      decide (((BitVec.ofNat 64 (h.val / 32)).setWidth 32).toNat = (6 : BitVec 32).toNat) =
      decide (h.val / 32 = 6)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, ?_, flags⟩ <;> fin

theorem s_eb2 (src : HPos.eb2.holds E x) : Next E .eb6 x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405eb2 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405eb2 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405eb2 inv.endpoint.refined.machine sel pc step rfl
  have raw : (fl y).CF = (cmpSpec ((x.regValue .r8).setWidth 8) 24).CF := eff.flags.1
  have flags : (fl y).CF = decide (E.hd % 32 < 24) := by
    rw [raw, cmp_cf_eq, r8]
    exact (by decide +kernel : ∀ h : Fin 256,
      decide (((BitVec.ofNat 64 (h.val % 32)).setWidth 8).toNat < (24 : BitVec 8).toNat) =
      decide (h.val % 32 < 24)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, flags⟩ <;> fin

theorem s_ec9 (src : HPos.ec9.holds E x) : Next E .ecb x y i es := by
  obtain ⟨pc, com, er, hp, pos, r8, seven, al⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ec9 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ec9 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ec9 inv.endpoint.refined.machine sel pc step rfl
  have raw : (fl y).CF = (cmpSpec ((x.regValue .rax).setWidth 8) 3).CF := eff.flags.1
  have flags : (fl y).CF = decide ((E.hd % 32 + 236) % 256 < 3) := by
    rw [raw, cmp_cf_eq, al]
    exact (by decide +kernel : ∀ h : Fin 256,
      decide ((BitVec.ofNat 8 (h.val % 32 + 236)).toNat < (3 : BitVec 8).toNat) =
      decide ((h.val % 32 + 236) % 256 < 3)) ⟨E.hd, E.at_lt _⟩
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, ?_, ?_, ?_, ?_, flags⟩ <;> fin

theorem s_eb8 (src : HPos.eb8.holds E x) : Next E .ebc x y i es := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, sm⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405eb8 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405eb8 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405eb8 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rax = (((x.regValue .r8).setWidth 8).setWidth 32).setWidth 64 := eff.writes
  rw [r8] at wr
  have ax : y.regValue .rax = BitVec.ofNat 64 (E.hd % 32) := wr.trans
    ((by decide +kernel : ∀ h : Fin 256, (((BitVec.ofNat 64 (h.val % 32)).setWidth 8).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (h.val % 32)) ⟨E.hd, E.at_lt _⟩)
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, _, _, _, (ks _ (by decide)).trans bx, ax,
    PosAt.same ms scan.2.1, smallVal scan.1 sm⟩ <;> fin

theorem s_ed9 (src : HPos.ed9.holds E x) : Next E .edb x y i es := by
  obtain ⟨pc, com, er, payload⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ed9 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ed9 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405ed9 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rax = (((x.regValue .rax).setWidth 32) ^^^ (x.regValue .rax).setWidth 32).setWidth 64 := eff.writes
  have al : (y.regValue .rax).setWidth 8 = 0 := by rw [wr]; simp
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, OkSt.same ms payload, al⟩ <;> fin

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
