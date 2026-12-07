import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include ok inv sel step

theorem s_fe5 (src : HPos.fe5.holds E x) : Next E .fe9 x y i es := by
  obtain ⟨pc, com, ⟨rsp, «slots»⟩, res⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fe5 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fe5 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405fe5 inv.endpoint.refined.machine sel pc step rfl
  have wsp : y.regValue .rsp = E.sp 32 := by
    change stackPtr y = _
    rw [sp, show stackPtr x = x.regValue .rsp from rfl, rsp]
    exact E.sp_add_pos _ (by decide) (by have := ok.stk; omega)
  refine ⟨keep, selected_of_row row sel, rip, ?_, wsp, ?_, ?_⟩ <;> fin

theorem s_fe9 (src : HPos.fe9.holds E x) : Next E .fea x y i es := by
  obtain ⟨pc, com, rsp, ⟨w15, w14, wbx⟩, res⟩ := src
  have := ok.stk
  have := ok.top
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fe9 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fe9 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fe9 inv.endpoint.refined.machine sel pc step rfl
  have got : y.regValue .rbx = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
  rw [rsp, load_at inv.endpoint.refined.machine sel (E.sp_toNat 32) (by omega) (by omega) wbx] at got
  have wsp : y.regValue .rsp = E.sp 24 := by
    change stackPtr y = _
    rw [sp, show stackPtr x = x.regValue .rsp from rfl, rsp]
    exact E.sp_add_pos _ (by decide) (by omega)
  refine ⟨keep, selected_of_row row sel, rip, ?_, wsp, got, ?_, ?_, ?_⟩ <;> fin

theorem s_fea (src : HPos.fea.holds E x) : Next E .fec x y i es := by
  obtain ⟨pc, com, rsp, bx, w15, w14, res⟩ := src
  have := ok.stk
  have := ok.top
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fea inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fea inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fea inv.endpoint.refined.machine sel pc step rfl
  have got : y.regValue .r14 = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
  rw [rsp, load_at inv.endpoint.refined.machine sel (E.sp_toNat 24) (by omega) (by omega) w14] at got
  have wsp : y.regValue .rsp = E.sp 16 := by
    change stackPtr y = _
    rw [sp, show stackPtr x = x.regValue .rsp from rfl, rsp]
    exact E.sp_add_pos _ (by decide) (by omega)
  refine ⟨keep, selected_of_row row sel, rip, ?_, wsp, ?_, got, ?_, ?_⟩ <;> fin

theorem s_fec (src : HPos.fec.holds E x) : Next E .fee x y i es := by
  obtain ⟨pc, com, rsp, bx, r14, w15, res⟩ := src
  have := ok.stk
  have := ok.top
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fec inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fec inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fec inv.endpoint.refined.machine sel pc step rfl
  have got : y.regValue .r15 = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
  rw [rsp, load_at inv.endpoint.refined.machine sel (E.sp_toNat 16) (by omega) (by omega) w15] at got
  have wsp : y.regValue .rsp = E.sp 8 := by
    change stackPtr y = _
    rw [sp, show stackPtr x = x.regValue .rsp from rfl, rsp]
    exact E.sp_add_pos _ (by decide) (by omega)
  refine ⟨keep, selected_of_row row sel, rip, ?_, wsp, ?_, ?_, got, ?_⟩ <;> fin

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head

