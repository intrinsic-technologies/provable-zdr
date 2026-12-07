import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

set_option hygiene false in
macro "head_row " flow:ident regs:ident effect:ident : tactic => `(tactic|
  (obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := $flow inv sel pc step
   have ks := $regs inv sel (by rw [pc]; rfl) step
   obtain ⟨_, eff, ms⟩ := row_step_quiet $effect inv.endpoint.refined.machine sel pc step rfl))

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include inv sel step

theorem s_l0 (t : TS) (src : (HPos.l0 t).holds E x) : Next E (.l1 t) x y i es := by
  obtain ⟨pc, com, er, long⟩ := src
  cases t
  case' k2 => head_row F405e70.step405f9a Sub.Kept.RegRows.R405e70.reg405f9a F405e70.row405f9a
  case' k4 => head_row F405e70.step405f27 Sub.Kept.RegRows.R405e70.reg405f27 F405e70.row405f27
  case' k8 => head_row F405e70.step405f61 Sub.Kept.RegRows.R405e70.reg405f61 F405e70.row405f61
  all_goals
    have wr : y.regValue .r15 = x.regValue .rdi := eff.writes
    exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
      Er.of (ks _ (by decide)) (ks _ (by decide)) ms er, Long.of (ks _ (by decide)) ms long, wr.trans er.2⟩

theorem s_l1 (t : TS) (src : (HPos.l1 t).holds E x) : Next E (.l2 t) x y i es := by
  obtain ⟨pc, com, ⟨body, di⟩, long, r15⟩ := src
  cases t
  case' k2 => head_row F405e70.step405f9d Sub.Kept.RegRows.R405e70.reg405f9d F405e70.row405f9d
  case' k4 => head_row F405e70.step405f2a Sub.Kept.RegRows.R405e70.reg405f2a F405e70.row405f2a
  case' k8 => head_row F405e70.step405f64 Sub.Kept.RegRows.R405e70.reg405f64 F405e70.row405f64
  all_goals
    have wr : y.regValue .rdi = x.regValue .rsp := eff.writes
    exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), Body.of (ks _ (by decide)) ms body,
      Long.of (ks _ (by decide)) ms long, (ks .r15 (by decide)).trans r15, wr.trans body.1⟩

theorem s_l2 (t : TS) (src : (HPos.l2 t).holds E x) : Next E (.l3 t) x y i es := by
  obtain ⟨pc, com, body, long, r15, di⟩ := src
  cases t
  case' k2 => head_row F405e70.step405fa0 Sub.Kept.RegRows.R405e70.reg405fa0 F405e70.row405fa0
  case' k4 => head_row F405e70.step405f2d Sub.Kept.RegRows.R405e70.reg405f2d F405e70.row405f2d
  case' k8 => head_row F405e70.step405f67 Sub.Kept.RegRows.R405e70.reg405f67 F405e70.row405f67
  all_goals
    exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), Body.of (ks _ (by decide)) ms body,
      Long.of (ks _ (by decide)) ms long, (ks .r15 (by decide)).trans r15, (ks .rdi (by decide)).trans di, eff.writes⟩

theorem s_l3 (t : TS) (src : (HPos.l3 t).holds E x) : Next E (.lc t) x y i es := by
  obtain ⟨pc, com, body, long, r15, di, dx⟩ := src
  cases t
  case' k2 => head_row F405e70.step405fa5 Sub.Kept.RegRows.R405e70.reg405fa5 F405e70.row405fa5
  case' k4 => head_row F405e70.step405f32 Sub.Kept.RegRows.R405e70.reg405f32 F405e70.row405f32
  case' k8 => head_row F405e70.step405f6c Sub.Kept.RegRows.R405e70.reg405f6c F405e70.row405f6c
  all_goals
    have wr : y.regValue .r14 = x.regValue .rsi := eff.writes
    exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem), Body.of (ks _ (by decide)) ms body,
      Long.of (ks _ (by decide)) ms long, (ks .r15 (by decide)).trans r15, (ks .rdi (by decide)).trans di, (ks .rdx (by decide)).trans dx, wr.trans com.rsi⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
