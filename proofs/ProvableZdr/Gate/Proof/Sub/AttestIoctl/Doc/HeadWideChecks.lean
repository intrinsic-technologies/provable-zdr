import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadValues

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_quiet)

variable {E : Env} (ok : E.Ok) {h : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (step : Engine.step P x (.run i) = .next y es)

include inv sel step

theorem s_f5a (src : HPos.f5a.holds E x) : Next E .f5f x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f5a inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f5a inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405f5a inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready⟩

theorem s_f8e (src : HPos.f8e.holds E x) : Next E .f91 x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f8e inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f8e inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405f8e inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready⟩

theorem s_f91 (src : HPos.f91.holds E x) : Next E .f95 x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f91 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f91 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405f91 inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready⟩

theorem s_f95 (src : HPos.f95.holds E x) : Next E .f98 x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f95 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f95 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405f95 inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready⟩

theorem s_fcb (src : HPos.fcb.holds E x) : Next E .fd0 x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fcb inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fcb inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405fcb inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready⟩

theorem s_fd0 (src : HPos.fd0.holds E x) : Next E .fd3 x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fd0 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fd0 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, _, ms⟩ := row_step_quiet F405e70.row405fd0 inv.endpoint.refined.machine sel pc step rfl
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready⟩

include ok in
theorem s_fd3 (src : HPos.fd3.holds E x) : Next E .fd7 x y i es := by
  obtain ⟨pc, com, ready⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fd3 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fd3 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fd3 inv.endpoint.refined.machine sel pc step rfl
  have addr := addr_eq ready.2.2.1 24 (by have := ok.dEnd; omega)
  have ld := load8 inv.endpoint.refined.machine sel
    (by rw [addr]; have := ok.stk; have := ok.rd; omega)
    (by rw [addr]; have := ok.dEnd; omega) (addr ▸ ok.strict com.mem)
  have zero : (fl y).ZF = decide ((memLoad x.external (x.regValue .r14 + 24#64) 8 &&&
      (x.regValue .rcx).setWidth 8) = 0) := eff.flags.2.2.2.1
  rw [ld] at zero
  refine ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    OkPreL.of ks (by decide) ms ready, zero.trans ?_⟩
  simp

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
