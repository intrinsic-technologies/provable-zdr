import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxPost
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWrite

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include ok inv sel step

theorem s_f1e (src : HPos.f1e.holds E x) : Next E .f22 x y i es := by
  obtain ⟨pc, com, body, rdi⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f1e inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f1e inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405f1e inv sel pc step).1
  have out : OutWrite E x y 1 1 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  exact ⟨keep, on, rip, comY, bodyY, (ks _ (by decide)).trans rdi⟩

theorem s_fdd (src : HPos.fdd.holds E x) : Next E .fe1 x y i es := by
  obtain ⟨pc, com, body, rdi⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fdd inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fdd inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405fdd inv sel pc step).1
  have out : OutWrite E x y 1 1 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  exact ⟨keep, on, rip, comY, bodyY, (ks _ (by decide)).trans rdi⟩

omit ok in
theorem s_fe1 (src : HPos.fe1.holds E x) : Next E .fe3 x y i es := by
  obtain ⟨pc, com, er⟩ := src
  obtain ⟨row, ⟨sp, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fe1 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fe1 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fe1 inv.endpoint.refined.machine sel pc step rfl
  have wr : y.regValue .rax = mergeGPR 8 1 (x.regValue .rax) := eff.writes
  have al : (y.regValue .rax).setWidth 8 = 1 := by rw [wr, MapMaxDraft.low_mov8]
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    Er.of (ks _ (by decide)) (ks _ (by decide)) ms er, .inr al⟩

include my

theorem s_ebc (src : HPos.ebc.holds E x) : Next E .ebf x y i es := by
  obtain ⟨pc, com, ⟨body, rdi⟩, ⟨m, v, q, bx, ax, pos, spec⟩⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ebc inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ebc inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405ebc inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405ebc inv.endpoint.refined.machine sel pc step
  have out : OutWrite E x y 8 1 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  have := ok.stk
  have := ok.ro
  have := ok.oEnd
  have addr := addr_eq rdi 8 (by omega)
  have wr : memLoad y.external (x.regValue .rdi + BitVec.ofNat 64 8) 8 = (x.regValue .rbx).setWidth 8 := eff.writes
  have val := stored_byte my on wr (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr, bx] at val
  have major : Control.gateByte y (E.o+8) = some (UInt8.ofNat m) := by
    simpa [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd, Nat.mod_eq_of_lt spec.2.2.2] using val
  exact ⟨keep, on, rip, comY, ⟨bodyY, (ks _ (by decide)).trans rdi⟩,
    m, v, q, (ks _ (by decide)).trans ax, major, out.posAt (by decide) ok pos, spec⟩

theorem s_ebf (src : HPos.ebf.holds E x) : Next E .ec3 x y i es := by
  obtain ⟨pc, com, ⟨body, rdi⟩, ⟨m, v, q, ax, major, pos, spec⟩⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ebf inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ebf inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405ebf inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405ebf inv.endpoint.refined.machine sel pc step
  have out : OutWrite E x y 16 8 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  have := ok.stk
  have := ok.ro
  have := ok.oEnd
  have addr := addr_eq rdi 16 (by omega)
  have wr : memLoad y.external (x.regValue .rdi + BitVec.ofNat 64 16) 64 = x.regValue .rax := eff.writes
  have val := stored_word my on wr (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr, ax] at val
  exact ⟨keep, on, rip, comY, ⟨bodyY, (ks _ (by decide)).trans rdi⟩, m, v, q,
    (out _ (by omega)).trans major, val, out.posAt (by decide) ok pos, spec⟩

theorem s_ed1 (src : HPos.ed1.holds E x) : Next E .ed5 x y i es := by
  obtain ⟨pc, com, ⟨body, rdi⟩, hp, pos, r8, seven, lo, hi⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ed1 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ed1 inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405ed1 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405ed1 inv.endpoint.refined.machine sel pc step
  have out : OutWrite E x y 8 1 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  have := ok.stk
  have := ok.ro
  have := ok.oEnd
  have addr := addr_eq rdi 8 (by omega)
  have wr : memLoad y.external (x.regValue .rdi + BitVec.ofNat 64 8) 8 = 7 := eff.writes
  have val := stored_byte my on wr (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr] at val
  exact ⟨keep, on, rip, comY, ⟨bodyY, (ks _ (by decide)).trans rdi⟩, hp,
    out.posAt (by decide) ok pos, (ks _ (by decide)).trans r8, seven, lo, hi, val⟩

theorem s_ed5 (src : HPos.ed5.holds E x) : Next E .ed9 x y i es := by
  obtain ⟨pc, com, ⟨body, rdi⟩, hp, pos, r8, seven, lo, hi, major⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405ed5 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405ed5 inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405ed5 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405ed5 inv.endpoint.refined.machine sel pc step
  have out : OutWrite E x y 16 8 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  have := ok.stk
  have := ok.ro
  have := ok.oEnd
  have addr := addr_eq rdi 16 (by omega)
  have wr : memLoad y.external (x.regValue .rdi + BitVec.ofNat 64 16) 64 = x.regValue .r8 := eff.writes
  have val := stored_word my on wr (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr, r8] at val
  refine ⟨keep, on, rip, comY, ⟨bodyY, (ks _ (by decide)).trans rdi⟩,
    7, E.hd % 32, E.pos+1, (out _ (by omega)).trans major, val,
    out.posAt (by decide) ok pos, (fun hm => by omega), by omega, by omega, by decide⟩

theorem s_fe3 (src : HPos.fe3.holds E x) : Next E .fe5 x y i es := by
  obtain ⟨pc, com, ⟨body, rdi⟩, status⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fe3 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fe3 inv sel (by rw [pc]; rfl) step
  have write := (W405e70.write405fe3 inv sel pc step).1
  obtain ⟨_, eff, _, _⟩ := row_step_mem F405e70.row405fe3 inv.endpoint.refined.machine sel pc step
  have out : OutWrite E x y 0 1 := outWrite_of_reg ok (r := 7) (by decide) rdi write
  have on := selected_of_row row sel
  have comY := Com.of ks (by decide) com (out.mem (by decide) com.mem)
  have bodyY := out.body ok (ks _ (by decide)) body
  have := ok.stk
  have := ok.ro
  have := ok.oEnd
  have addr := addr_eq rdi 0 (by omega)
  have wr : memLoad y.external (x.regValue .rdi + BitVec.ofNat 64 0) 8 = (x.regValue .rax).setWidth 8 := eff.writes
  have val := stored_byte my on wr (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr, Nat.add_zero] at val
  refine ⟨keep, on, rip, comY, bodyY, ?_⟩
  rcases status with ⟨payload, al⟩ | al
  · rw [al] at val
    exact .inl ⟨val, out.tagPayload ok payload⟩
  · rw [al] at val
    exact .inr val

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
