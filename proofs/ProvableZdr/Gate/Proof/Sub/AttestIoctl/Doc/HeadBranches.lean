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

theorem s_ea7 (src : HPos.ea7.holds E x) : (Next E .ec5 x y i es) ∨ (Next E .ea9 x y i es) := by
  obtain ⟨pc, com, er, scan, r8, bx, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405ea7 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 4 0x1c) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405ea7) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405ea7 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  have scanY := Scan.of ks (by decide) ms scan
  simp only [hpc, AttestEnc.condHolds_4, zf] at next
  by_cases test : E.hd / 32 = 7
  · simp only [test, decide_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY, scan.1, scanY.2.1, (ks .r8 (by decide)).trans r8, test⟩
  · simp only [test, decide_false, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY, scanY, (ks .r8 (by decide)).trans r8, (ks .rbx (by decide)).trans bx, test⟩


theorem s_eac (src : HPos.eac.holds E x) : (Next E .fdd x y i es) ∨ (Next E .eb2 x y i es) := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405eac inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 4 0x12b) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405eac) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405eac := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  have scanY := Scan.of ks (by decide) ms scan
  simp only [hpc, AttestEnc.condHolds_4, zf] at next
  by_cases test : E.hd / 32 = 6
  · simp only [test, decide_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY⟩
  · simp only [test, decide_false, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY, scanY, (ks .r8 (by decide)).trans r8, (ks .rbx (by decide)).trans bx, n7, test⟩


theorem s_eb6 (src : HPos.eb6.holds E x) : (Next E .eb8 x y i es) ∨ (Next E .ee0 x y i es) := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, cf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405eb6 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 3 0x28) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405eb6) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405eb6 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  have scanY := Scan.of ks (by decide) ms scan
  simp only [hpc, AttestEnc.condHolds_3, cf] at next
  by_cases test : E.hd % 32 < 24
  · simp only [test, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY, scanY, (ks .r8 (by decide)).trans r8, (ks .rbx (by decide)).trans bx, n7, n6, test⟩
  · simp only [test, decide_false, Bool.not_false, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY, scanY, (ks .r8 (by decide)).trans r8, (ks .rbx (by decide)).trans bx, n7, n6, by omega⟩


theorem s_ecb (src : HPos.ecb.holds E x) : (Next E .ed1 x y i es) ∨ (Next E .fdd x y i es) := by
  obtain ⟨pc, com, er, hp, pos, r8, seven, cf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405ecb inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 3 0x10c) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405ecb) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405ecb := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc, AttestEnc.condHolds_3, cf] at next
  by_cases test : (E.hd % 32 + 236) % 256 < 3
  · simp only [test, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY, hp, PosAt.same ms pos, (ks .r8 (by decide)).trans r8, seven, by omega, by omega⟩
  · simp only [test, decide_false, Bool.not_false, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY⟩


theorem s_eec (src : HPos.eec.holds E x) : (Next E .fdd x y i es) ∨ (Next E .ef2 x y i es) := by
  obtain ⟨pc, com, er, scan, r8, bx, n7, n6, big, flags⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405eec inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 7 0xeb) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405eec) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405eec := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  have scanY := Scan.of ks (by decide) ms scan
  change condHolds 7 (StatusFlags.ofRFLAGS x.RFLAGS) = _ at flags
  simp only [hpc, flags] at next
  by_cases test : 3 < E.hd % 32 - 24
  · simp only [test, decide_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY⟩
  · simp only [test, decide_false, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY, scanY, (ks .r8 (by decide)).trans r8, (ks .rbx (by decide)).trans bx, n7, n6, big, by omega⟩


theorem s_efd (src : HPos.efd.holds E x) : (Next E .eff x y i es) ∨ (Next E .f1e x y i es) := by
  obtain ⟨pc, com, er, scan, bx, n7, n6, ai, cf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405efd inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 3 0x1f) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405efd) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405efd := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  have scanY := Scan.of ks (by decide) ms scan
  simp only [hpc, AttestEnc.condHolds_3, cf] at next
  by_cases test : E.pos + 1 < E.raw.size
  · simp only [test, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY, scanY, (ks .rbx (by decide)).trans bx, n7, n6, ai, test⟩
  · simp only [test, decide_false, Bool.not_false, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY⟩


theorem s_f10 (src : HPos.f10.holds E x) : (Next E .ebc x y i es) ∨ (Next E .f12 x y i es) := by
  obtain ⟨pc, com, er, pos, bx, n7, n6, ai, room, ax, flags⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f10 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 7 0xaa) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f10) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f10 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  change condHolds 7 (StatusFlags.ofRFLAGS x.RFLAGS) = _ at flags
  simp only [hpc, flags] at next
  by_cases test : 23 < E.at (E.pos + 1)
  · simp only [test, decide_true, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, erY, ⟨_, _, _, (ks .rbx (by decide)).trans bx, (ks .rax (by decide)).trans ax, PosAt.same ms pos, octetVal (by omega) ai room⟩⟩
  · simp only [test, decide_false, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, erY, PosAt.same ms pos, (ks .rbx (by decide)).trans bx, n7, n6, ai, room, (ks .rax (by decide)).trans ax⟩


theorem s_f1c (src : HPos.f1c.holds E x) : Next E .ebc x y i es := by
  obtain ⟨pc, com, er, pos, bx, n7, n6, ai, room, ax⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f1c inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp8 0x9e) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f1c) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f1c := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, erY, ⟨_, _, _, (ks .rbx (by decide)).trans bx, (ks .rax (by decide)).trans ax, PosAt.same ms pos, octetVal (by omega) ai room⟩⟩

theorem s_ec3 (src : HPos.ec3.holds E x) : Next E .ed9 x y i es := by
  obtain ⟨pc, com, er, payload⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405ec3 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp8 0x14) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405ec3) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405ec3 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, erY, OkSt.same ms payload⟩

theorem s_edb (src : HPos.edb.holds E x) : Next E .fe3 x y i es := by
  obtain ⟨pc, com, er, payload, al⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405edb inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp32 0x103) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405edb) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405edb := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, erY, .inl ⟨OkSt.same ms payload, by rw [ks .rax (by decide)]; exact al⟩⟩

theorem s_f22 (src : HPos.f22.holds E x) : Next E .fe1 x y i es := by
  obtain ⟨pc, com, (er : Er E x)⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f22 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp32 0xba) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f22) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f22 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, erY⟩

theorem s_ffb (src : HPos.ffb.holds E x) : Next E .fe1 x y i es := by
  obtain ⟨pc, com, (er : Er E x)⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405ffb inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp8 0xe4) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405ffb) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405ffb := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, erY⟩

theorem s_f5f (src : HPos.f5f.holds E x) : Next E .fd0 x y i es := by
  obtain ⟨pc, com, (v : OkPreL E x)⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f5f inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp8 0x6f) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f5f) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f5f := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, OkPreL.of ks (by decide) ms v⟩

theorem s_f98 (src : HPos.f98.holds E x) : Next E .fd3 x y i es := by
  obtain ⟨pc, com, (v : OkPreL E x)⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f98 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jmp8 0x39) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f98) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f98 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  simp only [hpc] at next
  exact ⟨keep, on, next.trans rfl, comY, OkPreL.of ks (by decide) ms v⟩

theorem s_f16 (src : HPos.f16.holds E x) : Next E .f1c x y i es := by
  obtain ⟨pc, com, er, pos, bx, n7, n6, ai, room, ax, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f16 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 5 0xc1) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f16) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f16 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have erY := Er.of (ks _ (by decide)) (ks _ (by decide)) ms er
  simp only [hpc, AttestEnc.condHolds_5, zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
  exact ⟨keep, on, next.trans rfl, comY, erY, PosAt.same ms pos, (ks .rbx (by decide)).trans bx, n7, n6, ai, room, (ks .rax (by decide)).trans ax⟩

theorem s_fd7 (src : HPos.fd7.holds E x) : Next E .ebc x y i es := by
  obtain ⟨pc, com, ⟨body, di, r14, val⟩, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405fd7 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 4 0xfffffedf) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405fd7) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405fd7 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  simp only [hpc, AttestEnc.condHolds_4, zf, ↓reduceIte] at next
  exact ⟨keep, on, next.trans rfl, comY, ⟨Body.of (ks _ (by decide)) ms body, (ks .rdi (by decide)).trans di⟩, OkPre.of (ks _ (by decide)) (ks _ (by decide)) ms val⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
