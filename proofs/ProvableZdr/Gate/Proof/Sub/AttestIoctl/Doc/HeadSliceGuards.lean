import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

variable {E : Env} (ok : E.Ok) {h g : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (my : Control.MachineControl g y) (step : Engine.step P x (.run i) = .next y es)

include inv sel step

private theorem a2_k2 (src : (HPos.a2 .k2).holds E x) :
    Next E .fef x y i es ∨ Next E (.a3 .k2) x y i es := by
  obtain ⟨pc, com, after, result⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405fb4 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 4 0x39) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405fb4) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405fb4 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have afterY := After.of ks (by decide) ms after
  rcases result with zf | ⟨len, pos, room, ptr, zf⟩
  · simp only [hpc, AttestEnc.condHolds_4, zf, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, afterY.1, afterY.2.1⟩
  · simp only [hpc, AttestEnc.condHolds_4, zf, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, afterY, AttestWord.of_same ms len,
      PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩

private theorem a2_k4 (src : (HPos.a2 .k4).holds E x) :
    Next E .fef x y i es ∨ Next E (.a3 .k4) x y i es := by
  obtain ⟨pc, com, after, result⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f41 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 4 0xa8) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f41) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f41 := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have afterY := After.of ks (by decide) ms after
  rcases result with zf | ⟨len, pos, room, ptr, zf⟩
  · simp only [hpc, AttestEnc.condHolds_4, zf, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, afterY.1, afterY.2.1⟩
  · simp only [hpc, AttestEnc.condHolds_4, zf, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, afterY, AttestWord.of_same ms len,
      PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩

private theorem a2_k8 (src : (HPos.a2 .k8).holds E x) :
    Next E .fef x y i es ∨ Next E (.a3 .k8) x y i es := by
  obtain ⟨pc, com, after, result⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f7b inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 4 0x72) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f7b) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f7b := pc
  have comY := Com.of ks (by decide) com (Mem.same ms com.mem)
  have afterY := After.of ks (by decide) ms after
  rcases result with zf | ⟨len, pos, room, ptr, zf⟩
  · simp only [hpc, AttestEnc.condHolds_4, zf, ↓reduceIte] at next
    exact .inl ⟨keep, on, next.trans rfl, comY, afterY.1, afterY.2.1⟩
  · simp only [hpc, AttestEnc.condHolds_4, zf, Bool.false_eq_true, ↓reduceIte] at next
    exact .inr ⟨keep, on, next.trans rfl, comY, afterY, AttestWord.of_same ms len,
      PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩

private theorem a4_k2 (src : (HPos.a4 .k2).holds E x) : Next E (.a5 .k2) x y i es := by
  obtain ⟨pc, com, after, pos, room, ptr, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405fbc inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 5 0x3f) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405fbc) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405fbc := pc
  simp only [hpc, AttestEnc.condHolds_5, zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
  exact ⟨keep, on, next.trans rfl, Com.of ks (by decide) com (Mem.same ms com.mem),
    After.of ks (by decide) ms after, PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩

private theorem a4_k4 (src : (HPos.a4 .k4).holds E x) : Next E (.a5 .k4) x y i es := by
  obtain ⟨pc, com, after, pos, room, ptr, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f4d inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc32 5 0xaa) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f4d) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f4d := pc
  simp only [hpc, AttestEnc.condHolds_5, zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
  exact ⟨keep, on, next.trans rfl, Com.of ks (by decide) com (Mem.same ms com.mem),
    After.of ks (by decide) ms after, PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩

private theorem a4_k8 (src : (HPos.a4 .k8).holds E x) : Next E (.a5 .k8) x y i es := by
  obtain ⟨pc, com, after, pos, room, ptr, zf⟩ := src
  obtain ⟨row, ⟨_, keep⟩, _⟩ := F405e70.step405f83 inv sel pc step
  obtain ⟨_, ext, gpr, next⟩ := JumpForm.step_exact (.jcc8 5 0x78) inv.endpoint.refined.machine sel
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; exact j405f83) step
  have ks : ∀ r, r ∉ ([] : List X86.Syntax.Reg) → y.regValue r = x.regValue r := fun r _ => reg_of_gpr gpr r
  have ms := gateByte_of_ext ext
  have on := selected_of_row row sel
  have hpc : x.RIP = 0x405f83 := pc
  simp only [hpc, AttestEnc.condHolds_5, zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
  exact ⟨keep, on, next.trans rfl, Com.of ks (by decide) com (Mem.same ms com.mem),
    After.of ks (by decide) ms after, PosAt.same ms pos, room, (ks _ (by decide)).trans ptr⟩

theorem s_a2 (t : TS) (src : (HPos.a2 t).holds E x) :
    Next E .fef x y i es ∨ Next E (.a3 t) x y i es := by
  cases t
  · exact a2_k2 inv sel step src
  · exact a2_k4 inv sel step src
  · exact a2_k8 inv sel step src

theorem s_a4 (t : TS) (src : (HPos.a4 t).holds E x) : Next E (.a5 t) x y i es := by
  cases t
  · exact a4_k2 inv sel step src
  · exact a4_k4 inv sel step src
  · exact a4_k8 inv sel step src

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
