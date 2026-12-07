import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrChecks

/-! The success and error stores for the text decoder. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.F406060
open X86 X86Proofs X86.UserProcess X86.Helpers AttestEnc Sub.Kept.RegRows.R406060

open WriteCensus WriteCensus.W406060

private theorem rbx_addr {C : TCtx} {x : KernelState} (F : TFacts C) (pb : PB C (snap x))
    (k : Nat) (hk : k ≤ 16) : (x.regValue .rbx + BitVec.ofNat 64 k).toNat = C.o + k := by
  have hi := F.o_hi
  have br : (x.regValue .rbx).toNat = C.o := (congrArg BitVec.toNat pb.2.1).trans F.o_eq
  rw [BitVec.toNat_add, br, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

/-- Memory outside one register-relative store, with the address converted to naturals. -/
private theorem outside {x y : KernelState} {r : Fin 16} {k : BitVec 64} {a width : Nat}
    (write : ∀ z, ¬ (WriteKind.regDisp r k width).MayWrite x z →
      Control.gateByte y z = Control.gateByte x z)
    (addr : (gpr64 x r + k).toNat = a) (fit : a + width ≤ 2^64) {z : Nat}
    (apart : ¬ (a ≤ z ∧ z < a + width)) : Control.gateByte y z = Control.gateByte x z := by
  apply write
  rintro ⟨j, hj, rfl⟩
  rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega : a+j < 2^64)] at apart
  omega

theorem step_0a7 {C : TCtx} (F : TFacts C) : PostStep C .p0a7 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, _, _⟩ := row_step_mem row4060a7 m sel pc step
  have regs := reg4060a7 inv sel (by rw [pc]; rfl) step
  have write := (write4060a7 inv sel pc step).1
  have addr := rbx_addr F pb 8 (by decide)
  have hi := F.o_hi
  have keep (z : Nat) (apart : ¬ (C.o + 8 ≤ z ∧ z < C.o + 8 + 1)) :=
    outside write addr (by omega) apart
  have base := pb.keep_regs regs (by decide) (fun z noOut noPos => keep z (by omega))
  have selY := selected_of_tables tbl sel
  exact ⟨selY, .p0ab, eff.rip, base⟩

theorem step_0ad {C : TCtx} (F : TFacts C) : PostStep C .p0ad := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, _, _⟩ := row_step_mem row4060ad m sel pc step
  have regs := reg4060ad inv sel (by rw [pc]; rfl) step
  have write := (write4060ad inv sel pc step).1
  have addr := rbx_addr F pb 8 (by decide)
  have hi := F.o_hi
  have keep (z : Nat) (apart : ¬ (C.o + 8 ≤ z ∧ z < C.o + 8 + 1)) :=
    outside write addr (by omega) apart
  have base := pb.keep_regs regs (by decide) (fun z noOut noPos => keep z (by omega))
  have selY := selected_of_tables tbl sel
  exact ⟨selY, .p0b0, eff.rip, base⟩

theorem step_295 {C : TCtx} (F : TFacts C) : PostStep C .p295 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, _, _⟩ := row_step_mem row406295 m sel pc step
  have regs := reg406295 inv sel (by rw [pc]; rfl) step
  have write := (write406295 inv sel pc step).1
  have addr := rbx_addr F pb 8 (by decide)
  have hi := F.o_hi
  have keep (z : Nat) (apart : ¬ (C.o + 8 ≤ z ∧ z < C.o + 8 + 1)) :=
    outside write addr (by omega) apart
  have base := pb.keep_regs regs (by decide) (fun z noOut noPos => keep z (by omega))
  have selY := selected_of_tables tbl sel
  exact ⟨selY, .p299, eff.rip, base⟩

theorem step_0ab {C : TCtx} : PostStep C .p0ab := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jmp8 0x03) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  exact ⟨selY, .p0b0, by rw [snap_rip, dest, pc]; rfl, base⟩

theorem step_299 {C : TCtx} : PostStep C .p299 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jmp32 0xfffffe12) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  exact ⟨selY, .p0b0, by rw [snap_rip, dest, pc]; rfl, base⟩

theorem step_0b0 {C : TCtx} : PostStep C .p0b0 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060b0 m sel pc step rfl
  have regs := reg4060b0 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have cx : y.regValue .rcx = 0 := by
    rw [show y.regValue .rcx = _ from eff.writes]
    simp [show modrmRm 201 = modrmReg 201 by decide]
  exact ⟨selected_of_tables tbl sel, .p0b2, eff.rip, base, .inl cx⟩

theorem step_0da {C : TCtx} (F : TFacts C) : PostStep C .p0da := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, head, fit, ax, si, cx⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, _, _⟩ := row_step_mem row4060da m sel pc step
  have regs := reg4060da inv sel (by rw [pc]; rfl) step
  have write := (write4060da inv sel pc step).1
  have addr := r14_addr F pb 16 (by decide)
  have hi := F.d_hi
  have keep (z : Nat) (apart : ¬ (C.d + 16 ≤ z ∧ z < C.d + 16 + 8)) :=
    outside write addr (by omega) apart
  have base := pb.keep_regs regs (by decide) (fun z noOut noPos => keep z (by omega))
  have selY := selected_of_tables tbl sel
  have lo := F.d_lo
  have st : memLoad y.external (x.regValue .r14 + 16) 64 = x.regValue .rsi := eff.writes
  have word := Take.store_word dst.endpoint.refined.machine selY st addr (by omega) (by omega)
  refine ⟨selY, .loop, ?_, base, n, p, head, fit, (regs _ (by decide)).trans ax,
    (regs _ (by decide)).trans cx, ?_⟩
  · have rip : y.RIP = 0x4060de := eff.rip
    rw [snap_rip, rip]; decide +kernel
  · change x.regValue .rsi = _ at si
    rw [si] at word
    exact word

theorem step_28c {C : TCtx} (F : TFacts C) : PostStep C .p28c := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, head, fit, ax, cx, pos⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, _, _⟩ := row_step_mem row40628c m sel pc step
  have regs := reg40628c inv sel (by rw [pc]; rfl) step
  have write := (write40628c inv sel pc step).1
  have addr := rbx_addr F pb 8 (by decide)
  have hi := F.o_hi
  have keep (z : Nat) (apart : ¬ (C.o + 8 ≤ z ∧ z < C.o + 8 + 8)) :=
    outside write addr (by omega) apart
  have base := pb.keep_regs regs (by decide) (fun z noOut noPos => keep z (by omega))
  have selY := selected_of_tables tbl sel
  have lo := F.o_lo
  have st : memLoad y.external (x.regValue .rbx + 8) 64 = x.regValue .rax := eff.writes
  have word := Take.store_word dst.endpoint.refined.machine selY st addr (by omega) (by omega)
  have od := F.od
  unfold MapMaxDraft.Apart at od
  change x.regValue .rax = _ at ax
  rw [ax] at word
  exact ⟨selY, .p290, eff.rip, base, n, p, ⟨head, fit, word,
    AW.mono (fun z lo hi => keep z (by rcases od with a | a <;> omega)) pos⟩,
    (regs _ (by decide)).trans cx⟩

theorem step_290 {C : TCtx} : PostStep C .p290 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, good, cx⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jmp32 0xfffffe1d) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  have eq : (snap y).mem = (snap x).mem := funext (gateByte_of_ext ext)
  exact ⟨selY, .p0b2, by rw [snap_rip, dest, pc]; rfl, base, .inr ⟨n, p,
    by simpa only [OkW, eq] using good, (reg_of_gpr gpr _).trans cx⟩⟩

theorem step_0b2 {C : TCtx} (F : TFacts C) : PostStep C .p0b2 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, result⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, _, _⟩ := row_step_mem row4060b2 m sel pc step
  have regs := reg4060b2 inv sel (by rw [pc]; rfl) step
  have write := (write4060b2 inv sel pc step).1
  have addr := rbx_addr F pb 0 (by decide)
  have hi := F.o_hi
  have keep (z : Nat) (apart : ¬ (C.o + 0 ≤ z ∧ z < C.o + 0 + 8)) :=
    outside write addr (by omega) apart
  have base := pb.keep_regs regs (by decide) (fun z noOut noPos => keep z (by omega))
  have selY := selected_of_tables tbl sel
  have lo := F.o_lo
  have st : memLoad y.external (x.regValue .rbx + 0) 64 = x.regValue .rcx := eff.writes
  have word := Take.store_word dst.endpoint.refined.machine selY st addr (by omega) (by omega)
  refine ⟨selY, .p0b5, eff.rip, base, ?_⟩
  rcases result with zero | ⟨n, p, ⟨head, fits, count, pos⟩, cx⟩
  · change x.regValue .rcx = 0 at zero
    rw [zero] at word
    exact .inl word
  · change x.regValue .rcx = _ at cx
    rw [cx] at word
    have od := F.od
    unfold MapMaxDraft.Apart at od
    exact .inr ⟨n, p, ⟨head, fits, AW.mono (fun z lo hi => keep z (by omega)) count,
      AW.mono (fun z lo hi => keep z (by rcases od with a | a <;> omega)) pos⟩, word⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
