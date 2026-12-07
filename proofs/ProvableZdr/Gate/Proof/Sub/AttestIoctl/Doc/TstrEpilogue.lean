import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrDefs

/-! Restoration of the three registers saved by the text decoder and preservation of its result. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.F406060
open X86 X86Proofs AttestEnc Sub.Kept.RegRows.R406060

theorem Saved3.keep {C : TCtx} {x y : KernelState}
    (r12 : y.regValue .r12 = x.regValue .r12) (r13 : y.regValue .r13 = x.regValue .r13)
    (r15 : y.regValue .r15 = x.regValue .r15) (s : Saved3 C (snap x)) : Saved3 C (snap y) :=
  ⟨r12.trans s.1, r13.trans s.2.1, r15.trans s.2.2⟩

theorem loop_post {C : TCtx} : PostStep C .loop := by
  intro h x w y i es h' v inv _ sel step src
  obtain ⟨pc, pb, n, p, hd, fits, ax, cx, pos⟩ := src
  obtain ⟨selY, next, regs, mem⟩ := loop_step inv sel pc step
  have pbY : PB C (snap y) := PB.step (regs _ (by decide)) (regs _ (by decide))
    (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide))
    (fun z _ _ => mem z) pb
  have loopY : LoopW C (snap y) := ⟨n, p, hd, fits, (regs _ (by decide)).trans ax,
    (regs _ (by decide)).trans cx, AW.mono (fun z _ _ => mem z) pos⟩
  simp only [loopNext, Bool.or_eq_true, beq_iff_eq] at next
  rcases next with (inside | accept) | reject
  · exact ⟨selY, .loop, inside, pbY, loopY⟩
  · exact ⟨selY, .p28c, accept, pbY, loopY⟩
  · exact ⟨selY, .p295, reject, pbY⟩

theorem step_0b5 {C : TCtx} : PostStep C .p0b5 := by
  intro h x w y i es h' v inv _ sel step src
  obtain ⟨pc, pb, res⟩ := src
  obtain ⟨sp, _, _, saved, pm⟩ := pb
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060b5 m sel pc step rfl
  have regs := reg4060b5 inv sel (by rw [pc]; rfl) step
  have spY := (step4060b5 inv sel pc step).2.1.1
  change y.regValue .rsp = x.regValue .rsp + _ at spY
  change x.regValue .rsp = 0x447990 at sp
  rw [sp] at spY
  have eq : (snap y).mem = (snap x).mem := funext mem
  refine ⟨selected_of_tables tbl sel, .p0b9, eff.rip, spY,
    saved.keep (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), PM.step (fun z _ _ => mem z) pm, ?_⟩
  simpa only [Res, OkW, eq] using res

theorem step_0b9 {C : TCtx} (F : TFacts C) : PostStep C .p0b9 := by
  intro h x w y i es h' v inv _ sel step src
  obtain ⟨pc, sp, saved, pm, res⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060b9 m sel pc step rfl
  have regs := reg4060b9 inv sel (by rw [pc]; rfl) step
  have spY := (step4060b9 inv sel pc step).2.1.1
  change y.regValue .rsp = x.regValue .rsp + _ at spY
  change x.regValue .rsp = 0x4479b0 at sp
  rw [sp] at spY
  have word : AttestWord x 0x4479b0 (C.A.regValue .rbx) :=
    AW.mono (fun z _ hz => pm.low F (by omega)) F.slots.2.2
  have rd : y.regValue .rbx = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
  rw [sp, AttestWord.memLoad_eq m sel (a := 0x4479b0) word (by decide) (by decide)] at rd
  have eq : (snap y).mem = (snap x).mem := funext mem
  refine ⟨selected_of_tables tbl sel, .p0ba, eff.rip, spY,
    rd, saved.keep (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), PM.step (fun z _ _ => mem z) pm, ?_⟩
  simpa only [Res, OkW, eq] using res

theorem step_0ba {C : TCtx} (F : TFacts C) : PostStep C .p0ba := by
  intro h x w y i es h' v inv _ sel step src
  obtain ⟨pc, sp, oldrbx, saved, pm, res⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060ba m sel pc step rfl
  have regs := reg4060ba inv sel (by rw [pc]; rfl) step
  have spY := (step4060ba inv sel pc step).2.1.1
  change y.regValue .rsp = x.regValue .rsp + _ at spY
  change x.regValue .rsp = 0x4479b8 at sp
  rw [sp] at spY
  have word : AttestWord x 0x4479b8 (C.A.regValue .r14) :=
    AW.mono (fun z _ hz => pm.low F (by omega)) F.slots.2.1
  have rd : y.regValue .r14 = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
  rw [sp, AttestWord.memLoad_eq m sel (a := 0x4479b8) word (by decide) (by decide)] at rd
  have eq : (snap y).mem = (snap x).mem := funext mem
  refine ⟨selected_of_tables tbl sel, .p0bc, eff.rip, spY,
    (regs _ (by decide)).trans oldrbx, rd, saved.keep (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), PM.step (fun z _ _ => mem z) pm, ?_⟩
  simpa only [Res, OkW, eq] using res

theorem step_0bc {C : TCtx} (F : TFacts C) : PostStep C .p0bc := by
  intro h x w y i es h' v inv _ sel step src
  obtain ⟨pc, sp, oldrbx, oldr14, saved, pm, res⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060bc m sel pc step rfl
  have regs := reg4060bc inv sel (by rw [pc]; rfl) step
  have spY := (step4060bc inv sel pc step).2.1.1
  change y.regValue .rsp = x.regValue .rsp + _ at spY
  change x.regValue .rsp = 0x4479c0 at sp
  rw [sp] at spY
  have word : AttestWord x 0x4479c0 (C.A.regValue .rbp) :=
    AW.mono (fun z _ hz => pm.low F (by omega)) F.slots.1
  have rd : y.regValue .rbp = memLoad x.external (x.regValue .rsp) 64 := eff.writes.1
  rw [sp, AttestWord.memLoad_eq m sel (a := 0x4479c0) word (by decide) (by decide)] at rd
  have eq : (snap y).mem = (snap x).mem := funext mem
  refine ⟨selected_of_tables tbl sel, .p0bd, eff.rip, spY,
    (regs _ (by decide)).trans oldrbx, (regs _ (by decide)).trans oldr14, rd, saved.keep (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), PM.step (fun z _ _ => mem z) pm, ?_⟩
  simpa only [Res, OkW, eq] using res

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
