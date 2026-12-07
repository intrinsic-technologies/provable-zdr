/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.strlen
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.strlen

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4883C001 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xC0, 0x01] (fun s => s.RIP = p) (addR64Imm8Effect p 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step p 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact p 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64Imm8Effect_footprint p 0 0x1).facts pre_rip)

private theorem spec_803800 (p : BitVec 64) :
    EngineSpec p [0x80, 0x38, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect p 3 (.base 0 .none) 0x0)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x80, 0x38, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data p (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data p (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpM8Imm8Effect_footprint p 3 (.base 0 .none) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_strlen.pc code 0)
      [0x48, 0x89, 0xF8] (o_b0_0 place_strlen)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 0) (fun s => s.RIP = (place_strlen.pc code 0)) (movR64R64Effect (place_strlen.pc code 0) 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place_strlen.pc code 0) 0 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_strlen.pc code 0) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_strlen.pc code 0) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 1)
      [0xEB, 0x0F] (t_b0 place_strlen) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x0F])
    (fun hl => (jmp_rel8_effect_step_data (place_strlen.pc code 1) 0xf (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_strlen.pc code 1) 0xf (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_strlen.blockAddr code 2) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 2) (addR64Imm8Effect (π.pc code 2) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (addR64Imm8Effect (π.pc code 2) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) (entryMap (live 1)) (place_strlen.pc code 2)
      [0x48, 0x83, 0xC0, 0x01] (t_b1 place_strlen) := by
  have f0 := (spec_4883C001 (place_strlen.pc code 2)).facts
  have r0 := (spec_4883C001 (place_strlen.pc code 2)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_strlen.pc code 3)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 3) (testAlImm8Effect (π.pc code 3) 0x7) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (testAlImm8Effect (π.pc code 3) 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_strlen.pc code 3)
      [0xA8, 0x07] (o_b2_0 place_strlen)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 4) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 3) (fun s => s.RIP = (place_strlen.pc code 3)) (testAlImm8Effect (place_strlen.pc code 3) 0x7)
      [.gpr 0] [] [.flags, .rip] :=
    ((testAlImm8Effect_footprint (place_strlen.pc code 3) 0x7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xA8, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_al_imm8_effect_step (place_strlen.pc code 3) 0x7) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_al_imm8_effect_exact (place_strlen.pc code 3) 0x7) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 4) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 4)
      [0x74, 0x07] (t_b2 place_strlen) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x07])
    (fun _ => (jcc_rel8_effect_step (place_strlen.pc code 4) 4 0x7))
    (fun _ => (jcc_rel8_effect_exact (place_strlen.pc code 4) 4 0x7))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_strlen.blockAddr code 5) (fall := place_strlen.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 5) (cmpM8Imm8Effect (π.pc code 5) 3 (.base 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 5) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 5) 3 (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_strlen.pc code 5)
      [0x80, 0x38, 0x00] (o_b3_0 place_strlen)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 6) := by
  have f0 := (spec_803800 (place_strlen.pc code 5)).facts
  have r0 := (spec_803800 (place_strlen.pc code 5)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 6) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 6)
      [0x75, 0xF3] (t_b3 place_strlen) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xF3])
    (fun _ => (jcc_rel8_effect_step (place_strlen.pc code 6) 5 0xf3))
    (fun _ => (jcc_rel8_effect_exact (place_strlen.pc code 6) 5 0xf3))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_strlen.blockAddr code 1) (fall := place_strlen.blockAddr code 4) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b4 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 11, RegMap.args (entryMap (live 4)) 55⟩)

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) (entryMap (live 4)) (place_strlen.pc code 7)
      [0xEB, 0x4A] (t_b4 place_strlen) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x4A])
    (fun hl => (jmp_rel8_effect_step_data (place_strlen.pc code 7) 0x4a (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_strlen.pc code 7) 0x4a (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_strlen.blockAddr code 11) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64Imm64Effect (π.pc code 8) 8 0xfefefefefefefeff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64Imm64Effect (π.pc code 8) 8 0xfefefefefefefeff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_strlen.pc code 8)
      [0x49, 0xB8, 0xFF, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE] (o_b5_0 place_strlen)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 9) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 8) (fun s => s.RIP = (place_strlen.pc code 8)) (movR64Imm64Effect (place_strlen.pc code 8) 8 0xfefefefefefefeff)
      [] [] [.reg 8, .rip] :=
    ((movR64Imm64Effect_footprint (place_strlen.pc code 8) 8 0xfefefefefefefeff).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xB8, 0xFF, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step (place_strlen.pc code 8) 0x49 0xb8 (by kernel_decide) (by kernel_decide) 0xfefefefefefefeff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact (place_strlen.pc code 8) 0x49 0xb8 (by kernel_decide) (by kernel_decide) 0xfefefefefefefeff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 9) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 9) (movR64Imm64Effect (π.pc code 9) 6 0x8080808080808080) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64Imm64Effect (π.pc code 9) 6 0x8080808080808080) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 9)
      [0x48, 0xBE, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80] (o_b5_1 place_strlen)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 10) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 9) (fun s => s.RIP = (place_strlen.pc code 9)) (movR64Imm64Effect (place_strlen.pc code 9) 6 0x8080808080808080)
      [] [] [.reg 6, .rip] :=
    ((movR64Imm64Effect_footprint (place_strlen.pc code 9) 6 0x8080808080808080).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xBE, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step (place_strlen.pc code 9) 0x48 0xbe (by kernel_decide) (by kernel_decide) 0x8080808080808080) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact (place_strlen.pc code 9) 0x48 0xbe (by kernel_decide) (by kernel_decide) 0x8080808080808080) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 10) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 7, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 10)
      [0xEB, 0x0F] (t_b5 place_strlen) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x0F])
    (fun hl => (jmp_rel8_effect_step_data (place_strlen.pc code 10) 0xf (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_strlen.pc code 10) 0xf (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_strlen.blockAddr code 7) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b6 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 11) (addR64Imm8Effect (π.pc code 11) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64Imm8Effect (π.pc code 11) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) (entryMap (live 6)) (place_strlen.pc code 11)
      [0x48, 0x83, 0xC0, 0x08] (t_b6 place_strlen) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 11) (fun s => s.RIP = (place_strlen.pc code 11)) (addR64Imm8Effect (place_strlen.pc code 11) 0 0x8)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_strlen.pc code 11) 0 0x8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_strlen.pc code 11) 0x48 0xc0 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_strlen.pc code 11) 0x48 0xc0 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_strlen.pc code 12)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 12) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 12) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place_strlen.pc code 12)
      [0x48, 0x8B, 0x10] (o_b7_0 place_strlen)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 13) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 12) (ForAllInputs (DataLoadPre (place_strlen.pc code 12) (fun s => AddrMode.addr (.base 0 .none) s ((place_strlen.pc code 12) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (place_strlen.pc code 12) 2 (.base 0 .none))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place_strlen.pc code 12) 2 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_strlen.pc code 12) 0x48 (by kernel_decide) 2 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_strlen.pc code 12) 0x48 (by kernel_decide) 2 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 13) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 1 (.sib 2 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 8] []) (.reg (.gpr 1))) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 1 (.sib 2 (some 8) 0 .none)) (Reg.operands [.gpr 2, .gpr 8] [])) #v[55, 8]
    (.nil))

theorem instr_b7_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 13)
      [0x4A, 0x8D, 0x0C, 0x02] (o_b7_1 place_strlen)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 14) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 13) (fun s => s.RIP = (place_strlen.pc code 13)) (leaR64Effect (place_strlen.pc code 13) 1 (.sib 2 (some 8) 0 .none))
      [.gpr 2, .gpr 8] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place_strlen.pc code 13) 1 (.sib 2 (some 8) 0 .none)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4A, 0x8D, 0x0C, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_strlen.pc code 13) 0x4a (by kernel_decide) 1 (.sib 2 (some 8) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_strlen.pc code 13) 0x4a (by kernel_decide) 1 (.sib 2 (some 8) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 14) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 14) (notR64Effect (π.pc code 14) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (notR64Effect (π.pc code 14) 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b7_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 14)
      [0x48, 0xF7, 0xD2] (o_b7_2 place_strlen)
      rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 15) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 14) (fun s => s.RIP = (place_strlen.pc code 14)) (notR64Effect (place_strlen.pc code 14) 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((notR64Effect_footprint (place_strlen.pc code 14) 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xF7, 0xD2]) f2
    (fun tsc pf => (StepEffectAt.of_model (not_r64_effect_step (place_strlen.pc code 14) 0x48 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (not_r64_effect_exact (place_strlen.pc code 14) 0x48 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 15) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 15) (andR64R64Effect (π.pc code 15) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (andR64R64Effect (π.pc code 15) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[59, 57]
    (.nil))

theorem instr_b7_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 15)
      [0x48, 0x21, 0xCA] (o_b7_3 place_strlen)
      rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 16) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 15) (fun s => s.RIP = (place_strlen.pc code 15)) (andR64R64Effect (place_strlen.pc code 15) 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    ((andR64R64Effect_footprint (place_strlen.pc code 15) 2 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x21, 0xCA]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r64_r64_effect_step (place_strlen.pc code 15) 0x48 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_r64_effect_exact (place_strlen.pc code 15) 0x48 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 16) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 16) (testR64R64Effect (π.pc code 16) 2 6) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 6] []) (.flag .ZF)) #v[61, 6]
    (.letOp (n := 64) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (testR64R64Effect (π.pc code 16) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[61, 6]
    (.nil))

theorem instr_b7_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 16)
      [0x48, 0x85, 0xF2] (o_b7_4 place_strlen)
      rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 17) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 16) (fun s => s.RIP = (place_strlen.pc code 16)) (testR64R64Effect (place_strlen.pc code 16) 2 6)
      [.gpr 2, .gpr 6] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_strlen.pc code 16) 2 6).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xF2]) f4
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_strlen.pc code 16) 0x48 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_strlen.pc code 16) 0x48 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 17) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 6, RegMap.args [(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 17)
      [0x74, 0xEA] (t_b7 place_strlen) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xEA])
    (fun _ => (jcc_rel8_effect_step (place_strlen.pc code 17) 4 0xea))
    (fun _ => (jcc_rel8_effect_exact (place_strlen.pc code 17) 4 0xea))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_strlen.blockAddr code 6) (fall := place_strlen.blockAddr code 8) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b8 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 10, RegMap.args (entryMap (live 8)) 55⟩)

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) (entryMap (live 8)) (place_strlen.pc code 18)
      [0xEB, 0x0C] (t_b8 place_strlen) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x0C])
    (fun hl => (jmp_rel8_effect_step_data (place_strlen.pc code 18) 0xc (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_strlen.pc code 18) 0xc (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_strlen.blockAddr code 10) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b9 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) (entryMap (live 9)) (place_strlen.pc code 19)
      [0x48, 0x83, 0xC0, 0x01] (t_b9 place_strlen) := by
  have f0 := (spec_4883C001 (place_strlen.pc code 19)).facts
  have r0 := (spec_4883C001 (place_strlen.pc code 19)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_strlen.pc code 20)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 20) (cmpM8Imm8Effect (π.pc code 20) 3 (.base 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 20) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 20) 3 (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place_strlen.pc code 20)
      [0x80, 0x38, 0x00] (o_b10_0 place_strlen)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 21) := by
  have f0 := (spec_803800 (place_strlen.pc code 20)).facts
  have r0 := (spec_803800 (place_strlen.pc code 20)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 21) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b10 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 21)
      [0x75, 0xF7] (t_b10 place_strlen) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xF7])
    (fun _ => (jcc_rel8_effect_step (place_strlen.pc code 21) 5 0xf7))
    (fun _ => (jcc_rel8_effect_exact (place_strlen.pc code 21) 5 0xf7))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_strlen.blockAddr code 9) (fall := place_strlen.blockAddr code 11) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 22) (subR64R64Effect (π.pc code 22) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (subR64R64Effect (π.pc code 22) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place_strlen.pc code 22)
      [0x48, 0x29, 0xF8] (o_b11_0 place_strlen)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 23) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 22) (fun s => s.RIP = (place_strlen.pc code 22)) (subR64R64Effect (place_strlen.pc code 22) 0 7)
      [.gpr 0, .gpr 7] [] [.reg 0, .flags, .rip] :=
    ((subR64R64Effect_footprint (place_strlen.pc code 22) 0 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place_strlen.pc code 22) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place_strlen.pc code 22) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strlen.pc code 23) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 23) (ForAllInputs (DataRetPre (π.pc code 23))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strlen.pc code 23)
      [0xC3] (t_b11 place_strlen) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strlen.pc code 23) (ForAllInputs (DataRetPre (place_strlen.pc code 23))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place_strlen.pc code 23)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place_strlen.pc code 23))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place_strlen.pc code 23))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x48, 0x89, 0xF8] (o_b0_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0xEB, 0x0F] 1 (t_b0 π))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b0 place_strlen) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b0 : ∀ x ∈ codeRange (place_strlen.blockAddr code 0) (instrs_b0 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb400 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 0 (b0 place_strlen) (instrs_b0 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 1)) (π.pc code 2) [0x48, 0x83, 0xC0, 0x01] 1 (t_b1 π)

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b1 place_strlen) :=
  .last (last_b1 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b1 : ∀ x ∈ codeRange (place_strlen.blockAddr code 1) (instrs_b1 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb410 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 1 (b1 place_strlen) (instrs_b1 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 3) [0xA8, 0x07] (o_b2_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x74, 0x07] 1 (t_b2 π))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b2 place_strlen) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b2 : ∀ x ∈ codeRange (place_strlen.blockAddr code 2) (instrs_b2 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb414 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 2 (b2 place_strlen) (instrs_b2 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 5) [0x80, 0x38, 0x00] (o_b3_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x75, 0xF3] 1 (t_b3 π))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b3 place_strlen) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b3 : ∀ x ∈ codeRange (place_strlen.blockAddr code 3) (instrs_b3 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb418 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 3 (b3 place_strlen) (instrs_b3 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 7) [0xEB, 0x4A] 1 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b4 place_strlen) :=
  .last (last_b4 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b4 : ∀ x ∈ codeRange (place_strlen.blockAddr code 4) (instrs_b4 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb41d 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 4 (b4 place_strlen) (instrs_b4 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 8) [0x49, 0xB8, 0xFF, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE] (o_b5_0 π)
    (.cons rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x48, 0xBE, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80] (o_b5_1 π)
    (.last rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0xEB, 0x0F] 1 (t_b5 π)))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b5 place_strlen) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b5 : ∀ x ∈ codeRange (place_strlen.blockAddr code 5) (instrs_b5 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb41f 22 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 5 (b5 place_strlen) (instrs_b5 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 6)) (π.pc code 11) [0x48, 0x83, 0xC0, 0x08] 1 (t_b6 π)

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b6 place_strlen) :=
  .last (last_b6 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b6 : ∀ x ∈ codeRange (place_strlen.blockAddr code 6) (instrs_b6 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb440 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 6 (b6 place_strlen) (instrs_b6 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 12) [0x48, 0x8B, 0x10] (o_b7_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x4A, 0x8D, 0x0C, 0x02] (o_b7_1 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0x48, 0xF7, 0xD2] (o_b7_2 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x48, 0x21, 0xCA] (o_b7_3 π)
    (.cons rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x48, 0x85, 0xF2] (o_b7_4 π)
    (.last rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x74, 0xEA] 1 (t_b7 π))))))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b7 place_strlen) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b7 : ∀ x ∈ codeRange (place_strlen.blockAddr code 7) (instrs_b7 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb444 18 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 7 (b7 place_strlen) (instrs_b7 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 8)) (π.pc code 18) [0xEB, 0x0C] 1 (t_b8 π)

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b8 place_strlen) :=
  .last (last_b8 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b8 : ∀ x ∈ codeRange (place_strlen.blockAddr code 8) (instrs_b8 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb456 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 8 (b8 place_strlen) (instrs_b8 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 9)) (π.pc code 19) [0x48, 0x83, 0xC0, 0x01] 1 (t_b9 π)

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b9 place_strlen) :=
  .last (last_b9 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b9 : ∀ x ∈ codeRange (place_strlen.blockAddr code 9) (instrs_b9 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb460 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 9 (b9 place_strlen) (instrs_b9 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 20) [0x80, 0x38, 0x00] (o_b10_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0x75, 0xF7] 1 (t_b10 π))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b10 place_strlen) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b10 : ∀ x ∈ codeRange (place_strlen.blockAddr code 10) (instrs_b10 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb464 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 10 (b10 place_strlen) (instrs_b10 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 22) [0x48, 0x29, 0xF8] (o_b11_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0xC3] 1 (t_b11 π))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strlen ctx (ir place_strlen)) blockCode (instrs_b11 place_strlen) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b11 : ∀ x ∈ codeRange (place_strlen.blockAddr code 11) (instrs_b11 place_strlen).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb469 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strlen ctx (ir place_strlen) 11 (b11 place_strlen) (instrs_b11 place_strlen) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b11 place_strlen]

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (.nil (blocks_past place_strlen))

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place_strlen :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place_strlen :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_strlen :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_strlen :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_strlen :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_strlen :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_strlen :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_strlen :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_strlen :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_strlen :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_strlen :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strlen ctx (ir place_strlen) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_strlen ctx (ir place_strlen) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strlen
