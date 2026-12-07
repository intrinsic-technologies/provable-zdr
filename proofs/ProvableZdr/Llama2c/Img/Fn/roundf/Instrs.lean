/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.roundf
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.roundf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_C3 (p : BitVec 64) :
    EngineSpec p [0xC3] (ForAllInputs (DataRetPre p)) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data p)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data p)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((retEffect_footprint p).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movdR32XmmEffect (π.pc code 0) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movdR32XmmEffect (π.pc code 0) 4 0 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_roundf.pc code 0)
      [0x66, 0x0F, 0x7E, 0xC0] (o_b0_0 place_roundf)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 0) (fun s => s.RIP = (place_roundf.pc code 0)) (movdR32XmmEffect (place_roundf.pc code 0) 4 0 0)
      [.xmm 0] [] [.reg 0, .rip] :=
    ((movdR32XmmEffect_footprint (place_roundf.pc code 0) 4 0 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x7E, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_r32_xmm_effect_step (place_roundf.pc code 0) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_r32_xmm_effect_exact (place_roundf.pc code 0) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 1)
      [0x89, 0xC2] (o_b0_1 place_roundf)
      rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 1) (fun s => s.RIP = (place_roundf.pc code 1)) (movR32R32Effect (place_roundf.pc code 1) 2 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_roundf.pc code 1) 2 2 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC2]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_roundf.pc code 1) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_roundf.pc code 1) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (shrR32Effect (π.pc code 2) 3 2 23) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (shrR32Effect (π.pc code 2) 3 2 23) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 2)
      [0xC1, 0xEA, 0x17] (o_b0_2 place_roundf)
      rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 2) (fun s => s.RIP = (place_roundf.pc code 2)) (shrR32Effect (place_roundf.pc code 2) 3 2 23)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR32Effect_footprint (place_roundf.pc code 2) 3 2 23).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xEA, 0x17]) f2
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step (place_roundf.pc code 2) 0xea 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact (place_roundf.pc code 2) 0xea 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (movzxR32R8Effect (π.pc code 3) 3 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movzxR32R8Effect (π.pc code 3) 3 1 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 3)
      [0x0F, 0xB6, 0xCA] (o_b0_3 place_roundf)
      rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 3) (fun s => s.RIP = (place_roundf.pc code 3)) (movzxR32R8Effect (place_roundf.pc code 3) 3 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
    ((movzxR32R8Effect_footprint (place_roundf.pc code 3) 3 1 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0xCA]) f3
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r8_effect_step (place_roundf.pc code 3) 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r8_effect_exact (place_roundf.pc code 3) 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 4) (cmpR8Imm8Effect (π.pc code 4) 3 2 0x95) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[59]
    (.letOp (n := 64) (.out (π.pc code 4) (cmpR8Imm8Effect (π.pc code 4) 3 2 0x95) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[59]
    (.letOp (n := 65) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR8Imm8Effect (π.pc code 4) 3 2 0x95) (Reg.operands [.gpr 2] [])) #v[59]
    (.nil)))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 4)
      [0x80, 0xFA, 0x95] (o_b0_4 place_roundf)
      rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 4) (fun s => s.RIP = (place_roundf.pc code 4)) (cmpR8Imm8Effect (place_roundf.pc code 4) 3 2 0x95)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR8Imm8Effect_footprint (place_roundf.pc code 4) 3 2 0x95).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x80, 0xFA, 0x95]) f4
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_imm8_effect_step (place_roundf.pc code 4) 0xfa 0x95 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_imm8_effect_exact (place_roundf.pc code 4) 0xfa 0x95 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 6, RegMap.args [(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 5)
      [0x77, 0x3F] (t_b0 place_roundf) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x3F])
    (fun _ => (jcc_rel8_effect_step (place_roundf.pc code 5) 7 0x3f))
    (fun _ => (jcc_rel8_effect_exact (place_roundf.pc code 5) 7 0x3f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 66) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_roundf.blockAddr code 6) (fall := place_roundf.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 6) (movapsXmmXmmEffect (π.pc code 6) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movapsXmmXmmEffect (π.pc code 6) 3 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_roundf.pc code 6)
      [0x0F, 0x28, 0xC8] (o_b1_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 7) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 6) (fun s => s.RIP = (place_roundf.pc code 6)) (movapsXmmXmmEffect (place_roundf.pc code 6) 3 1 0)
      [.xmm 0] [] [.xmm 1, .rip] :=
    ((movapsXmmXmmEffect_footprint (place_roundf.pc code 6) 3 1 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xC8]) f0
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step (place_roundf.pc code 6) 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact (place_roundf.pc code 6) 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 7) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 7) (testR32R32Effect (π.pc code 7) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR32R32Effect (π.pc code 7) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 7)
      [0x85, 0xC0] (o_b1_1 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 8) := by
  have f1 := (spec_85C0 (place_roundf.pc code 7)).facts
  have r1 := (spec_85C0 (place_roundf.pc code 7)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 8) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 8)
      [0x78, 0x39] (t_b1 place_roundf) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x39])
    (fun _ => (jcc_rel8_effect_step (place_roundf.pc code 8) 8 0x39))
    (fun _ => (jcc_rel8_effect_exact (place_roundf.pc code 8) 8 0x39))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_roundf.blockAddr code 7) (fall := place_roundf.blockAddr code 2) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 9) (movssXmmM32Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 9) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_roundf.pc code 9)
      [0xF3, 0x0F, 0x10, 0x1D, 0x78, 0xB7, 0x00, 0x00] (o_b2_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 10) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 9) (ForAllInputs (DataLoadPre (place_roundf.pc code 9) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 0)) s ((place_roundf.pc code 9) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (place_roundf.pc code 9) 8 3 (.rip (place_roundf.rel32 code 0)))
      [] [] [.xmm 3, .rip] :=
    ((movssXmmM32Effect_footprint (place_roundf.pc code 9) 8 3 (.rip (place_roundf.rel32 code 0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x1D, 0x78, 0xB7, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_roundf.pc code 9) 3 (.rip (place_roundf.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_roundf.pc code 9) 3 (.rip (place_roundf.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 10) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 10) (movapsXmmXmmEffect (π.pc code 10) 3 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movapsXmmXmmEffect (π.pc code 10) 3 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 10)
      [0x0F, 0x28, 0xD1] (o_b2_1 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 11) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 10) (fun s => s.RIP = (place_roundf.pc code 10)) (movapsXmmXmmEffect (place_roundf.pc code 10) 3 2 1)
      [.xmm 1] [] [.xmm 2, .rip] :=
    ((movapsXmmXmmEffect_footprint (place_roundf.pc code 10) 3 2 1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xD1]) f1
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step (place_roundf.pc code 10) 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact (place_roundf.pc code 10) 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 11) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 11) (addssXmmXmmEffect (π.pc code 11) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 11) (addssXmmXmmEffect (π.pc code 11) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[57, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 11) (FpMasked (fun s => s.RIP = (π.pc code 11))) (addssXmmXmmEffect (π.pc code 11) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[57, 55, 39]
    (.nil)))

theorem instr_b2_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 11)
      [0xF3, 0x0F, 0x58, 0xD3] (o_b2_2 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 12) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 11) (FpMasked (fun s => s.RIP = (place_roundf.pc code 11))) (addssXmmXmmEffect (place_roundf.pc code 11) 4 2 3)
      [.xmm 2, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((addssXmmXmmEffect_footprint (place_roundf.pc code 11) 4 2 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x58, 0xD3]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (addss_xmm_xmm_effect_step (place_roundf.pc code 11) 0xd3 (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (addss_xmm_xmm_effect_exact (place_roundf.pc code 11) 0xd3 (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 12) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 12) (cmpR32Imm8Effect (π.pc code 12) 3 1 0x7d) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 63) (.out (π.pc code 12) (cmpR32Imm8Effect (π.pc code 12) 3 1 0x7d) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 64) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpR32Imm8Effect (π.pc code 12) 3 1 0x7d) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil)))

theorem instr_b2_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 12)
      [0x83, 0xF9, 0x7D] (o_b2_3 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 13) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 12) (fun s => s.RIP = (place_roundf.pc code 12)) (cmpR32Imm8Effect (place_roundf.pc code 12) 3 1 0x7d)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_roundf.pc code 12) 3 1 0x7d).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF9, 0x7D]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_roundf.pc code 12) 0xf9 0x7d (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_roundf.pc code 12) 0xf9 0x7d (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 13) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 13)
      [0x76, 0x2E] (t_b2 place_roundf) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x2E])
    (fun _ => (jcc_rel8_effect_step (place_roundf.pc code 13) 6 0x2e))
    (fun _ => (jcc_rel8_effect_exact (place_roundf.pc code 13) 6 0x2e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_roundf.blockAddr code 8) (fall := place_roundf.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 14) (subssXmmXmmEffect (π.pc code 14) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[25, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 14) (subssXmmXmmEffect (π.pc code 14) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[25, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 14) (FpMasked (fun s => s.RIP = (π.pc code 14))) (subssXmmXmmEffect (π.pc code 14) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[25, 26, 39]
    (.nil)))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_roundf.pc code 14)
      [0xF3, 0x0F, 0x5C, 0xD3] (o_b3_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 15) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 14) (FpMasked (fun s => s.RIP = (place_roundf.pc code 14))) (subssXmmXmmEffect (place_roundf.pc code 14) 4 2 3)
      [.xmm 2, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((subssXmmXmmEffect_footprint (place_roundf.pc code 14) 4 2 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5C, 0xD3]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (subss_xmm_xmm_effect_step (place_roundf.pc code 14) 0xd3 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (subss_xmm_xmm_effect_exact (place_roundf.pc code 14) 0xd3 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 15) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 15) (subssXmmXmmEffect (π.pc code 15) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[56, 24, 55]
    (.letOp (n := 59) (.out (π.pc code 15) (subssXmmXmmEffect (π.pc code 15) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[56, 24, 55]
    (.letOp (n := 60) (.exec (π.pc code 15) (FpMasked (fun s => s.RIP = (π.pc code 15))) (subssXmmXmmEffect (π.pc code 15) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[56, 24, 55]
    (.nil)))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 15)
      [0xF3, 0x0F, 0x5C, 0xD1] (o_b3_1 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 16) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 15) (FpMasked (fun s => s.RIP = (place_roundf.pc code 15))) (subssXmmXmmEffect (place_roundf.pc code 15) 4 2 1)
      [.xmm 2, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((subssXmmXmmEffect_footprint (place_roundf.pc code 15) 4 2 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5C, 0xD1]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (subss_xmm_xmm_effect_step (place_roundf.pc code 15) 0xd1 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (subss_xmm_xmm_effect_exact (place_roundf.pc code 15) 0xd1 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 16) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 65 :=
  .letOp (n := 61) (.out (π.pc code 16) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[59, 58]
    (.letOp (n := 62) (.out (π.pc code 16) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .CF) [.xmm 2, .mxcsr] []) (.flag .CF)) #v[59, 58]
    (.letOp (n := 63) (.out (π.pc code 16) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .ZF) [.xmm 2, .mxcsr] []) (.flag .ZF)) #v[59, 58]
    (.letOp (n := 64) (.exec (π.pc code 16) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 16) + BitVec.ofNat 64 7)) 4))) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 2, .mxcsr] [])) #v[59, 58]
    (.nil))))

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 16)
      [0x0F, 0x2F, 0x15, 0x61, 0xB7, 0x00, 0x00] (o_b3_2 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 17) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 16) (FpMasked (ForAllInputs (DataLoadPre (place_roundf.pc code 16) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 1)) s ((place_roundf.pc code 16) + BitVec.ofNat 64 7)) 4))) (comissXmmM32Effect (place_roundf.pc code 16) 7 2 (.rip (place_roundf.rel32 code 1)))
      [.xmm 2, .mxcsr] [] [.mxcsr, .flags, .rip] :=
    ((comissXmmM32Effect_footprint (place_roundf.pc code 16) 7 2 (.rip (place_roundf.rel32 code 1))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x2F, 0x15, 0x61, 0xB7, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (comiss_xmm_m32_effect_step_data (place_roundf.pc code 16) 2 (.rip (place_roundf.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) comissXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (comiss_xmm_m32_effect_exact_data (place_roundf.pc code 16) 2 (.rip (place_roundf.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) comissXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 63) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 17) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 17) (addssXmmXmmEffect (π.pc code 17) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 59, 61]
    (.letOp (n := 66) (.out (π.pc code 17) (addssXmmXmmEffect (π.pc code 17) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[24, 59, 61]
    (.letOp (n := 67) (.exec (π.pc code 17) (FpMasked (fun s => s.RIP = (π.pc code 17))) (addssXmmXmmEffect (π.pc code 17) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 59, 61]
    (.nil)))

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 17)
      [0xF3, 0x0F, 0x58, 0xCA] (o_b3_3 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 18) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 17) (FpMasked (fun s => s.RIP = (place_roundf.pc code 17))) (addssXmmXmmEffect (place_roundf.pc code 17) 4 1 2)
      [.xmm 1, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addssXmmXmmEffect_footprint (place_roundf.pc code 17) 4 1 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x58, 0xCA]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (addss_xmm_xmm_effect_step (place_roundf.pc code 17) 0xca (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (addss_xmm_xmm_effect_exact (place_roundf.pc code 17) 0xca (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 18) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 18) (movapsXmmXmmEffect (π.pc code 18) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movapsXmmXmmEffect (π.pc code 18) 3 0 1) (Reg.operands [.xmm 1] [])) #v[66]
    (.nil))

theorem instr_b3_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 18)
      [0x0F, 0x28, 0xC1] (o_b3_4 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 19) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 18) (fun s => s.RIP = (place_roundf.pc code 18)) (movapsXmmXmmEffect (place_roundf.pc code 18) 3 0 1)
      [.xmm 1] [] [.xmm 0, .rip] :=
    ((movapsXmmXmmEffect_footprint (place_roundf.pc code 18) 3 0 1).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xC1]) f4
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step (place_roundf.pc code 18) 0xc1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact (place_roundf.pc code 18) 0xc1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 19) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 70) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 19)
      [0x76, 0x25] (t_b3 place_roundf) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x25])
    (fun _ => (jcc_rel8_effect_step (place_roundf.pc code 19) 6 0x25))
    (fun _ => (jcc_rel8_effect_exact (place_roundf.pc code 19) 6 0x25))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 70) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_roundf.blockAddr code 9) (fall := place_roundf.blockAddr code 4) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 20) (subssXmmM32Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 20) (subssXmmM32Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 20) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 20) + BitVec.ofNat 64 8)) 4))) (subssXmmM32Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) (entryMap (live 4)) (place_roundf.pc code 20)
      [0xF3, 0x0F, 0x5C, 0x05, 0x48, 0xB7, 0x00, 0x00] (t_b4 place_roundf) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 20) (FpMasked (ForAllInputs (DataLoadPre (place_roundf.pc code 20) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 2)) s ((place_roundf.pc code 20) + BitVec.ofNat 64 8)) 4))) (subssXmmM32Effect (place_roundf.pc code 20) 8 0 (.rip (place_roundf.rel32 code 2)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((subssXmmM32Effect_footprint (place_roundf.pc code 20) 8 0 (.rip (place_roundf.rel32 code 2))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5C, 0x05, 0x48, 0xB7, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (subss_xmm_m32_effect_step_data (place_roundf.pc code 20) 0 (.rip (place_roundf.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (subss_xmm_m32_effect_exact_data (place_roundf.pc code 20) 0 (.rip (place_roundf.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 56) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_roundf.pc code 21)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 21) (testR32R32Effect (π.pc code 21) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (testR32R32Effect (π.pc code 21) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_roundf.pc code 21)
      [0x85, 0xC0] (o_b5_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 22) := by
  have f0 := (spec_85C0 (place_roundf.pc code 21)).facts
  have r0 := (spec_85C0 (place_roundf.pc code 21)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 22) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 22)
      [0x78, 0x30] (t_b5 place_roundf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x30])
    (fun _ => (jcc_rel8_effect_step (place_roundf.pc code 22) 8 0x30))
    (fun _ => (jcc_rel8_effect_exact (place_roundf.pc code 22) 8 0x30))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_roundf.blockAddr code 11) (fall := place_roundf.blockAddr code 6) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b6 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 23) (ForAllInputs (DataRetPre (π.pc code 23))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) (entryMap (live 6)) (place_roundf.pc code 23)
      [0xC3] (t_b6 place_roundf) := by
  have f0 := (spec_C3 (place_roundf.pc code 23)).facts
  have r0 := (spec_C3 (place_roundf.pc code 23)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 56) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f0 r0 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 24) (xorpsXmmM128Effect (π.pc code 24) 7 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataAlignedLoadPre (π.pc code 24) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 24) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 24) 7 1 (.rip (π.rel32 code 3))) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place_roundf.pc code 24)
      [0x0F, 0x57, 0x0D, 0x80, 0xB4, 0x00, 0x00] (o_b7_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 25) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 24) (ForAllInputs (DataAlignedLoadPre (place_roundf.pc code 24) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 3)) s ((place_roundf.pc code 24) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (place_roundf.pc code 24) 7 1 (.rip (place_roundf.rel32 code 3)))
      [.xmm 1] [] [.xmm 1, .rip] :=
    ((xorpsXmmM128Effect_footprint (place_roundf.pc code 24) 7 1 (.rip (place_roundf.rel32 code 3))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x57, 0x0D, 0x80, 0xB4, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sseAlignedLoad (fun _ => (xorps_xmm_m128_effect_step_data (place_roundf.pc code 24) 1 (.rip (place_roundf.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseAlignedLoad (fun _ => (xorps_xmm_m128_effect_exact_data (place_roundf.pc code 24) 1 (.rip (place_roundf.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 25) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 25)
      [0xEB, 0xBE] (t_b7 place_roundf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xBE])
    (fun hl => (jmp_rel8_effect_step_data (place_roundf.pc code 25) 0xbe (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_roundf.pc code 25) 0xbe (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_roundf.blockAddr code 2) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 26) (pxorXmmXmmEffect (π.pc code 26) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (pxorXmmXmmEffect (π.pc code 26) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place_roundf.pc code 26)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b8_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 27) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 26) (fun s => s.RIP = (place_roundf.pc code 26)) (pxorXmmXmmEffect (place_roundf.pc code 26) 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_roundf.pc code 26) 4 1 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_roundf.pc code 26) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_roundf.pc code 26) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 27) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xfc)) s ((π.pc code 27) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 27) 6 2 (.sib 4 none 0 (.d8 0xfc))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[25, 4]
    (.nil)

theorem instr_b8_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 27)
      [0xF3, 0x0F, 0x11, 0x54, 0x24, 0xFC] (o_b8_1 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 28) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 27) (ForAllInputs (DataStorePre (place_roundf.pc code 27) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xfc)) s ((place_roundf.pc code 27) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (place_roundf.pc code 27) 6 2 (.sib 4 none 0 (.d8 0xfc)))
      [.xmm 2, .gpr 4] [] [.rip] :=
    ((movssM32XmmEffect_footprint (place_roundf.pc code 27) 6 2 (.sib 4 none 0 (.d8 0xfc))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x11, 0x54, 0x24, 0xFC]) f1
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movss_m32_xmm_effect_step_data (place_roundf.pc code 27) 2 (.sib 4 none 0 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movss_m32_xmm_effect_exact_data (place_roundf.pc code 27) 2 (.sib 4 none 0 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 28) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 28) (mulssXmmXmmEffect (π.pc code 28) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 59) (.out (π.pc code 28) (mulssXmmXmmEffect (π.pc code 28) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 55, 39]
    (.letOp (n := 60) (.exec (π.pc code 28) (FpMasked (fun s => s.RIP = (π.pc code 28))) (mulssXmmXmmEffect (π.pc code 28) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 55, 39]
    (.nil)))

theorem instr_b8_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 28)
      [0xF3, 0x0F, 0x59, 0xC1] (o_b8_2 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 29) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 28) (FpMasked (fun s => s.RIP = (place_roundf.pc code 28))) (mulssXmmXmmEffect (place_roundf.pc code 28) 4 0 1)
      [.xmm 0, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulssXmmXmmEffect_footprint (place_roundf.pc code 28) 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xC1]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step (place_roundf.pc code 28) 0xc1 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact (place_roundf.pc code 28) 0xc1 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 29) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 29) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 62) (.out (π.pc code 29) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 29) (ForAllInputs (DataRetPre (π.pc code 29))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64) (some ⟨61, by decide⟩)))))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 29)
      [0xC3] (t_b8 place_roundf) := by
  have f3 := (spec_C3 (place_roundf.pc code 29)).facts
  have r3 := (spec_C3 (place_roundf.pc code 29)).run cm blockCode
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f3 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 62) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f3 r3 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 30) (movssXmmM32Effect (π.pc code 30) 8 1 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 30) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 30) 8 1 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place_roundf.pc code 30)
      [0xF3, 0x0F, 0x10, 0x0D, 0x2F, 0xB7, 0x00, 0x00] (o_b9_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 31) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 30) (ForAllInputs (DataLoadPre (place_roundf.pc code 30) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 4)) s ((place_roundf.pc code 30) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (place_roundf.pc code 30) 8 1 (.rip (place_roundf.rel32 code 4)))
      [] [] [.xmm 1, .rip] :=
    ((movssXmmM32Effect_footprint (place_roundf.pc code 30) 8 1 (.rip (place_roundf.rel32 code 4))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x0D, 0x2F, 0xB7, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_roundf.pc code 30) 1 (.rip (place_roundf.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_roundf.pc code 30) 1 (.rip (place_roundf.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 31) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 31) (comissXmmXmmEffect (π.pc code 31) 3 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 31) (comissXmmXmmEffect (π.pc code 31) 3 1 2) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 2, .mxcsr] []) (.flag .CF)) #v[55, 25, 39]
    (.letOp (n := 59) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (comissXmmXmmEffect (π.pc code 31) 3 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.nil)))

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 31)
      [0x0F, 0x2F, 0xCA] (o_b9_1 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 32) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 31) (FpMasked (fun s => s.RIP = (place_roundf.pc code 31))) (comissXmmXmmEffect (place_roundf.pc code 31) 3 1 2)
      [.xmm 1, .xmm 2, .mxcsr] [] [.mxcsr, .flags, .rip] :=
    ((comissXmmXmmEffect_footprint (place_roundf.pc code 31) 3 1 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x2F, 0xCA]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (comiss_xmm_xmm_effect_step (place_roundf.pc code 31) 0xca (by kernel_decide)) comissXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (comiss_xmm_xmm_effect_exact (place_roundf.pc code 31) 0xca (by kernel_decide)) comissXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 32) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 32)
      [0x72, 0xD6] (t_b9 place_roundf) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x72, 0xD6])
    (fun _ => (jcc_rel8_effect_step (place_roundf.pc code 32) 2 0xd6))
    (fun _ => (jcc_rel8_effect_exact (place_roundf.pc code 32) 2 0xd6))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_roundf.blockAddr code 5) (fall := place_roundf.blockAddr code 10) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 33) (addssXmmM32Effect (π.pc code 33) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 33) (addssXmmM32Effect (π.pc code 33) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 33) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 33) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 33) 8 0 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.nil)))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place_roundf.pc code 33)
      [0xF3, 0x0F, 0x58, 0x05, 0x16, 0xB7, 0x00, 0x00] (o_b10_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 34) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 33) (FpMasked (ForAllInputs (DataLoadPre (place_roundf.pc code 33) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 5)) s ((place_roundf.pc code 33) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (place_roundf.pc code 33) 8 0 (.rip (place_roundf.rel32 code 5)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((addssXmmM32Effect_footprint (place_roundf.pc code 33) 8 0 (.rip (place_roundf.rel32 code 5))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x58, 0x05, 0x16, 0xB7, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (addss_xmm_m32_effect_step_data (place_roundf.pc code 33) 0 (.rip (place_roundf.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (addss_xmm_m32_effect_exact_data (place_roundf.pc code 33) 0 (.rip (place_roundf.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 34) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b10 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 34)
      [0xEB, 0xCC] (t_b10 place_roundf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xCC])
    (fun hl => (jmp_rel8_effect_step_data (place_roundf.pc code 34) 0xcc (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_roundf.pc code 34) 0xcc (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_roundf.blockAddr code 5) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 35) (xorpsXmmM128Effect (π.pc code 35) 7 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataAlignedLoadPre (π.pc code 35) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 35) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 35) 7 0 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place_roundf.pc code 35)
      [0x0F, 0x57, 0x05, 0x51, 0xB4, 0x00, 0x00] (o_b11_0 place_roundf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 36) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_roundf.pc code 35) (ForAllInputs (DataAlignedLoadPre (place_roundf.pc code 35) (fun s => AddrMode.addr (.rip (place_roundf.rel32 code 6)) s ((place_roundf.pc code 35) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (place_roundf.pc code 35) 7 0 (.rip (place_roundf.rel32 code 6)))
      [.xmm 0] [] [.xmm 0, .rip] :=
    ((xorpsXmmM128Effect_footprint (place_roundf.pc code 35) 7 0 (.rip (place_roundf.rel32 code 6))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x57, 0x05, 0x51, 0xB4, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sseAlignedLoad (fun _ => (xorps_xmm_m128_effect_step_data (place_roundf.pc code 35) 0 (.rip (place_roundf.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseAlignedLoad (fun _ => (xorps_xmm_m128_effect_exact_data (place_roundf.pc code 35) 0 (.rip (place_roundf.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_roundf.pc code 36) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 36) (ForAllInputs (DataRetPre (π.pc code 36))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_roundf.pc code 36)
      [0xC3] (t_b11 place_roundf) := by
  have f1 := (spec_C3 (place_roundf.pc code 36)).facts
  have r1 := (spec_C3 (place_roundf.pc code 36)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x66, 0x0F, 0x7E, 0xC0] (o_b0_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x89, 0xC2] (o_b0_1 π)
    (.cons rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0xC1, 0xEA, 0x17] (o_b0_2 π)
    (.cons rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x0F, 0xB6, 0xCA] (o_b0_3 π)
    (.cons rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x80, 0xFA, 0x95] (o_b0_4 π)
    (.last rmap%[(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x77, 0x3F] 1 (t_b0 π))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b0 place_roundf) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b0 : ∀ x ∈ codeRange (place_roundf.blockAddr code 0) (instrs_b0 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x6fc8 17 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 0 (b0 place_roundf) (instrs_b0 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 6) [0x0F, 0x28, 0xC8] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x85, 0xC0] (o_b1_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x78, 0x39] 1 (t_b1 π)))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b1 place_roundf) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b1 : ∀ x ∈ codeRange (place_roundf.blockAddr code 1) (instrs_b1 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x6fd9 7 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 1 (b1 place_roundf) (instrs_b1 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 9) [0xF3, 0x0F, 0x10, 0x1D, 0x78, 0xB7, 0x00, 0x00] (o_b2_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x0F, 0x28, 0xD1] (o_b2_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0xF3, 0x0F, 0x58, 0xD3] (o_b2_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x83, 0xF9, 0x7D] (o_b2_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0x76, 0x2E] 1 (t_b2 π)))))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b2 place_roundf) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b2 : ∀ x ∈ codeRange (place_roundf.blockAddr code 2) (instrs_b2 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x6fe0 20 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 2 (b2 place_roundf) (instrs_b2 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 14) [0xF3, 0x0F, 0x5C, 0xD3] (o_b3_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0xF3, 0x0F, 0x5C, 0xD1] (o_b3_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x0F, 0x2F, 0x15, 0x61, 0xB7, 0x00, 0x00] (o_b3_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0xF3, 0x0F, 0x58, 0xCA] (o_b3_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0x0F, 0x28, 0xC1] (o_b3_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x76, 0x25] 1 (t_b3 π))))))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b3 place_roundf) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b3 : ∀ x ∈ codeRange (place_roundf.blockAddr code 3) (instrs_b3 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x6ff4 24 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 3 (b3 place_roundf) (instrs_b3 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 20) [0xF3, 0x0F, 0x5C, 0x05, 0x48, 0xB7, 0x00, 0x00] 1 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b4 place_roundf) :=
  .last (last_b4 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b4 : ∀ x ∈ codeRange (place_roundf.blockAddr code 4) (instrs_b4 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x700c 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 4 (b4 place_roundf) (instrs_b4 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 21) [0x85, 0xC0] (o_b5_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0x78, 0x30] 1 (t_b5 π))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b5 place_roundf) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b5 : ∀ x ∈ codeRange (place_roundf.blockAddr code 5) (instrs_b5 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x7014 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 5 (b5 place_roundf) (instrs_b5 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 6)) (π.pc code 23) [0xC3] 1 (t_b6 π)

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b6 place_roundf) :=
  .last (last_b6 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b6 : ∀ x ∈ codeRange (place_roundf.blockAddr code 6) (instrs_b6 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x7018 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 6 (b6 place_roundf) (instrs_b6 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 24) [0x0F, 0x57, 0x0D, 0x80, 0xB4, 0x00, 0x00] (o_b7_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0xEB, 0xBE] 1 (t_b7 π))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b7 place_roundf) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b7 : ∀ x ∈ codeRange (place_roundf.blockAddr code 7) (instrs_b7 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x7019 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 7 (b7 place_roundf) (instrs_b7 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 26) [0x66, 0x0F, 0xEF, 0xC9] (o_b8_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0xF3, 0x0F, 0x11, 0x54, 0x24, 0xFC] (o_b8_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0xF3, 0x0F, 0x59, 0xC1] (o_b8_2 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 29) [0xC3] 1 (t_b8 π))))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b8 place_roundf) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b8_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b8 : ∀ x ∈ codeRange (place_roundf.blockAddr code 8) (instrs_b8 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x7022 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 8 (b8 place_roundf) (instrs_b8 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 30) [0xF3, 0x0F, 0x10, 0x0D, 0x2F, 0xB7, 0x00, 0x00] (o_b9_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0x0F, 0x2F, 0xCA] (o_b9_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0x72, 0xD6] 1 (t_b9 π)))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b9 place_roundf) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b9 : ∀ x ∈ codeRange (place_roundf.blockAddr code 9) (instrs_b9 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x7031 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 9 (b9 place_roundf) (instrs_b9 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 33) [0xF3, 0x0F, 0x58, 0x05, 0x16, 0xB7, 0x00, 0x00] (o_b10_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0xEB, 0xCC] 1 (t_b10 π))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b10 place_roundf) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b10 : ∀ x ∈ codeRange (place_roundf.blockAddr code 10) (instrs_b10 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x703e 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 10 (b10 place_roundf) (instrs_b10 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 35) [0x0F, 0x57, 0x05, 0x51, 0xB4, 0x00, 0x00] (o_b11_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0xC3] 1 (t_b11 π))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_roundf ctx (ir place_roundf)) blockCode (instrs_b11 place_roundf) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b11 : ∀ x ∈ codeRange (place_roundf.blockAddr code 11) (instrs_b11 place_roundf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x7048 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_roundf ctx (ir place_roundf) 11 (b11 place_roundf) (instrs_b11 place_roundf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b11 place_roundf]

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (.nil (blocks_past place_roundf))

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place_roundf :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place_roundf :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_roundf :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_roundf :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_roundf :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_roundf :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_roundf :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_roundf :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_roundf :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_roundf :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_roundf :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_roundf ctx (ir place_roundf) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_roundf ctx (ir place_roundf) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.roundf
