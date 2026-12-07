/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.powf
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtsd2ss
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvtss2sd
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.powf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_660F7EC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x7E, 0xC0] (fun s => s.RIP = p) (movdR32XmmEffect p 4 0 0)
      [.xmm 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x7E, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_r32_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_r32_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movdR32XmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_31FF (p : BitVec 64) :
    EngineSpec p [0x31, 0xFF] (fun s => s.RIP = p) (xorR32R32Effect p 2 7 7)
      [] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 7).facts pre_rip)

private theorem spec_81FEFEFFFFFE (p : BitVec 64) :
    EngineSpec p [0x81, 0xFE, 0xFE, 0xFF, 0xFF, 0xFE] (fun s => s.RIP = p) (cmpR32Imm32Effect p 6 6 0xfefffffe)
      [.gpr 6] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xFE, 0xFE, 0xFF, 0xFF, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step p 0xfe 0xfefffffe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact p 0xfe 0xfefffffe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm32Effect_footprint p 6 6 0xfefffffe).facts pre_rip)

private theorem spec_89D1 (p : BitVec 64) :
    EngineSpec p [0x89, 0xD1] (fun s => s.RIP = p) (movR32R32Effect p 2 1 2)
      [.gpr 2] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 1 2).facts pre_rip)

private theorem spec_F20F59C2 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x59, 0xC2] (FpMasked (fun s => s.RIP = p)) (mulsdXmmXmmEffect p 4 0 2)
      [.xmm 0, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step p 0xc2 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact p 0xc2 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulsdXmmXmmEffect_footprint p 4 0 2).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F20F59CE (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x59, 0xCE] (FpMasked (fun s => s.RIP = p)) (mulsdXmmXmmEffect p 4 1 6)
      [.xmm 1, .xmm 6, .mxcsr] [] [.mxcsr, .xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xCE]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step p 0xce (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact p 0xce (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulsdXmmXmmEffect_footprint p 4 1 6).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F20F59C1 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x59, 0xC1] (FpMasked (fun s => s.RIP = p)) (mulsdXmmXmmEffect p 4 0 1)
      [.xmm 0, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step p 0xc1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact p 0xc1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulsdXmmXmmEffect_footprint p 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F20F58C2 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x58, 0xC2] (FpMasked (fun s => s.RIP = p)) (addsdXmmXmmEffect p 4 0 2)
      [.xmm 0, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step p 0xc2 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact p 0xc2 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addsdXmmXmmEffect_footprint p 4 0 2).facts (FpMasked.of_stateOf (by decide) pre_rip))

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
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_powf.pc code 0)
      [0x66, 0x0F, 0x7E, 0xC0] (o_b0_0 place_powf)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 1) := by
  have f0 := (spec_660F7EC0 (place_powf.pc code 0)).facts
  have r0 := (spec_660F7EC0 (place_powf.pc code 0)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movdR32XmmEffect (π.pc code 1) 4 2 1) (EffectPart.reads (.reg (.gpr 2)) [.xmm 1] []) (.reg (.gpr 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movdR32XmmEffect (π.pc code 1) 4 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 1)
      [0x66, 0x0F, 0x7E, 0xCA] (o_b0_1 place_powf)
      rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 1) (fun s => s.RIP = (place_powf.pc code 1)) (movdR32XmmEffect (place_powf.pc code 1) 4 2 1)
      [.xmm 1] [] [.reg 2, .rip] :=
    ((movdR32XmmEffect_footprint (place_powf.pc code 1) 4 2 1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x7E, 0xCA]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_r32_xmm_effect_step (place_powf.pc code 1) 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_r32_xmm_effect_exact (place_powf.pc code 1) 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (movapsXmmXmmEffect (π.pc code 2) 3 3 1) (EffectPart.reads (.reg (.xmm 3)) [.xmm 1] []) (.reg (.xmm 3))) #v[24]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movapsXmmXmmEffect (π.pc code 2) 3 3 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 2)
      [0x0F, 0x28, 0xD9] (o_b0_2 place_powf)
      rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 2) (fun s => s.RIP = (place_powf.pc code 2)) (movapsXmmXmmEffect (place_powf.pc code 2) 3 3 1)
      [.xmm 1] [] [.xmm 3, .rip] :=
    ((movapsXmmXmmEffect_footprint (place_powf.pc code 2) 3 3 1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xD9]) f2
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step (place_powf.pc code 2) 0xd9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact (place_powf.pc code 2) 0xd9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (leaR32Effect (π.pc code 3) 3 1 (.sib 2 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 2] []) (.reg (.gpr 1))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR32Effect (π.pc code 3) 3 1 (.sib 2 (some 2) 0 .none)) (Reg.operands [.gpr 2, .gpr 2] [])) #v[57, 57]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 3)
      [0x8D, 0x0C, 0x12] (o_b0_3 place_powf)
      rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 3) (fun s => s.RIP = (place_powf.pc code 3)) (leaR32Effect (place_powf.pc code 3) 3 1 (.sib 2 (some 2) 0 .none))
      [.gpr 2, .gpr 2] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place_powf.pc code 3) 3 1 (.sib 2 (some 2) 0 .none)).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x0C, 0x12]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_powf.pc code 3) 1 (.sib 2 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_powf.pc code 3) 1 (.sib 2 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (leaR32Effect (π.pc code 4) 6 7 (.base 0 (.d32 0xff800000))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR32Effect (π.pc code 4) 6 7 (.base 0 (.d32 0xff800000))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 4)
      [0x8D, 0xB8, 0x00, 0x00, 0x80, 0xFF] (o_b0_4 place_powf)
      rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 4) (fun s => s.RIP = (place_powf.pc code 4)) (leaR32Effect (place_powf.pc code 4) 6 7 (.base 0 (.d32 0xff800000)))
      [.gpr 0] [] [.reg 7, .rip] :=
    ((leaR32Effect_footprint (place_powf.pc code 4) 6 7 (.base 0 (.d32 0xff800000))).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0xB8, 0x00, 0x00, 0x80, 0xFF]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_powf.pc code 4) 7 (.base 0 (.d32 0xff800000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_powf.pc code 4) 7 (.base 0 (.d32 0xff800000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (leaR32Effect (π.pc code 5) 3 6 (.base 1 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR32Effect (π.pc code 5) 3 6 (.base 1 (.d8 0xff))) (Reg.operands [.gpr 1] [])) #v[61]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 5)
      [0x8D, 0x71, 0xFF] (o_b0_5 place_powf)
      rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 5) (fun s => s.RIP = (place_powf.pc code 5)) (leaR32Effect (place_powf.pc code 5) 3 6 (.base 1 (.d8 0xff)))
      [.gpr 1] [] [.reg 6, .rip] :=
    ((leaR32Effect_footprint (place_powf.pc code 5) 3 6 (.base 1 (.d8 0xff))).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x71, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_powf.pc code 5) 6 (.base 1 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_powf.pc code 5) 6 (.base 1 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 70 :=
  .letOp (n := 67) (.out (π.pc code 6) (cmpR32Imm32Effect (π.pc code 6) 6 7 0x7effffff) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[63]
    (.letOp (n := 68) (.out (π.pc code 6) (cmpR32Imm32Effect (π.pc code 6) 6 7 0x7effffff) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[63]
    (.letOp (n := 69) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR32Imm32Effect (π.pc code 6) 6 7 0x7effffff) (Reg.operands [.gpr 7] [])) #v[63]
    (.nil)))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 6)
      [0x81, 0xFF, 0xFF, 0xFF, 0xFF, 0x7E] (o_b0_6 place_powf)
      rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 6) (fun s => s.RIP = (place_powf.pc code 6)) (cmpR32Imm32Effect (place_powf.pc code 6) 6 7 0x7effffff)
      [.gpr 7] [] [.flags, .rip] :=
    ((cmpR32Imm32Effect_footprint (place_powf.pc code 6) 6 7 0x7effffff).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xFF, 0xFF, 0xFF, 0xFF, 0x7E]) f6
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step (place_powf.pc code 6) 0xff 0x7effffff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact (place_powf.pc code 6) 0xff 0x7effffff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 68) f6 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.pure (condOp 7)) #v[67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 7, RegMap.args [(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 7)
      [0x0F, 0x87, 0x44, 0x01, 0x00, 0x00] (t_b0 place_powf) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x87, 0x44, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_powf.pc code 7) 7 0x144))
    (fun _ => (jcc_rel32_effect_exact (place_powf.pc code 7) 7 0x144))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 70) r7 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_powf.blockAddr code 7) (fall := place_powf.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 8) (xorR32R32Effect (π.pc code 8) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (xorR32R32Effect (π.pc code 8) 2 7 7) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_powf.pc code 8)
      [0x31, 0xFF] (o_b1_0 place_powf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 9) := by
  have f0 := (spec_31FF (place_powf.pc code 8)).facts
  have r0 := (spec_31FF (place_powf.pc code 8)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 9) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 6 0xfefffffe) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 58) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 6 0xfefffffe) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm32Effect (π.pc code 9) 6 6 0xfefffffe) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil)))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 9)
      [0x81, 0xFE, 0xFE, 0xFF, 0xFF, 0xFE] (o_b1_1 place_powf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 10) := by
  have f1 := (spec_81FEFEFFFFFE (place_powf.pc code 9)).facts
  have r1 := (spec_81FEFEFFFFFE (place_powf.pc code 9)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 10) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 10)
      [0x0F, 0x87, 0xC3, 0x01, 0x00, 0x00] (t_b1 place_powf) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x87, 0xC3, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_powf.pc code 10) 7 0x1c3))
    (fun _ => (jcc_rel32_effect_exact (place_powf.pc code 10) 7 0x1c3))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_powf.blockAddr code 18) (fall := place_powf.blockAddr code 2) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 11) (leaR32Effect (π.pc code 11) 6 2 (.base 0 (.d32 0xc0cd0000))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (leaR32Effect (π.pc code 11) 6 2 (.base 0 (.d32 0xc0cd0000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_powf.pc code 11)
      [0x8D, 0x90, 0x00, 0x00, 0xCD, 0xC0] (o_b2_0 place_powf)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 12) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 11) (fun s => s.RIP = (place_powf.pc code 11)) (leaR32Effect (place_powf.pc code 11) 6 2 (.base 0 (.d32 0xc0cd0000)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((leaR32Effect_footprint (place_powf.pc code 11) 6 2 (.base 0 (.d32 0xc0cd0000))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x90, 0x00, 0x00, 0xCD, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_powf.pc code 11) 2 (.base 0 (.d32 0xc0cd0000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_powf.pc code 11) 2 (.base 0 (.d32 0xc0cd0000)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 12) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 12) (pxorXmmXmmEffect (π.pc code 12) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (pxorXmmXmmEffect (π.pc code 12) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 12)
      [0x66, 0x0F, 0xEF, 0xD2] (o_b2_1 place_powf)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 13) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 12) (fun s => s.RIP = (place_powf.pc code 12)) (pxorXmmXmmEffect (place_powf.pc code 12) 4 2 2)
      [.xmm 2, .xmm 2] [] [.xmm 2, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_powf.pc code 12) 4 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_powf.pc code 12) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_powf.pc code 12) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 13) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 13)
      [0x48, 0x8D, 0x35, 0x59, 0xBC, 0x00, 0x00] (o_b2_2 place_powf)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 14) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 13) (fun s => s.RIP = (place_powf.pc code 13)) (leaR64Effect (place_powf.pc code 13) 6 (.rip (place_powf.rel32 code 0)))
      [] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (place_powf.pc code 13) 6 (.rip (place_powf.rel32 code 0))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x35, 0x59, 0xBC, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_powf.pc code 13) 0x48 (by kernel_decide) 6 (.rip (place_powf.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_powf.pc code 13) 0x48 (by kernel_decide) 6 (.rip (place_powf.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 14) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 14) (movsdXmmM64Effect (π.pc code 14) 8 5 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 5)) [] []) (.reg (.xmm 5))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 14) 8 5 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 14)
      [0xF2, 0x0F, 0x10, 0x2D, 0x89, 0xBA, 0x00, 0x00] (o_b2_3 place_powf)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 15) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 14) (ForAllInputs (DataLoadPre (place_powf.pc code 14) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 1)) s ((place_powf.pc code 14) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 14) 8 5 (.rip (place_powf.rel32 code 1)))
      [] [] [.xmm 5, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 14) 8 5 (.rip (place_powf.rel32 code 1))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x2D, 0x89, 0xBA, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 14) 5 (.rip (place_powf.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 14) 5 (.rip (place_powf.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 15) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 15) (movR32R32Effect (π.pc code 15) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32R32Effect (π.pc code 15) 2 1 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b2_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 15)
      [0x89, 0xD1] (o_b2_4 place_powf)
      rmap%[(0, 0), (1, 63), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 16) := by
  have f4 := (spec_89D1 (place_powf.pc code 15)).facts
  have r4 := (spec_89D1 (place_powf.pc code 15)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 63), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 16) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 16) (andR32Imm32Effect (π.pc code 16) 6 2 0xff800000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (andR32Imm32Effect (π.pc code 16) 6 2 0xff800000) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b2_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 16)
      [0x81, 0xE2, 0x00, 0x00, 0x80, 0xFF] (o_b2_5 place_powf)
      rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 17) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 16) (fun s => s.RIP = (place_powf.pc code 16)) (andR32Imm32Effect (place_powf.pc code 16) 6 2 0xff800000)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR32Imm32Effect_footprint (place_powf.pc code 16) 6 2 0xff800000).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE2, 0x00, 0x00, 0x80, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step (place_powf.pc code 16) 0xe2 0xff800000 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact (place_powf.pc code 16) 0xe2 0xff800000 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 17) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 17) (pxorXmmXmmEffect (π.pc code 17) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[27, 27]
    (.letOp (n := 68) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (pxorXmmXmmEffect (π.pc code 17) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[27, 27]
    (.nil))

theorem instr_b2_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 27), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 17)
      [0x66, 0x0F, 0xEF, 0xE4] (o_b2_6 place_powf)
      rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 67), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 18) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 17) (fun s => s.RIP = (place_powf.pc code 17)) (pxorXmmXmmEffect (place_powf.pc code 17) 4 4 4)
      [.xmm 4, .xmm 4] [] [.xmm 4, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_powf.pc code 17) 4 4 4).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xE4]) f6
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_powf.pc code 17) 0xe4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_powf.pc code 17) 0xe4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 67), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 18) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 18) (cvtss2sdXmmXmmEffect (π.pc code 18) 4 3 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[26, 26, 39]
    (.letOp (n := 70) (.out (π.pc code 18) (cvtss2sdXmmXmmEffect (π.pc code 18) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3, .mxcsr] []) (.reg (.xmm 3))) #v[26, 26, 39]
    (.letOp (n := 71) (.exec (π.pc code 18) (FpMasked (fun s => s.RIP = (π.pc code 18))) (cvtss2sdXmmXmmEffect (π.pc code 18) 4 3 3) (Reg.operands [.xmm 3, .xmm 3, .mxcsr] [])) #v[26, 26, 39]
    (.nil)))

theorem instr_b2_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 26), (27, 67), (28, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 18)
      [0xF3, 0x0F, 0x5A, 0xDB] (o_b2_7 place_powf)
      rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 19) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 18) (FpMasked (fun s => s.RIP = (place_powf.pc code 18))) (cvtss2sdXmmXmmEffect (place_powf.pc code 18) 4 3 3)
      [.xmm 3, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 3, .rip] :=
    ((cvtss2sdXmmXmmEffect_footprint (place_powf.pc code 18) 4 3 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5A, 0xDB]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_step (place_powf.pc code 18) 0xdb (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_exact (place_powf.pc code 18) 0xdb (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f7 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 19) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 19) (shrR32Effect (π.pc code 19) 3 1 19) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 73) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (shrR32Effect (π.pc code 19) 3 1 19) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.nil))

theorem instr_b2_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 19)
      [0xC1, 0xE9, 0x13] (o_b2_8 place_powf)
      rmap%[(0, 0), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 20) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 19) (fun s => s.RIP = (place_powf.pc code 19)) (shrR32Effect (place_powf.pc code 19) 3 1 19)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    ((shrR32Effect_footprint (place_powf.pc code 19) 3 1 19).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xE9, 0x13]) f8
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step (place_powf.pc code 19) 0xe9 0x13 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact (place_powf.pc code 19) 0xe9 0x13 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 0), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 20) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 20) (subR32R32Effect (π.pc code 20) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 65]
    (.letOp (n := 75) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (subR32R32Effect (π.pc code 20) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 65]
    (.nil))

theorem instr_b2_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 0), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 20)
      [0x29, 0xD0] (o_b2_9 place_powf)
      rmap%[(0, 74), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 21) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 20) (fun s => s.RIP = (place_powf.pc code 20)) (subR32R32Effect (place_powf.pc code 20) 2 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_powf.pc code 20) 2 0 2).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xD0]) f9
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_powf.pc code 20) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_powf.pc code 20) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 74), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 21) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 76 78 :=
  .letOp (n := 76) (.out (π.pc code 21) (movsdXmmM64Effect (π.pc code 21) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 77) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 21) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 21) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) engineMachine cm blockCode rmap%[(0, 74), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 21)
      [0xF2, 0x0F, 0x10, 0x05, 0x54, 0xBD, 0x00, 0x00] (o_b2_10 place_powf)
      rmap%[(0, 74), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 22) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 21) (ForAllInputs (DataLoadPre (place_powf.pc code 21) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 2)) s ((place_powf.pc code 21) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 21) 8 0 (.rip (place_powf.rel32 code 2)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 21) 8 0 (.rip (place_powf.rel32 code 2))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0x54, 0xBD, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 21) 0 (.rip (place_powf.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 21) 0 (.rip (place_powf.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 76) (InstrInsideOn.out (n := 76) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 74), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 22) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 80 :=
  .letOp (n := 78) (.out (π.pc code 22) (sarR32Effect (π.pc code 22) 3 2 23) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[65]
    (.letOp (n := 79) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (sarR32Effect (π.pc code 22) 3 2 23) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.nil))

theorem instr_b2_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(0, 74), (1, 72), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 22)
      [0xC1, 0xFA, 0x17] (o_b2_11 place_powf)
      rmap%[(0, 74), (1, 72), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 23) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 22) (fun s => s.RIP = (place_powf.pc code 22)) (sarR32Effect (place_powf.pc code 22) 3 2 23)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((sarR32Effect_footprint (place_powf.pc code 22) 3 2 23).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xFA, 0x17]) f11
    (fun tsc pf => (StepEffectAt.of_model (sar_r32_imm8_effect_step (place_powf.pc code 22) 0xfa 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r32_imm8_effect_exact (place_powf.pc code 22) 0xfa 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f11 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 74), (1, 72), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 23) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 80 82 :=
  .letOp (n := 80) (.out (π.pc code 23) (andR32Imm8Effect (π.pc code 23) 3 1 0xf) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[72]
    (.letOp (n := 81) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (andR32Imm8Effect (π.pc code 23) 3 1 0xf) (Reg.operands [.gpr 1] [])) #v[72]
    (.nil))

theorem instr_b2_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) engineMachine cm blockCode rmap%[(0, 74), (1, 72), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 23)
      [0x83, 0xE1, 0x0F] (o_b2_12 place_powf)
      rmap%[(0, 74), (1, 80), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 24) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 23) (fun s => s.RIP = (place_powf.pc code 23)) (andR32Imm8Effect (place_powf.pc code 23) 3 1 0xf)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_powf.pc code 23) 3 1 0xf).facts pre_rip)
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE1, 0x0F]) f12
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place_powf.pc code 23) 0xe1 0xf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place_powf.pc code 23) 0xe1 0xf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f12 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 74), (1, 80), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 24) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 82 :=
  .letOp (n := 82) (.out (π.pc code 24) (cvtsi2sdXmmR32Effect (π.pc code 24) 4 4 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .gpr 2, .mxcsr] []) (.reg (.mxcsr))) #v[67, 78, 69]
    (.letOp (n := 83) (.out (π.pc code 24) (cvtsi2sdXmmR32Effect (π.pc code 24) 4 4 2) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .gpr 2, .mxcsr] []) (.reg (.xmm 4))) #v[67, 78, 69]
    (.letOp (n := 84) (.exec (π.pc code 24) (FpMasked (fun s => s.RIP = (π.pc code 24))) (cvtsi2sdXmmR32Effect (π.pc code 24) 4 4 2) (Reg.operands [.xmm 4, .gpr 2, .mxcsr] [])) #v[67, 78, 69]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 74), (1, 80), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 83), (28, 61), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩))))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 82) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 74), (1, 80), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 67), (28, 61), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 24)
      [0xF2, 0x0F, 0x2A, 0xE2] (t_b2 place_powf) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 24) (FpMasked (fun s => s.RIP = (place_powf.pc code 24))) (cvtsi2sdXmmR32Effect (place_powf.pc code 24) 4 4 2)
      [.xmm 4, .gpr 2, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((cvtsi2sdXmmR32Effect_footprint (place_powf.pc code 24) 4 4 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2A, 0xE2]) f13
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtsi2sd_xmm_r32_effect_step (place_powf.pc code 24) 0xe2 (by kernel_decide)) cvtsi2sdXmmR32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtsi2sd_xmm_r32_effect_exact (place_powf.pc code 24) 0xe2 (by kernel_decide)) cvtsi2sdXmmR32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 82) (InstrLastInside.out (n := 82) f13 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 83) f13 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 84) (ρ' := rmap%[(0, 74), (1, 80), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 83), (28, 61), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_powf.pc code 25)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 85) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 25) (movdXmmR32Effect (π.pc code 25) 4 7 0) (EffectPart.reads (.reg (.xmm 7)) [.gpr 0] []) (.reg (.xmm 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movdXmmR32Effect (π.pc code 25) 4 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_powf.pc code 25)
      [0x66, 0x0F, 0x6E, 0xF8] (o_b3_0 place_powf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 26) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 25) (fun s => s.RIP = (place_powf.pc code 25)) (movdXmmR32Effect (place_powf.pc code 25) 4 7 0)
      [.gpr 0] [] [.xmm 7, .rip] :=
    ((movdXmmR32Effect_footprint (place_powf.pc code 25) 4 7 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6E, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_xmm_r32_effect_step (place_powf.pc code 25) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_xmm_r32_effect_exact (place_powf.pc code 25) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 26) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 26) (shlR64Effect (π.pc code 26) 4 1 4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (shlR64Effect (π.pc code 26) 4 1 4) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.nil))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 26)
      [0x48, 0xC1, 0xE1, 0x04] (o_b3_1 place_powf)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 27) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 26) (fun s => s.RIP = (place_powf.pc code 26)) (shlR64Effect (place_powf.pc code 26) 4 1 4)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    ((shlR64Effect_footprint (place_powf.pc code 26) 4 1 4).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE1, 0x04]) f1
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place_powf.pc code 26) 0x48 0xe1 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place_powf.pc code 26) 0x48 0xe1 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 27) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 27) (cvtss2sdXmmXmmEffect (π.pc code 27) 4 2 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[25, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 27) (cvtss2sdXmmXmmEffect (π.pc code 27) 4 2 7) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 7, .mxcsr] []) (.reg (.xmm 2))) #v[25, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 27) (FpMasked (fun s => s.RIP = (π.pc code 27))) (cvtss2sdXmmXmmEffect (π.pc code 27) 4 2 7) (Reg.operands [.xmm 2, .xmm 7, .mxcsr] [])) #v[25, 55, 39]
    (.nil)))

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 27)
      [0xF3, 0x0F, 0x5A, 0xD7] (o_b3_2 place_powf)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 28) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 27) (FpMasked (fun s => s.RIP = (place_powf.pc code 27))) (cvtss2sdXmmXmmEffect (place_powf.pc code 27) 4 2 7)
      [.xmm 2, .xmm 7, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((cvtss2sdXmmXmmEffect_footprint (place_powf.pc code 27) 4 2 7).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5A, 0xD7]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_step (place_powf.pc code 27) 0xd7 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_exact (place_powf.pc code 27) 0xd7 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 28) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 28) (addR64R64Effect (π.pc code 28) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[57, 6]
    (.letOp (n := 63) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR64R64Effect (π.pc code 28) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 6]
    (.nil))

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 28)
      [0x48, 0x01, 0xF1] (o_b3_3 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 29) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 28) (fun s => s.RIP = (place_powf.pc code 28)) (addR64R64Effect (place_powf.pc code 28) 1 6)
      [.gpr 1, .gpr 6] [] [.reg 1, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_powf.pc code 28) 1 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xF1]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_powf.pc code 28) 0x48 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_powf.pc code 28) 0x48 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 29) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 67 :=
  .letOp (n := 64) (.out (π.pc code 29) (mulsdXmmM64Effect (π.pc code 29) 4 2 (.base 1 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 1] []) (.reg (.mxcsr))) #v[60, 59, 62]
    (.letOp (n := 65) (.out (π.pc code 29) (mulsdXmmM64Effect (π.pc code 29) 4 2 (.base 1 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 1] []) (.reg (.xmm 2))) #v[60, 59, 62]
    (.letOp (n := 66) (.exec (π.pc code 29) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8))) (mulsdXmmM64Effect (π.pc code 29) 4 2 (.base 1 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 1] [])) #v[60, 59, 62]
    (.nil)))

theorem instr_b3_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 60), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 29)
      [0xF2, 0x0F, 0x59, 0x11] (o_b3_4 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 65), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 30) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 29) (FpMasked (ForAllInputs (DataLoadPre (place_powf.pc code 29) (fun s => AddrMode.addr (.base 1 .none) s ((place_powf.pc code 29) + BitVec.ofNat 64 4)) 8))) (mulsdXmmM64Effect (place_powf.pc code 29) 4 2 (.base 1 .none))
      [.xmm 2, .mxcsr, .gpr 1] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmM64Effect_footprint (place_powf.pc code 29) 4 2 (.base 1 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0x11]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_step_data (place_powf.pc code 29) 2 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_exact_data (place_powf.pc code 29) 2 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 65) f4 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 65), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 30) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 70 :=
  .letOp (n := 67) (.out (π.pc code 30) (addsdXmmM64Effect (π.pc code 30) 5 4 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .mxcsr, .gpr 1] []) (.reg (.mxcsr))) #v[27, 64, 62]
    (.letOp (n := 68) (.out (π.pc code 30) (addsdXmmM64Effect (π.pc code 30) 5 4 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .mxcsr, .gpr 1] []) (.reg (.xmm 4))) #v[27, 64, 62]
    (.letOp (n := 69) (.exec (π.pc code 30) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 30) + BitVec.ofNat 64 5)) 8))) (addsdXmmM64Effect (π.pc code 30) 5 4 (.base 1 (.d8 0x8))) (Reg.operands [.xmm 4, .mxcsr, .gpr 1] [])) #v[27, 64, 62]
    (.nil)))

theorem instr_b3_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 65), (26, 26), (27, 27), (28, 28), (30, 55), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 30)
      [0xF2, 0x0F, 0x58, 0x61, 0x08] (o_b3_5 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 65), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 31) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 30) (FpMasked (ForAllInputs (DataLoadPre (place_powf.pc code 30) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((place_powf.pc code 30) + BitVec.ofNat 64 5)) 8))) (addsdXmmM64Effect (place_powf.pc code 30) 5 4 (.base 1 (.d8 0x8)))
      [.xmm 4, .mxcsr, .gpr 1] [] [.mxcsr, .xmm 4, .rip] :=
    ((addsdXmmM64Effect_footprint (place_powf.pc code 30) 5 4 (.base 1 (.d8 0x8))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0x61, 0x08]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_step_data (place_powf.pc code 30) 4 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_exact_data (place_powf.pc code 30) 4 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 68) f5 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 65), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 31) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 73 :=
  .letOp (n := 70) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 2 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[65, 28, 67]
    (.letOp (n := 71) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 2 5) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.xmm 2))) #v[65, 28, 67]
    (.letOp (n := 72) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (subsdXmmXmmEffect (π.pc code 31) 4 2 5) (Reg.operands [.xmm 2, .xmm 5, .mxcsr] [])) #v[65, 28, 67]
    (.nil)))

theorem instr_b3_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 65), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 31)
      [0xF2, 0x0F, 0x5C, 0xD5] (o_b3_6 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 71), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 32) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 31) (FpMasked (fun s => s.RIP = (place_powf.pc code 31))) (subsdXmmXmmEffect (place_powf.pc code 31) 4 2 5)
      [.xmm 2, .xmm 5, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((subsdXmmXmmEffect_footprint (place_powf.pc code 31) 4 2 5).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xD5]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step (place_powf.pc code 31) 0xd5 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact (place_powf.pc code 31) 0xd5 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 71) f6 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 71), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 32) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 76 :=
  .letOp (n := 73) (.out (π.pc code 32) (mulsdXmmXmmEffect (π.pc code 32) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 71, 70]
    (.letOp (n := 74) (.out (π.pc code 32) (mulsdXmmXmmEffect (π.pc code 32) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 71, 70]
    (.letOp (n := 75) (.exec (π.pc code 32) (FpMasked (fun s => s.RIP = (π.pc code 32))) (mulsdXmmXmmEffect (π.pc code 32) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 71, 70]
    (.nil)))

theorem instr_b3_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 71), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 32)
      [0xF2, 0x0F, 0x59, 0xC2] (o_b3_7 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 33) := by
  have f7 := (spec_F20F59C2 (place_powf.pc code 32)).facts
  have r7 := (spec_F20F59C2 (place_powf.pc code 32)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f7 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 33) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 76 78 :=
  .letOp (n := 76) (.out (π.pc code 33) (movapdXmmXmmEffect (π.pc code 33) 4 6 2) (EffectPart.reads (.reg (.xmm 6)) [.xmm 2] []) (.reg (.xmm 6))) #v[71]
    (.letOp (n := 77) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movapdXmmXmmEffect (π.pc code 33) 4 6 2) (Reg.operands [.xmm 2] [])) #v[71]
    (.nil))

theorem instr_b3_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (30, 55), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 33)
      [0x66, 0x0F, 0x28, 0xF2] (o_b3_8 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (29, 76), (30, 55), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 34) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 33) (fun s => s.RIP = (place_powf.pc code 33)) (movapdXmmXmmEffect (place_powf.pc code 33) 4 6 2)
      [.xmm 2] [] [.xmm 6, .rip] :=
    ((movapdXmmXmmEffect_footprint (place_powf.pc code 33) 4 6 2).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xF2]) f8
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place_powf.pc code 33) 0xf2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place_powf.pc code 33) 0xf2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 76) (InstrInsideOn.out (n := 76) f8 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (29, 76), (30, 55), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 34) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 81 :=
  .letOp (n := 78) (.out (π.pc code 34) (mulsdXmmXmmEffect (π.pc code 34) 4 6 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 6, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[76, 71, 73]
    (.letOp (n := 79) (.out (π.pc code 34) (mulsdXmmXmmEffect (π.pc code 34) 4 6 2) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 2, .mxcsr] []) (.reg (.xmm 6))) #v[76, 71, 73]
    (.letOp (n := 80) (.exec (π.pc code 34) (FpMasked (fun s => s.RIP = (π.pc code 34))) (mulsdXmmXmmEffect (π.pc code 34) 4 6 2) (Reg.operands [.xmm 6, .xmm 2, .mxcsr] [])) #v[76, 71, 73]
    (.nil)))

theorem instr_b3_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (29, 76), (30, 55), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 34)
      [0xF2, 0x0F, 0x59, 0xF2] (o_b3_9 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 35) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 34) (FpMasked (fun s => s.RIP = (place_powf.pc code 34))) (mulsdXmmXmmEffect (place_powf.pc code 34) 4 6 2)
      [.xmm 6, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 6, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place_powf.pc code 34) 4 6 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xF2]) f9
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place_powf.pc code 34) 0xf2 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place_powf.pc code 34) 0xf2 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f9 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 79) f9 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 35) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 81 84 :=
  .letOp (n := 81) (.out (π.pc code 35) (addsdXmmXmmEffect (π.pc code 35) 4 4 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[68, 74, 78]
    (.letOp (n := 82) (.out (π.pc code 35) (addsdXmmXmmEffect (π.pc code 35) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.xmm 4))) #v[68, 74, 78]
    (.letOp (n := 83) (.exec (π.pc code 35) (FpMasked (fun s => s.RIP = (π.pc code 35))) (addsdXmmXmmEffect (π.pc code 35) 4 4 0) (Reg.operands [.xmm 4, .xmm 0, .mxcsr] [])) #v[68, 74, 78]
    (.nil)))

theorem instr_b3_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 68), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 35)
      [0xF2, 0x0F, 0x58, 0xE0] (o_b3_10 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 36) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 35) (FpMasked (fun s => s.RIP = (place_powf.pc code 35))) (addsdXmmXmmEffect (place_powf.pc code 35) 4 4 0)
      [.xmm 4, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((addsdXmmXmmEffect_footprint (place_powf.pc code 35) 4 4 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xE0]) f10
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place_powf.pc code 35) 0xe0 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place_powf.pc code 35) 0xe0 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f10 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 82) f10 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 83) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 36) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 84 86 :=
  .letOp (n := 84) (.out (π.pc code 36) (movsdXmmM64Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 85) (.exec (π.pc code 36) (ForAllInputs (DataLoadPre (π.pc code 36) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 36) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 84) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 36)
      [0xF2, 0x0F, 0x10, 0x05, 0xF6, 0xBC, 0x00, 0x00] (o_b3_11 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 37) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 36) (ForAllInputs (DataLoadPre (place_powf.pc code 36) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 3)) s ((place_powf.pc code 36) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 36) 8 0 (.rip (place_powf.rel32 code 3)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 36) 8 0 (.rip (place_powf.rel32 code 3))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0xF6, 0xBC, 0x00, 0x00]) f11
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 36) 0 (.rip (place_powf.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 36) 0 (.rip (place_powf.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 84) (InstrInsideOn.out (n := 84) f11 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 85) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 37) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 86 88 :=
  .letOp (n := 86) (.out (π.pc code 37) (movapdXmmXmmEffect (π.pc code 37) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 6] []) (.reg (.xmm 1))) #v[79]
    (.letOp (n := 87) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movapdXmmXmmEffect (π.pc code 37) 4 1 6) (Reg.operands [.xmm 6] [])) #v[79]
    (.nil))

theorem instr_b3_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 86) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 37)
      [0x66, 0x0F, 0x28, 0xCE] (o_b3_12 place_powf)
      rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 86), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 38) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 37) (fun s => s.RIP = (place_powf.pc code 37)) (movapdXmmXmmEffect (place_powf.pc code 37) 4 1 6)
      [.xmm 6] [] [.xmm 1, .rip] :=
    ((movapdXmmXmmEffect_footprint (place_powf.pc code 37) 4 1 6).facts pre_rip)
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xCE]) f12
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place_powf.pc code 37) 0xce (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place_powf.pc code 37) 0xce (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 86) (InstrInsideOn.out (n := 86) f12 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 87) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 86), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 38) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 88 :=
  .letOp (n := 88) (.out (π.pc code 38) (mulsdXmmXmmEffect (π.pc code 38) 4 1 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[86, 79, 81]
    (.letOp (n := 89) (.out (π.pc code 38) (mulsdXmmXmmEffect (π.pc code 38) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.xmm 1))) #v[86, 79, 81]
    (.letOp (n := 90) (.exec (π.pc code 38) (FpMasked (fun s => s.RIP = (π.pc code 38))) (mulsdXmmXmmEffect (π.pc code 38) 4 1 6) (Reg.operands [.xmm 1, .xmm 6, .mxcsr] [])) #v[86, 79, 81]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 89), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 88), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 91⟩))))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 88) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 86), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 38)
      [0xF2, 0x0F, 0x59, 0xCE] (t_b3 place_powf) := by
  have f13 := (spec_F20F59CE (place_powf.pc code 38)).facts
  have r13 := (spec_F20F59CE (place_powf.pc code 38)).run cm blockCode
  refine InstrLast.ofInside (n := 88) (InstrLastInside.out (n := 88) f13 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 89) f13 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 90) (ρ' := rmap%[(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 89), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 88), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_powf.pc code 39)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 91) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 39) (mulsdXmmXmmEffect (π.pc code 39) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 25, 39]
    (.letOp (n := 56) (.out (π.pc code 39) (mulsdXmmXmmEffect (π.pc code 39) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 25, 39]
    (.letOp (n := 57) (.exec (π.pc code 39) (FpMasked (fun s => s.RIP = (π.pc code 39))) (mulsdXmmXmmEffect (π.pc code 39) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 25, 39]
    (.nil)))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place_powf.pc code 39)
      [0xF2, 0x0F, 0x59, 0xC2] (o_b4_0 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 40) := by
  have f0 := (spec_F20F59C2 (place_powf.pc code 39)).facts
  have r0 := (spec_F20F59C2 (place_powf.pc code 39)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 40) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 55]
    (.letOp (n := 59) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 55]
    (.letOp (n := 60) (.exec (π.pc code 40) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 4))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[56, 55]
    (.nil)))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 40)
      [0xF2, 0x0F, 0x58, 0x05, 0xEA, 0xBC, 0x00, 0x00] (o_b4_1 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 41) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 40) (FpMasked (ForAllInputs (DataLoadPre (place_powf.pc code 40) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 4)) s ((place_powf.pc code 40) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (place_powf.pc code 40) 8 0 (.rip (place_powf.rel32 code 4)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((addsdXmmM64Effect_footprint (place_powf.pc code 40) 8 0 (.rip (place_powf.rel32 code 4))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0x05, 0xEA, 0xBC, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_step_data (place_powf.pc code 40) 0 (.rip (place_powf.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_exact_data (place_powf.pc code 40) 0 (.rip (place_powf.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 41) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 41) (mulsdXmmM64Effect (π.pc code 41) 8 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[25, 58]
    (.letOp (n := 62) (.out (π.pc code 41) (mulsdXmmM64Effect (π.pc code 41) 8 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr] []) (.reg (.xmm 2))) #v[25, 58]
    (.letOp (n := 63) (.exec (π.pc code 41) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 41) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 41) 8 2 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 2, .mxcsr] [])) #v[25, 58]
    (.nil)))

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 41)
      [0xF2, 0x0F, 0x59, 0x15, 0xEA, 0xBC, 0x00, 0x00] (o_b4_2 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 42) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 41) (FpMasked (ForAllInputs (DataLoadPre (place_powf.pc code 41) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 5)) s ((place_powf.pc code 41) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (place_powf.pc code 41) 8 2 (.rip (place_powf.rel32 code 5)))
      [.xmm 2, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmM64Effect_footprint (place_powf.pc code 41) 8 2 (.rip (place_powf.rel32 code 5))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0x15, 0xEA, 0xBC, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_step_data (place_powf.pc code 41) 2 (.rip (place_powf.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_exact_data (place_powf.pc code 41) 2 (.rip (place_powf.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 42) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 67 :=
  .letOp (n := 64) (.out (π.pc code 42) (mulsdXmmXmmEffect (π.pc code 42) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[59, 24, 61]
    (.letOp (n := 65) (.out (π.pc code 42) (mulsdXmmXmmEffect (π.pc code 42) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[59, 24, 61]
    (.letOp (n := 66) (.exec (π.pc code 42) (FpMasked (fun s => s.RIP = (π.pc code 42))) (mulsdXmmXmmEffect (π.pc code 42) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[59, 24, 61]
    (.nil)))

theorem instr_b4_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 42)
      [0xF2, 0x0F, 0x59, 0xC1] (o_b4_3 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 43) := by
  have f3 := (spec_F20F59C1 (place_powf.pc code 42)).facts
  have r3 := (spec_F20F59C1 (place_powf.pc code 42)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 65) f3 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 43) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 43) (movsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 43) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 24), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 43)
      [0xF2, 0x0F, 0x10, 0x0D, 0xE6, 0xBC, 0x00, 0x00] (o_b4_4 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 67), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 44) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 43) (ForAllInputs (DataLoadPre (place_powf.pc code 43) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 6)) s ((place_powf.pc code 43) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 43) 8 1 (.rip (place_powf.rel32 code 6)))
      [] [] [.xmm 1, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 43) 8 1 (.rip (place_powf.rel32 code 6))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x0D, 0xE6, 0xBC, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 43) 1 (.rip (place_powf.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 43) 1 (.rip (place_powf.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f4 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 67), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 44) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 44) (addsdXmmXmmEffect (π.pc code 44) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[67, 62, 64]
    (.letOp (n := 70) (.out (π.pc code 44) (addsdXmmXmmEffect (π.pc code 44) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[67, 62, 64]
    (.letOp (n := 71) (.exec (π.pc code 44) (FpMasked (fun s => s.RIP = (π.pc code 44))) (addsdXmmXmmEffect (π.pc code 44) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[67, 62, 64]
    (.nil)))

theorem instr_b4_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 67), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 44)
      [0xF2, 0x0F, 0x58, 0xCA] (o_b4_5 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 70), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 45) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 44) (FpMasked (fun s => s.RIP = (place_powf.pc code 44))) (addsdXmmXmmEffect (place_powf.pc code 44) 4 1 2)
      [.xmm 1, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addsdXmmXmmEffect_footprint (place_powf.pc code 44) 4 1 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xCA]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place_powf.pc code 44) 0xca (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place_powf.pc code 44) 0xca (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f5 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 70), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 45) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 1 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[70, 29, 69]
    (.letOp (n := 73) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.xmm 1))) #v[70, 29, 69]
    (.letOp (n := 74) (.exec (π.pc code 45) (FpMasked (fun s => s.RIP = (π.pc code 45))) (mulsdXmmXmmEffect (π.pc code 45) 4 1 6) (Reg.operands [.xmm 1, .xmm 6, .mxcsr] [])) #v[70, 29, 69]
    (.nil)))

theorem instr_b4_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 70), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 45)
      [0xF2, 0x0F, 0x59, 0xCE] (o_b4_6 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 73), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 46) := by
  have f6 := (spec_F20F59CE (place_powf.pc code 45)).facts
  have r6 := (spec_F20F59CE (place_powf.pc code 45)).run cm blockCode
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f6 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 73), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 46) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 46) (addsdXmmXmmEffect (π.pc code 46) 4 1 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[73, 27, 72]
    (.letOp (n := 76) (.out (π.pc code 46) (addsdXmmXmmEffect (π.pc code 46) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.xmm 1))) #v[73, 27, 72]
    (.letOp (n := 77) (.exec (π.pc code 46) (FpMasked (fun s => s.RIP = (π.pc code 46))) (addsdXmmXmmEffect (π.pc code 46) 4 1 4) (Reg.operands [.xmm 1, .xmm 4, .mxcsr] [])) #v[73, 27, 72]
    (.nil)))

theorem instr_b4_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 73), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 46)
      [0xF2, 0x0F, 0x58, 0xCC] (o_b4_7 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 76), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 47) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 46) (FpMasked (fun s => s.RIP = (place_powf.pc code 46))) (addsdXmmXmmEffect (place_powf.pc code 46) 4 1 4)
      [.xmm 1, .xmm 4, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addsdXmmXmmEffect_footprint (place_powf.pc code 46) 4 1 4).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xCC]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place_powf.pc code 46) 0xcc (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place_powf.pc code 46) 0xcc (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f7 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 76), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 47) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 81 :=
  .letOp (n := 78) (.out (π.pc code 47) (addsdXmmXmmEffect (π.pc code 47) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[76, 65, 75]
    (.letOp (n := 79) (.out (π.pc code 47) (addsdXmmXmmEffect (π.pc code 47) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[76, 65, 75]
    (.letOp (n := 80) (.exec (π.pc code 47) (FpMasked (fun s => s.RIP = (π.pc code 47))) (addsdXmmXmmEffect (π.pc code 47) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[76, 65, 75]
    (.nil)))

theorem instr_b4_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 76), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 47)
      [0xF2, 0x0F, 0x58, 0xC8] (o_b4_8 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 79), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 48) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 47) (FpMasked (fun s => s.RIP = (place_powf.pc code 47))) (addsdXmmXmmEffect (place_powf.pc code 47) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addsdXmmXmmEffect_footprint (place_powf.pc code 47) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xC8]) f8
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place_powf.pc code 47) 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place_powf.pc code 47) 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f8 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 79) f8 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 79), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 48) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 81 84 :=
  .letOp (n := 81) (.out (π.pc code 48) (mulsdXmmXmmEffect (π.pc code 48) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[79, 26, 78]
    (.letOp (n := 82) (.out (π.pc code 48) (mulsdXmmXmmEffect (π.pc code 48) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[79, 26, 78]
    (.letOp (n := 83) (.exec (π.pc code 48) (FpMasked (fun s => s.RIP = (π.pc code 48))) (mulsdXmmXmmEffect (π.pc code 48) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[79, 26, 78]
    (.nil)))

theorem instr_b4_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 79), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 48)
      [0xF2, 0x0F, 0x59, 0xCB] (o_b4_9 place_powf)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 49) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 48) (FpMasked (fun s => s.RIP = (place_powf.pc code 48))) (mulsdXmmXmmEffect (place_powf.pc code 48) 4 1 3)
      [.xmm 1, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place_powf.pc code 48) 4 1 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xCB]) f9
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place_powf.pc code 48) 0xcb (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place_powf.pc code 48) 0xcb (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f9 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 82) f9 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 83) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 49) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 84 86 :=
  .letOp (n := 84) (.out (π.pc code 49) (movqR64XmmEffect (π.pc code 49) 5 0 1) (EffectPart.reads (.reg (.gpr 0)) [.xmm 1] []) (.reg (.gpr 0))) #v[82]
    (.letOp (n := 85) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movqR64XmmEffect (π.pc code 49) 5 0 1) (Reg.operands [.xmm 1] [])) #v[82]
    (.nil))

theorem instr_b4_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 84) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 49)
      [0x66, 0x48, 0x0F, 0x7E, 0xC8] (o_b4_10 place_powf)
      rmap%[(0, 84), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 50) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 49) (fun s => s.RIP = (place_powf.pc code 49)) (movqR64XmmEffect (place_powf.pc code 49) 5 0 1)
      [.xmm 1] [] [.reg 0, .rip] :=
    ((movqR64XmmEffect_footprint (place_powf.pc code 49) 5 0 1).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x48, 0x0F, 0x7E, 0xC8]) f10
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_r64_xmm_rex_effect_step (place_powf.pc code 49) 0x48 (by kernel_decide) 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_r64_xmm_rex_effect_exact (place_powf.pc code 49) 0x48 (by kernel_decide) 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 84) (InstrInsideOn.out (n := 84) f10 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 85) (ρ' := rmap%[(0, 84), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 50) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 86 88 :=
  .letOp (n := 86) (.out (π.pc code 50) (shrR64Effect (π.pc code 50) 4 0 47) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[84]
    (.letOp (n := 87) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (shrR64Effect (π.pc code 50) 4 0 47) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[84]
    (.nil))

theorem instr_b4_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 86) engineMachine cm blockCode rmap%[(0, 84), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 50)
      [0x48, 0xC1, 0xE8, 0x2F] (o_b4_11 place_powf)
      rmap%[(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 51) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 50) (fun s => s.RIP = (place_powf.pc code 50)) (shrR64Effect (place_powf.pc code 50) 4 0 47)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((shrR64Effect_footprint (place_powf.pc code 50) 4 0 47).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE8, 0x2F]) f11
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step (place_powf.pc code 50) 0x48 0xe8 0x2f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact (place_powf.pc code 50) 0x48 0xe8 0x2f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 86) (InstrInsideOn.out (n := 86) f11 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 87) (ρ' := rmap%[(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 51) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 88 91 :=
  .letOp (n := 88) (.out (π.pc code 51) (cmpAxImm16Effect (π.pc code 51) 0x80be) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[86]
    (.letOp (n := 89) (.out (π.pc code 51) (cmpAxImm16Effect (π.pc code 51) 0x80be) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[86]
    (.letOp (n := 90) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpAxImm16Effect (π.pc code 51) 0x80be) (Reg.operands [.gpr 0] [])) #v[86]
    (.nil)))

theorem instr_b4_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 88) engineMachine cm blockCode rmap%[(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 51)
      [0x66, 0x3D, 0xBE, 0x80] (o_b4_12 place_powf)
      rmap%[(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 52) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 51) (fun s => s.RIP = (place_powf.pc code 51)) (cmpAxImm16Effect (place_powf.pc code 51) 0x80be)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpAxImm16Effect_footprint (place_powf.pc code 51) 0x80be).facts pre_rip)
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x3D, 0xBE, 0x80]) f12
    (fun tsc pf => (StepEffectAt.of_model (cmp_ax_imm16_effect_step (place_powf.pc code 51) 0x80be) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_ax_imm16_effect_exact (place_powf.pc code 51) 0x80be) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 88) (InstrInsideOn.out (n := 88) f12 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 89) f12 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 90) (ρ' := rmap%[(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 52) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (_π : Placement) : Body LinuxUser.KernelData 91 :=
  .letOp (n := 91) (.pure (condOp 7)) #v[88, 89]
    (.terminate (.condBr (Fin.last 91) ⟨.local 36, RegMap.args [(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 92⟩ ⟨.local 5, RegMap.args [(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 92⟩))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 91) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 52)
      [0x0F, 0x87, 0xC0, 0x01, 0x00, 0x00] (t_b4 place_powf) := by
  have r13 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x87, 0xC0, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_powf.pc code 52) 7 0x1c0))
    (fun _ => (jcc_rel32_effect_exact (place_powf.pc code 52) 7 0x1c0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 91) r13 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_powf.blockAddr code 36) (fall := place_powf.blockAddr code 5) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 53) (movsdXmmM64Effect (π.pc code 53) 8 2 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 53) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 53) 8 2 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_powf.pc code 53)
      [0xF2, 0x0F, 0x10, 0x15, 0x1F, 0xCA, 0x00, 0x00] (o_b5_0 place_powf)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 54) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 53) (ForAllInputs (DataLoadPre (place_powf.pc code 53) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 7)) s ((place_powf.pc code 53) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 53) 8 2 (.rip (place_powf.rel32 code 7)))
      [] [] [.xmm 2, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 53) 8 2 (.rip (place_powf.rel32 code 7))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x15, 0x1F, 0xCA, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 53) 2 (.rip (place_powf.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 53) 2 (.rip (place_powf.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 54) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 54) (movapdXmmXmmEffect (π.pc code 54) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movapdXmmXmmEffect (π.pc code 54) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 54)
      [0x66, 0x0F, 0x28, 0xC1] (o_b5_1 place_powf)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 55) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 54) (fun s => s.RIP = (place_powf.pc code 54)) (movapdXmmXmmEffect (place_powf.pc code 54) 4 0 1)
      [.xmm 1] [] [.xmm 0, .rip] :=
    ((movapdXmmXmmEffect_footprint (place_powf.pc code 54) 4 0 1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xC1]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place_powf.pc code 54) 0xc1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place_powf.pc code 54) 0xc1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 55) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 55) (leaR64Effect (π.pc code 55) 2 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (leaR64Effect (π.pc code 55) 2 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 55)
      [0x48, 0x8D, 0x15, 0x14, 0xC9, 0x00, 0x00] (o_b5_2 place_powf)
      rmap%[(2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 56) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 55) (fun s => s.RIP = (place_powf.pc code 55)) (leaR64Effect (place_powf.pc code 55) 2 (.rip (place_powf.rel32 code 8)))
      [] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place_powf.pc code 55) 2 (.rip (place_powf.rel32 code 8))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x15, 0x14, 0xC9, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_powf.pc code 55) 0x48 (by kernel_decide) 2 (.rip (place_powf.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_powf.pc code 55) 0x48 (by kernel_decide) 2 (.rip (place_powf.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 56) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 56) (addsdXmmXmmEffect (π.pc code 56) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 56) (addsdXmmXmmEffect (π.pc code 56) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[57, 55, 39]
    (.letOp (n := 63) (.exec (π.pc code 56) (FpMasked (fun s => s.RIP = (π.pc code 56))) (addsdXmmXmmEffect (π.pc code 56) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[57, 55, 39]
    (.nil)))

theorem instr_b5_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 56)
      [0xF2, 0x0F, 0x58, 0xC2] (o_b5_3 place_powf)
      rmap%[(2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 57) := by
  have f3 := (spec_F20F58C2 (place_powf.pc code 56)).facts
  have r3 := (spec_F20F58C2 (place_powf.pc code 56)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 57) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 57) (movqR64XmmEffect (π.pc code 57) 5 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movqR64XmmEffect (π.pc code 57) 5 0 0) (Reg.operands [.xmm 0] [])) #v[62]
    (.nil))

theorem instr_b5_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 57)
      [0x66, 0x48, 0x0F, 0x7E, 0xC0] (o_b5_4 place_powf)
      rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 58) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 57) (fun s => s.RIP = (place_powf.pc code 57)) (movqR64XmmEffect (place_powf.pc code 57) 5 0 0)
      [.xmm 0] [] [.reg 0, .rip] :=
    ((movqR64XmmEffect_footprint (place_powf.pc code 57) 5 0 0).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x48, 0x0F, 0x7E, 0xC0]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_r64_xmm_rex_effect_step (place_powf.pc code 57) 0x48 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_r64_xmm_rex_effect_exact (place_powf.pc code 57) 0x48 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 58) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 58) (subsdXmmXmmEffect (π.pc code 58) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[62, 55, 61]
    (.letOp (n := 67) (.out (π.pc code 58) (subsdXmmXmmEffect (π.pc code 58) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[62, 55, 61]
    (.letOp (n := 68) (.exec (π.pc code 58) (FpMasked (fun s => s.RIP = (π.pc code 58))) (subsdXmmXmmEffect (π.pc code 58) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[62, 55, 61]
    (.nil)))

theorem instr_b5_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 58)
      [0xF2, 0x0F, 0x5C, 0xC2] (o_b5_5 place_powf)
      rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 59) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 58) (FpMasked (fun s => s.RIP = (place_powf.pc code 58))) (subsdXmmXmmEffect (place_powf.pc code 58) 4 0 2)
      [.xmm 0, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((subsdXmmXmmEffect_footprint (place_powf.pc code 58) 4 0 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xC2]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step (place_powf.pc code 58) 0xc2 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact (place_powf.pc code 58) 0xc2 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 59) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 59) (movsdXmmM64Effect (π.pc code 59) 8 2 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 59) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 59) 8 2 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 59)
      [0xF2, 0x0F, 0x10, 0x15, 0x17, 0xCA, 0x00, 0x00] (o_b5_6 place_powf)
      rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 60) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 59) (ForAllInputs (DataLoadPre (place_powf.pc code 59) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 9)) s ((place_powf.pc code 59) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 59) 8 2 (.rip (place_powf.rel32 code 9)))
      [] [] [.xmm 2, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 59) 8 2 (.rip (place_powf.rel32 code 9))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x15, 0x17, 0xCA, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 59) 2 (.rip (place_powf.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 59) 2 (.rip (place_powf.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 60) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 60) (movR64R64Effect (π.pc code 60) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[64]
    (.letOp (n := 72) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movR64R64Effect (π.pc code 60) 1 0) (Reg.operands [.gpr 0] [])) #v[64]
    (.nil))

theorem instr_b5_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 64), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 60)
      [0x48, 0x89, 0xC1] (o_b5_7 place_powf)
      rmap%[(0, 64), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 61) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 60) (fun s => s.RIP = (place_powf.pc code 60)) (movR64R64Effect (place_powf.pc code 60) 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (place_powf.pc code 60) 1 0).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC1]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_powf.pc code 60) 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_powf.pc code 60) 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 64), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 61) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 61) (addR64R64Effect (π.pc code 61) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[64, 7]
    (.letOp (n := 74) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (addR64R64Effect (π.pc code 61) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[64, 7]
    (.nil))

theorem instr_b5_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 64), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 61)
      [0x48, 0x01, 0xF8] (o_b5_8 place_powf)
      rmap%[(0, 73), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 62) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 61) (fun s => s.RIP = (place_powf.pc code 61)) (addR64R64Effect (place_powf.pc code 61) 0 7)
      [.gpr 0, .gpr 7] [] [.reg 0, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_powf.pc code 61) 0 7).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xF8]) f8
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_powf.pc code 61) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_powf.pc code 61) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f8 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 62) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 62) (andR32Imm8Effect (π.pc code 62) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (andR32Imm8Effect (π.pc code 62) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[71]
    (.nil))

theorem instr_b5_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 73), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 62)
      [0x83, 0xE1, 0x1F] (o_b5_9 place_powf)
      rmap%[(0, 73), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 63) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 62) (fun s => s.RIP = (place_powf.pc code 62)) (andR32Imm8Effect (place_powf.pc code 62) 3 1 0x1f)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_powf.pc code 62) 3 1 0x1f).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE1, 0x1F]) f9
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place_powf.pc code 62) 0xe1 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place_powf.pc code 62) 0xe1 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f9 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 73), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 63) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 63) (shlR64Effect (π.pc code 63) 4 0 47) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (shlR64Effect (π.pc code 63) 4 0 47) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[73]
    (.nil))

theorem instr_b5_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 73), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 63)
      [0x48, 0xC1, 0xE0, 0x2F] (o_b5_10 place_powf)
      rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 64) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 63) (fun s => s.RIP = (place_powf.pc code 63)) (shlR64Effect (place_powf.pc code 63) 4 0 47)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((shlR64Effect_footprint (place_powf.pc code 63) 4 0 47).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE0, 0x2F]) f10
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place_powf.pc code 63) 0x48 0xe0 0x2f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place_powf.pc code 63) 0x48 0xe0 0x2f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f10 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 64) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 82 :=
  .letOp (n := 79) (.out (π.pc code 64) (subsdXmmXmmEffect (π.pc code 64) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 67, 66]
    (.letOp (n := 80) (.out (π.pc code 64) (subsdXmmXmmEffect (π.pc code 64) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 67, 66]
    (.letOp (n := 81) (.exec (π.pc code 64) (FpMasked (fun s => s.RIP = (π.pc code 64))) (subsdXmmXmmEffect (π.pc code 64) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 67, 66]
    (.nil)))

theorem instr_b5_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 64)
      [0xF2, 0x0F, 0x5C, 0xC8] (o_b5_11 place_powf)
      rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 80), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 65) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 64) (FpMasked (fun s => s.RIP = (place_powf.pc code 64))) (subsdXmmXmmEffect (place_powf.pc code 64) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((subsdXmmXmmEffect_footprint (place_powf.pc code 64) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xC8]) f11
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step (place_powf.pc code 64) 0xc8 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact (place_powf.pc code 64) 0xc8 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f11 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 80) f11 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 80), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 65) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 82 :=
  .letOp (n := 82) (.out (π.pc code 65) (movsdXmmM64Effect (π.pc code 65) 8 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 83) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 65) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 65) 8 0 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 82), (24, 80), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩)))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 82) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 80), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 65)
      [0xF2, 0x0F, 0x10, 0x05, 0xEE, 0xC9, 0x00, 0x00] (t_b5 place_powf) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 65) (ForAllInputs (DataLoadPre (place_powf.pc code 65) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 10)) s ((place_powf.pc code 65) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_powf.pc code 65) 8 0 (.rip (place_powf.rel32 code 10)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place_powf.pc code 65) 8 0 (.rip (place_powf.rel32 code 10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0xEE, 0xC9, 0x00, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_powf.pc code 65) 0 (.rip (place_powf.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_powf.pc code 65) 0 (.rip (place_powf.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 82) (InstrLastInside.out (n := 82) f12 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 83) (ρ' := rmap%[(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 82), (24, 80), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_powf.pc code 66)) f12 r12 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 84) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 66) (addR64M64Effect (π.pc code 66) 0 (.sib 2 (some 1) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .gpr 1] []) (.reg (.gpr 0))) #v[0, 2, 1]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 2 (some 1) 3 .none) s ((π.pc code 66) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 66) 0 (.sib 2 (some 1) 3 .none)) (Reg.operands [.gpr 0, .gpr 2, .gpr 1] [])) #v[0, 2, 1]
    (.nil))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place_powf.pc code 66)
      [0x48, 0x03, 0x04, 0xCA] (o_b6_0 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 67) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 66) (ForAllInputs (DataLoadPre (place_powf.pc code 66) (fun s => AddrMode.addr (.sib 2 (some 1) 3 .none) s ((place_powf.pc code 66) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (place_powf.pc code 66) 0 (.sib 2 (some 1) 3 .none))
      [.gpr 0, .gpr 2, .gpr 1] [] [.reg 0, .flags, .rip] :=
    ((addR64M64Effect_footprint (place_powf.pc code 66) 0 (.sib 2 (some 1) 3 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x03, 0x04, 0xCA]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_r64_m64_effect_step_data (place_powf.pc code 66) 0x48 (by kernel_decide) 0 (.sib 2 (some 1) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_r64_m64_effect_exact_data (place_powf.pc code 66) 0x48 (by kernel_decide) 0 (.sib 2 (some 1) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 67) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 67) (movqXmmR64Effect (π.pc code 67) 5 7 0) (EffectPart.reads (.reg (.xmm 7)) [.gpr 0] []) (.reg (.xmm 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movqXmmR64Effect (π.pc code 67) 5 7 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 67)
      [0x66, 0x48, 0x0F, 0x6E, 0xF8] (o_b6_1 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 68) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 67) (fun s => s.RIP = (place_powf.pc code 67)) (movqXmmR64Effect (place_powf.pc code 67) 5 7 0)
      [.gpr 0] [] [.xmm 7, .rip] :=
    ((movqXmmR64Effect_footprint (place_powf.pc code 67) 5 7 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x48, 0x0F, 0x6E, 0xF8]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_xmm_r64_rex_effect_step (place_powf.pc code 67) 0x48 (by kernel_decide) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_xmm_r64_rex_effect_exact (place_powf.pc code 67) 0x48 (by kernel_decide) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 68) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 68) (mulsdXmmXmmEffect (π.pc code 68) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[25, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 68) (mulsdXmmXmmEffect (π.pc code 68) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[25, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 68) (FpMasked (fun s => s.RIP = (π.pc code 68))) (mulsdXmmXmmEffect (π.pc code 68) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[25, 24, 39]
    (.nil)))

theorem instr_b6_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 68)
      [0xF2, 0x0F, 0x59, 0xD1] (o_b6_2 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 69) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 68) (FpMasked (fun s => s.RIP = (place_powf.pc code 68))) (mulsdXmmXmmEffect (place_powf.pc code 68) 4 2 1)
      [.xmm 2, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place_powf.pc code 68) 4 2 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD1]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place_powf.pc code 68) 0xd1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place_powf.pc code 68) 0xd1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 69) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 69) (mulsdXmmXmmEffect (π.pc code 69) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 24, 59]
    (.letOp (n := 63) (.out (π.pc code 69) (mulsdXmmXmmEffect (π.pc code 69) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 24, 59]
    (.letOp (n := 64) (.exec (π.pc code 69) (FpMasked (fun s => s.RIP = (π.pc code 69))) (mulsdXmmXmmEffect (π.pc code 69) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 24, 59]
    (.nil)))

theorem instr_b6_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 69)
      [0xF2, 0x0F, 0x59, 0xC1] (o_b6_3 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 70) := by
  have f3 := (spec_F20F59C1 (place_powf.pc code 69)).facts
  have r3 := (spec_F20F59C1 (place_powf.pc code 69)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 70) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 70) (mulsdXmmXmmEffect (π.pc code 70) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 24, 62]
    (.letOp (n := 66) (.out (π.pc code 70) (mulsdXmmXmmEffect (π.pc code 70) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 24, 62]
    (.letOp (n := 67) (.exec (π.pc code 70) (FpMasked (fun s => s.RIP = (π.pc code 70))) (mulsdXmmXmmEffect (π.pc code 70) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[24, 24, 62]
    (.nil)))

theorem instr_b6_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 70)
      [0xF2, 0x0F, 0x59, 0xC9] (o_b6_4 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 66), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 71) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 70) (FpMasked (fun s => s.RIP = (place_powf.pc code 70))) (mulsdXmmXmmEffect (place_powf.pc code 70) 4 1 1)
      [.xmm 1, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place_powf.pc code 70) 4 1 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC9]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place_powf.pc code 70) 0xc9 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place_powf.pc code 70) 0xc9 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f4 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 66), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 71) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 71 :=
  .letOp (n := 68) (.out (π.pc code 71) (addsdXmmM64Effect (π.pc code 71) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 65]
    (.letOp (n := 69) (.out (π.pc code 71) (addsdXmmM64Effect (π.pc code 71) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[63, 65]
    (.letOp (n := 70) (.exec (π.pc code 71) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 71) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 71) 8 0 (.rip (π.rel32 code 11))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[63, 65]
    (.nil)))

theorem instr_b6_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 66), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 71)
      [0xF2, 0x0F, 0x58, 0x05, 0xD9, 0xC9, 0x00, 0x00] (o_b6_5 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 72) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 71) (FpMasked (ForAllInputs (DataLoadPre (place_powf.pc code 71) (fun s => AddrMode.addr (.rip (place_powf.rel32 code 11)) s ((place_powf.pc code 71) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (place_powf.pc code 71) 8 0 (.rip (place_powf.rel32 code 11)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((addsdXmmM64Effect_footprint (place_powf.pc code 71) 8 0 (.rip (place_powf.rel32 code 11))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0x05, 0xD9, 0xC9, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_step_data (place_powf.pc code 71) 0 (.rip (place_powf.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_exact_data (place_powf.pc code 71) 0 (.rip (place_powf.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 69) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 72) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 74 :=
  .letOp (n := 71) (.out (π.pc code 72) (addsdXmmXmmEffect (π.pc code 72) 4 2 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[60, 28, 68]
    (.letOp (n := 72) (.out (π.pc code 72) (addsdXmmXmmEffect (π.pc code 72) 4 2 5) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.xmm 2))) #v[60, 28, 68]
    (.letOp (n := 73) (.exec (π.pc code 72) (FpMasked (fun s => s.RIP = (π.pc code 72))) (addsdXmmXmmEffect (π.pc code 72) 4 2 5) (Reg.operands [.xmm 2, .xmm 5, .mxcsr] [])) #v[60, 28, 68]
    (.nil)))

theorem instr_b6_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 72)
      [0xF2, 0x0F, 0x58, 0xD5] (o_b6_6 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 73) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 72) (FpMasked (fun s => s.RIP = (place_powf.pc code 72))) (addsdXmmXmmEffect (place_powf.pc code 72) 4 2 5)
      [.xmm 2, .xmm 5, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((addsdXmmXmmEffect_footprint (place_powf.pc code 72) 4 2 5).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xD5]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place_powf.pc code 72) 0xd5 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place_powf.pc code 72) 0xd5 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 72) f6 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 73) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 77 :=
  .letOp (n := 74) (.out (π.pc code 73) (mulsdXmmXmmEffect (π.pc code 73) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[69, 66, 71]
    (.letOp (n := 75) (.out (π.pc code 73) (mulsdXmmXmmEffect (π.pc code 73) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[69, 66, 71]
    (.letOp (n := 76) (.exec (π.pc code 73) (FpMasked (fun s => s.RIP = (π.pc code 73))) (mulsdXmmXmmEffect (π.pc code 73) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[69, 66, 71]
    (.nil)))

theorem instr_b6_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 69), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 73)
      [0xF2, 0x0F, 0x59, 0xC1] (o_b6_7 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 74) := by
  have f7 := (spec_F20F59C1 (place_powf.pc code 73)).facts
  have r7 := (spec_F20F59C1 (place_powf.pc code 73)).run cm blockCode
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 75) f7 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 74) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 80 :=
  .letOp (n := 77) (.out (π.pc code 74) (addsdXmmXmmEffect (π.pc code 74) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[75, 72, 74]
    (.letOp (n := 78) (.out (π.pc code 74) (addsdXmmXmmEffect (π.pc code 74) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[75, 72, 74]
    (.letOp (n := 79) (.exec (π.pc code 74) (FpMasked (fun s => s.RIP = (π.pc code 74))) (addsdXmmXmmEffect (π.pc code 74) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[75, 72, 74]
    (.nil)))

theorem instr_b6_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 74)
      [0xF2, 0x0F, 0x58, 0xC2] (o_b6_8 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 78), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 75) := by
  have f8 := (spec_F20F58C2 (place_powf.pc code 74)).facts
  have r8 := (spec_F20F58C2 (place_powf.pc code 74)).run cm blockCode
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f8 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 78) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 78), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 75) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 80 83 :=
  .letOp (n := 80) (.out (π.pc code 75) (mulsdXmmXmmEffect (π.pc code 75) 4 0 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[78, 57, 77]
    (.letOp (n := 81) (.out (π.pc code 75) (mulsdXmmXmmEffect (π.pc code 75) 4 0 7) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.xmm 0))) #v[78, 57, 77]
    (.letOp (n := 82) (.exec (π.pc code 75) (FpMasked (fun s => s.RIP = (π.pc code 75))) (mulsdXmmXmmEffect (π.pc code 75) 4 0 7) (Reg.operands [.xmm 0, .xmm 7, .mxcsr] [])) #v[78, 57, 77]
    (.nil)))

theorem instr_b6_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 78), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 75)
      [0xF2, 0x0F, 0x59, 0xC7] (o_b6_9 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 76) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 75) (FpMasked (fun s => s.RIP = (place_powf.pc code 75))) (mulsdXmmXmmEffect (place_powf.pc code 75) 4 0 7)
      [.xmm 0, .xmm 7, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place_powf.pc code 75) 4 0 7).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC7]) f9
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place_powf.pc code 75) 0xc7 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place_powf.pc code 75) 0xc7 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f9 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 81) f9 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 76) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 83 86 :=
  .letOp (n := 83) (.out (π.pc code 76) (cvtsd2ssXmmXmmEffect (π.pc code 76) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[81, 81, 80]
    (.letOp (n := 84) (.out (π.pc code 76) (cvtsd2ssXmmXmmEffect (π.pc code 76) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[81, 81, 80]
    (.letOp (n := 85) (.exec (π.pc code 76) (FpMasked (fun s => s.RIP = (π.pc code 76))) (cvtsd2ssXmmXmmEffect (π.pc code 76) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[81, 81, 80]
    (.nil)))

theorem instr_b6_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 76)
      [0xF2, 0x0F, 0x5A, 0xC0] (o_b6_10 place_powf)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 77) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_powf.pc code 76) (FpMasked (fun s => s.RIP = (place_powf.pc code 76))) (cvtsd2ssXmmXmmEffect (place_powf.pc code 76) 4 0 0)
      [.xmm 0, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvtsd2ssXmmXmmEffect_footprint (place_powf.pc code 76) 4 0 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5A, 0xC0]) f10
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtsd2ss_xmm_xmm_effect_step (place_powf.pc code 76) 0xc0 (by kernel_decide)) cvtsd2ssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtsd2ss_xmm_xmm_effect_exact (place_powf.pc code 76) 0xc0 (by kernel_decide)) cvtsd2ssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 83) (InstrInsideOn.out (n := 83) f10 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 84) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 85) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 77) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (π : Placement) : Body LinuxUser.KernelData 86 :=
  .letOp (n := 86) (.out (π.pc code 77) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 87) (.out (π.pc code 77) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 88) (.exec (π.pc code 77) (ForAllInputs (DataRetPre (π.pc code 77))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 87), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89) (some ⟨86, by decide⟩)))))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 86) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 77)
      [0xC3] (t_b6 place_powf) := by
  have f11 := (spec_C3 (place_powf.pc code 77)).facts
  have r11 := (spec_C3 (place_powf.pc code 77)).run cm blockCode
  refine InstrLast.ofInside (n := 86) (InstrLastInside.out (n := 86) f11 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 87) f11 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 88) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 87), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f11 r11 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 78) (cmpR32Imm32Effect (π.pc code 78) 6 6 0xfefffffe) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 78) (cmpR32Imm32Effect (π.pc code 78) 6 6 0xfefffffe) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (cmpR32Imm32Effect (π.pc code 78) 6 6 0xfefffffe) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil)))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place_powf.pc code 78)
      [0x81, 0xFE, 0xFE, 0xFF, 0xFF, 0xFE] (o_b7_0 place_powf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 79) := by
  have f0 := (spec_81FEFEFFFFFE (place_powf.pc code 78)).facts
  have r0 := (spec_81FEFEFFFFFE (place_powf.pc code 78)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_powf.pc code 79) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_powf ctx (ir place_powf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_powf.pc code 79)
      [0x77, 0x40] (t_b7 place_powf) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x40])
    (fun _ => (jcc_rel8_effect_step (place_powf.pc code 79) 7 0x40))
    (fun _ => (jcc_rel8_effect_exact (place_powf.pc code 79) 7 0x40))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_powf.blockAddr code 12) (fall := place_powf.blockAddr code 8) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.powf
