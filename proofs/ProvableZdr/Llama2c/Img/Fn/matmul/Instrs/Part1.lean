/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.matmul
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Paddd
import X86Proofs.Lift.Generated.Footprints.Pcmpgtb
import X86Proofs.Lift.Generated.Footprints.Pcmpgtw
import X86Proofs.Lift.Generated.Footprints.Pmaddwd
import X86Proofs.Lift.Generated.Footprints.Pmullw
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Pshufd
import X86Proofs.Lift.Generated.Footprints.Psrldq
import X86Proofs.Lift.Generated.Footprints.Psrlq
import X86Proofs.Lift.Generated.Footprints.Punpckhbw
import X86Proofs.Lift.Generated.Footprints.Punpcklbw
import X86Proofs.Lift.Generated.Footprints.Punpcklwd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.matmul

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

private theorem spec_4531C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xC9] (fun s => s.RIP = p) (xorR32R32Effect p 3 9 9)
      [] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 9).facts pre_rip)

private theorem spec_4883C104 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xC1, 0x04] (fun s => s.RIP = p) (addR64Imm8Effect p 1 0x4)
      [.gpr 1] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC1, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step p 0x48 0xc1 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact p 0x48 0xc1 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64Imm8Effect_footprint p 1 0x4).facts pre_rip)

private theorem spec_4D01D1 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x01, 0xD1] (fun s => s.RIP = p) (addR64R64Effect p 9 10)
      [.gpr 9, .gpr 10] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x01, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4d 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4d 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 9 10).facts pre_rip)

private theorem spec_5B (p : BitVec 64) :
    EngineSpec p [0x5B] (ForAllInputs (DataPopPre p)) (popR64Effect p 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5B]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data p 0x5b (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data p 0x5b (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((popR64Effect_footprint p 1 3).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))

private theorem spec_5D (p : BitVec 64) :
    EngineSpec p [0x5D] (ForAllInputs (DataPopPre p)) (popR64Effect p 1 5)
      [.gpr 4] [] [.reg 5, .reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5D]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data p 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data p 0x5d (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((popR64Effect_footprint p 1 5).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))

private theorem spec_415C (p : BitVec 64) :
    EngineSpec p [0x41, 0x5C] (ForAllInputs (DataPopPre p)) (popR64Effect p 2 12)
      [.gpr 4] [] [.reg 12, .reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data p 0x41 0x5c (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data p 0x41 0x5c (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((popR64Effect_footprint p 2 12).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))

private theorem spec_415D (p : BitVec 64) :
    EngineSpec p [0x41, 0x5D] (ForAllInputs (DataPopPre p)) (popR64Effect p 2 13)
      [.gpr 4] [] [.reg 13, .reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5D]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data p 0x41 0x5d (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data p 0x41 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((popR64Effect_footprint p 2 13).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))

private theorem spec_415E (p : BitVec 64) :
    EngineSpec p [0x41, 0x5E] (ForAllInputs (DataPopPre p)) (popR64Effect p 2 14)
      [.gpr 4] [] [.reg 14, .reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5E]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data p 0x41 0x5e (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data p 0x41 0x5e (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((popR64Effect_footprint p 2 14).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))

private theorem spec_415F (p : BitVec 64) :
    EngineSpec p [0x41, 0x5F] (ForAllInputs (DataPopPre p)) (popR64Effect p 2 15)
      [.gpr 4] [] [.reg 15, .reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5F]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data p 0x41 0x5f (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data p 0x41 0x5f (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((popR64Effect_footprint p 2 15).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))

private theorem spec_C3 (p : BitVec 64) :
    EngineSpec p [0xC3] (ForAllInputs (DataRetPre p)) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data p)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data p)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((retEffect_footprint p).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_660FEFC9 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC9] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 1 1).facts pre_rip)

private theorem spec_31D2 (p : BitVec 64) :
    EngineSpec p [0x31, 0xD2] (fun s => s.RIP = p) (xorR32R32Effect p 2 2 2)
      [] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 2).facts pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_matmul.pc code 0)
      [0x41, 0x57] (o_b0_0 place_matmul)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 0) (ForAllInputs (DataPushPre (place_matmul.pc code 0))) (pushR64Effect (place_matmul.pc code 0) 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_matmul.pc code 0) 2 15).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x57]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_matmul.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_matmul.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movsxdR64R32Effect (π.pc code 1) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movsxdR64R32Effect (π.pc code 1) 3 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 1)
      [0x49, 0x63, 0xC0] (o_b0_1 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 1) (fun s => s.RIP = (place_matmul.pc code 1)) (movsxdR64R32Effect (place_matmul.pc code 1) 3 0 8)
      [.gpr 8] [] [.reg 0, .rip] :=
    ((movsxdR64R32Effect_footprint (place_matmul.pc code 1) 3 0 8).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_matmul.pc code 1) 0x49 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_matmul.pc code 1) 0x49 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 2)
      [0x41, 0x56] (o_b0_2 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 2) (ForAllInputs (DataPushPre (place_matmul.pc code 2))) (pushR64Effect (place_matmul.pc code 2) 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_matmul.pc code 2) 2 14).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x56]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_matmul.pc code 2) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_matmul.pc code 2) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 3)
      [0x41, 0x55] (o_b0_3 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 3) (ForAllInputs (DataPushPre (place_matmul.pc code 3))) (pushR64Effect (place_matmul.pc code 3) 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_matmul.pc code 3) 2 13).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x55]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_matmul.pc code 3) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_matmul.pc code 3) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 4)
      [0x41, 0x54] (o_b0_4 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 4) (ForAllInputs (DataPushPre (place_matmul.pc code 4))) (pushR64Effect (place_matmul.pc code 4) 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_matmul.pc code 4) 2 12).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x54]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_matmul.pc code 4) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_matmul.pc code 4) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 5)
      [0x55] (o_b0_5 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 5) (ForAllInputs (DataPushPre (place_matmul.pc code 5))) (pushR64Effect (place_matmul.pc code 5) 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_matmul.pc code 5) 1 5).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x55]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place_matmul.pc code 5) 0x55 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place_matmul.pc code 5) 0x55 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 6)
      [0x53] (o_b0_6 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 6) (ForAllInputs (DataPushPre (place_matmul.pc code 6))) (pushR64Effect (place_matmul.pc code 6) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_matmul.pc code 6) 1 3).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x53]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place_matmul.pc code 6) 0x53 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place_matmul.pc code 6) 0x53 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((π.pc code 7) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 7) 6 (.sib 4 none 0 (.d8 0xc0))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 67]
    (.nil)

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 7)
      [0x48, 0x89, 0x74, 0x24, 0xC0] (o_b0_7 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 7) (ForAllInputs (DataStorePre (place_matmul.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((place_matmul.pc code 7) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 7) 6 (.sib 4 none 0 (.d8 0xc0)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 7) 6 (.sib 4 none 0 (.d8 0xc0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x74, 0x24, 0xC0]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 7) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 7) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 71 :=
  .letOp (n := 70) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 8) 2 (.sib 4 none 0 (.d8 0xc8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 67]
    (.nil)

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 8)
      [0x48, 0x89, 0x54, 0x24, 0xC8] (o_b0_8 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 8) (ForAllInputs (DataStorePre (place_matmul.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((place_matmul.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 8) 2 (.sib 4 none 0 (.d8 0xc8)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 8) 2 (.sib 4 none 0 (.d8 0xc8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x54, 0x24, 0xC8]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 8) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 8) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 70) (InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 75 :=
  .letOp (n := 71) (.out (π.pc code 9) (testR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 72) (.out (π.pc code 9) (testR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[57, 57]
    (.letOp (n := 73) (.out (π.pc code 9) (testR32R32Effect (π.pc code 9) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[57, 57]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR32R32Effect (π.pc code 9) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.nil))))

theorem instr_b0_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 9)
      [0x85, 0xC0] (o_b0_9 place_matmul)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 10) := by
  have f9 := (spec_85C0 (place_matmul.pc code 9)).facts
  have r9 := (spec_85C0 (place_matmul.pc code 9)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 72) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 73) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 10) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.pure (condOp 14)) #v[71, 72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 4, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 1, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 10)
      [0x7E, 0x3C] (t_b0 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x3C])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 10) 14 0x3c))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 10) 14 0x3c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 75) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 4) (fall := place_matmul.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 11) (movR32M32LowEffect (π.pc code 11) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 11) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 11) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_matmul.pc code 11)
      [0x8B, 0x35, 0x43, 0x4C, 0x01, 0x00] (o_b1_0 place_matmul)
      rmap%[(0, 0), (1, 1), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 12) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 11) (ForAllInputs (DataLoadPre (place_matmul.pc code 11) (fun s => AddrMode.addr (.rip (place_matmul.rel32 code 0)) s ((place_matmul.pc code 11) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (place_matmul.pc code 11) 6 (.rip (place_matmul.rel32 code 0)))
      [] [] [.reg 6, .rip] :=
    ((movR32M32LowEffect_footprint (place_matmul.pc code 11) 6 (.rip (place_matmul.rel32 code 0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x35, 0x43, 0x4C, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_matmul.pc code 11) 6 (.rip (place_matmul.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_matmul.pc code 11) 6 (.rip (place_matmul.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 12) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 12) (movR32R32Effect (π.pc code 12) 2 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1] []) (.reg (.gpr 3))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32R32Effect (π.pc code 12) 2 3 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 12)
      [0x89, 0xCB] (o_b1_1 place_matmul)
      rmap%[(0, 0), (1, 1), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 13) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 12) (fun s => s.RIP = (place_matmul.pc code 12)) (movR32R32Effect (place_matmul.pc code 12) 2 3 1)
      [.gpr 1] [] [.reg 3, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 12) 2 3 1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xCB]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 12) 0xcb (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 12) 0xcb (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 13) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 13) (movR32R32Effect (π.pc code 13) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32R32Effect (π.pc code 13) 2 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 13)
      [0x89, 0xCA] (o_b1_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 14) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 13) (fun s => s.RIP = (place_matmul.pc code 13)) (movR32R32Effect (place_matmul.pc code 13) 2 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 13) 2 2 1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xCA]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 13) 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 13) 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 14) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 11 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 7, .gpr 0] []) (.reg (.gpr 11))) #v[7, 0]
    (.letOp (n := 62) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 11 (.sib 7 (some 0) 2 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.nil))

theorem instr_b1_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 14)
      [0x4C, 0x8D, 0x1C, 0x87] (o_b1_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 15) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 14) (fun s => s.RIP = (place_matmul.pc code 14)) (leaR64Effect (place_matmul.pc code 14) 11 (.sib 7 (some 0) 2 .none))
      [.gpr 7, .gpr 0] [] [.reg 11, .rip] :=
    ((leaR64Effect_footprint (place_matmul.pc code 14) 11 (.sib 7 (some 0) 2 .none)).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x1C, 0x87]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_matmul.pc code 14) 0x4c (by kernel_decide) 3 (.sib 7 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_matmul.pc code 14) 0x4c (by kernel_decide) 3 (.sib 7 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 15) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b1_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 15)
      [0x48, 0x89, 0xF9] (o_b1_4 place_matmul)
      rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 16) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 15) (fun s => s.RIP = (place_matmul.pc code 15)) (movR64R64Effect (place_matmul.pc code 15) 1 7)
      [.gpr 7] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (place_matmul.pc code 15) 1 7).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xF9]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_matmul.pc code 15) 0x48 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_matmul.pc code 15) 0x48 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 16) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 16) (movsxdR64R32Effect (π.pc code 16) 3 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movsxdR64R32Effect (π.pc code 16) 3 10 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.nil))

theorem instr_b1_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 16)
      [0x4C, 0x63, 0xD2] (o_b1_5 place_matmul)
      rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 17) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 16) (fun s => s.RIP = (place_matmul.pc code 16)) (movsxdR64R32Effect (place_matmul.pc code 16) 3 10 2)
      [.gpr 2] [] [.reg 10, .rip] :=
    ((movsxdR64R32Effect_footprint (place_matmul.pc code 16) 3 10 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x63, 0xD2]) f5
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_matmul.pc code 16) 0x4c (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_matmul.pc code 16) 0x4c (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 17) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 17) (xorR32R32Effect (π.pc code 17) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (xorR32R32Effect (π.pc code 17) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b1_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 17)
      [0x45, 0x31, 0xC9] (o_b1_6 place_matmul)
      rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 18) := by
  have f6 := (spec_4531C9 (place_matmul.pc code 17)).facts
  have r6 := (spec_4531C9 (place_matmul.pc code 17)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 18) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 18) (subR32R32Effect (π.pc code 18) 2 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 6] []) (.reg (.gpr 3))) #v[57, 55]
    (.letOp (n := 70) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (subR32R32Effect (π.pc code 18) 2 3 6) (Reg.operands [.gpr 3, .gpr 6] [])) #v[57, 55]
    (.nil))

theorem instr_b1_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 59), (3, 57), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 18)
      [0x29, 0xF3] (o_b1_7 place_matmul)
      rmap%[(0, 0), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 19) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 18) (fun s => s.RIP = (place_matmul.pc code 18)) (subR32R32Effect (place_matmul.pc code 18) 2 3 6)
      [.gpr 3, .gpr 6] [] [.reg 3, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_matmul.pc code 18) 2 3 6).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xF3]) f7
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_matmul.pc code 18) 0xf3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_matmul.pc code 18) 0xf3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 19) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 19) (leaR32Effect (π.pc code 19) 3 0 (.base 6 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 72) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR32Effect (π.pc code 19) 3 0 (.base 6 (.d8 0xff))) (Reg.operands [.gpr 6] [])) #v[55]
    (.nil))

theorem instr_b1_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 19)
      [0x8D, 0x46, 0xFF] (o_b1_8 place_matmul)
      rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 20) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 19) (fun s => s.RIP = (place_matmul.pc code 19)) (leaR32Effect (place_matmul.pc code 19) 3 0 (.base 6 (.d8 0xff)))
      [.gpr 6] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 19) 3 0 (.base 6 (.d8 0xff))).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x46, 0xFF]) f8
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_matmul.pc code 19) 0 (.base 6 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_matmul.pc code 19) 0 (.base 6 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 20) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 74 :=
  .letOp (n := 73) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd0)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 20) 3 (.sib 4 none 0 (.d8 0xd0))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[69, 4]
    (.nil)

theorem instr_b1_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 20)
      [0x89, 0x5C, 0x24, 0xD0] (o_b1_9 place_matmul)
      rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 21) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 20) (ForAllInputs (DataStorePre (place_matmul.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd0)) s ((place_matmul.pc code 20) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_matmul.pc code 20) 3 (.sib 4 none 0 (.d8 0xd0)))
      [.gpr 3, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_matmul.pc code 20) 3 (.sib 4 none 0 (.d8 0xd0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x5C, 0x24, 0xD0]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_matmul.pc code 20) 3 (.sib 4 none 0 (.d8 0xd0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_matmul.pc code 20) 3 (.sib 4 none 0 (.d8 0xd0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 73) (InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 21) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b1_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 75 :=
  .letOp (n := 74) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd4)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 21) 0 (.sib 4 none 0 (.d8 0xd4))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[71, 4]
    (.nil)

theorem instr_b1_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 21)
      [0x89, 0x44, 0x24, 0xD4] (o_b1_10 place_matmul)
      rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 22) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 21) (ForAllInputs (DataStorePre (place_matmul.pc code 21) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd4)) s ((place_matmul.pc code 21) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_matmul.pc code 21) 0 (.sib 4 none 0 (.d8 0xd4)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_matmul.pc code 21) 0 (.sib 4 none 0 (.d8 0xd4))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x24, 0xD4]) f10
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_matmul.pc code 21) 0 (.sib 4 none 0 (.d8 0xd4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_matmul.pc code 21) 0 (.sib 4 none 0 (.d8 0xd4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 74) (InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 22) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.out (π.pc code 22) (movR32R32Effect (π.pc code 22) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[69]
    (.letOp (n := 76) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR32R32Effect (π.pc code 22) 2 0 3) (Reg.operands [.gpr 3] [])) #v[69]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 75), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 71), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 22)
      [0x89, 0xD8] (t_b1 place_matmul) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 22) (fun s => s.RIP = (place_matmul.pc code 22)) (movR32R32Effect (place_matmul.pc code 22) 2 0 3)
      [.gpr 3] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 22) 2 0 3).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD8]) f11
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 22) 0xd8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 22) 0xd8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 75) (InstrLastInside.out (n := 75) f11 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 76) (ρ' := rmap%[(0, 75), (1, 63), (2, 59), (3, 69), (4, 4), (6, 55), (7, 7), (8, 8), (9, 67), (10, 65), (11, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 23)) f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 77) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 23) (testR32R32Effect (π.pc code 23) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR32R32Effect (π.pc code 23) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_matmul.pc code 23)
      [0x85, 0xC0] (o_b2_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 24) := by
  have f0 := (spec_85C0 (place_matmul.pc code 23)).facts
  have r0 := (spec_85C0 (place_matmul.pc code 23)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 24) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 24)
      [0x79, 0x1D] (t_b2 place_matmul) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x79, 0x1D])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 24) 9 0x1d))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 24) 9 0x1d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 5) (fall := place_matmul.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 25) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 25) 6 (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil)

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_matmul.pc code 25)
      [0xC7, 0x01, 0x00, 0x00, 0x00, 0x00] (o_b3_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 26) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 25) (ForAllInputs (DataStorePre (place_matmul.pc code 25) (fun s => AddrMode.addr (.base 1 .none) s ((place_matmul.pc code 25) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (place_matmul.pc code 25) 6 (.base 1 .none) 0x0)
      [.gpr 1] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_matmul.pc code 25) 6 (.base 1 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x01, 0x00, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_matmul.pc code 25) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_matmul.pc code 25) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 26) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 1 0x4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 26)
      [0x48, 0x83, 0xC1, 0x04] (o_b3_1 place_matmul)
      rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 27) := by
  have f1 := (spec_4883C104 (place_matmul.pc code 26)).facts
  have r1 := (spec_4883C104 (place_matmul.pc code 26)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 27) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 27) (addR64R64Effect (π.pc code 27) 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 10] []) (.reg (.gpr 9))) #v[9, 10]
    (.letOp (n := 59) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64R64Effect (π.pc code 27) 9 10) (Reg.operands [.gpr 9, .gpr 10] [])) #v[9, 10]
    (.nil))

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 27)
      [0x4D, 0x01, 0xD1] (o_b3_2 place_matmul)
      rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 28) := by
  have f2 := (spec_4D01D1 (place_matmul.pc code 27)).facts
  have r2 := (spec_4D01D1 (place_matmul.pc code 27)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 28) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 28) (cmpR64R64Effect (π.pc code 28) 11 1) (EffectPart.reads (.flag .ZF) [.gpr 11, .gpr 1] []) (.flag .ZF)) #v[11, 56]
    (.letOp (n := 61) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR64R64Effect (π.pc code 28) 11 1) (Reg.operands [.gpr 11, .gpr 1] [])) #v[11, 56]
    (.nil))

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 28)
      [0x49, 0x39, 0xCB] (o_b3_3 place_matmul)
      rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 29) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 28) (fun s => s.RIP = (place_matmul.pc code 28)) (cmpR64R64Effect (place_matmul.pc code 28) 11 1)
      [.gpr 11, .gpr 1] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_matmul.pc code 28) 11 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x39, 0xCB]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_matmul.pc code 28) 0x49 0xcb (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_matmul.pc code 28) 0x49 0xcb (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 29) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 2, RegMap.args [(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 58), (10, 10), (11, 11), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 29)
      [0x75, 0xEA] (t_b3 place_matmul) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xEA])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 29) 5 0xea))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 29) 5 0xea))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 2) (fall := place_matmul.blockAddr code 4) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place_matmul.pc code 30)
      [0x5B] (o_b4_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 31) := by
  have f0 := (spec_5B (place_matmul.pc code 30)).facts
  have r0 := (spec_5B (place_matmul.pc code 30)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 31) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 1 5) (Reg.operands [.gpr 4] [])) #v[56]
    (.nil)))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 31)
      [0x5D] (o_b4_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 32) := by
  have f1 := (spec_5D (place_matmul.pc code 31)).facts
  have r1 := (spec_5D (place_matmul.pc code 31)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 32) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 32) (popR64Effect (π.pc code 32) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 32) (ForAllInputs (DataPopPre (π.pc code 32))) (popR64Effect (π.pc code 32) 2 12) (Reg.operands [.gpr 4] [])) #v[59]
    (.nil)))

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 32)
      [0x41, 0x5C] (o_b4_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 33) := by
  have f2 := (spec_415C (place_matmul.pc code 32)).facts
  have r2 := (spec_415C (place_matmul.pc code 32)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 33) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 67 :=
  .letOp (n := 64) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 33) (popR64Effect (π.pc code 33) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 33) (ForAllInputs (DataPopPre (π.pc code 33))) (popR64Effect (π.pc code 33) 2 13) (Reg.operands [.gpr 4] [])) #v[62]
    (.nil)))

theorem instr_b4_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 62), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 33)
      [0x41, 0x5D] (o_b4_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 34) := by
  have f3 := (spec_415D (place_matmul.pc code 33)).facts
  have r3 := (spec_415D (place_matmul.pc code 33)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f3 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 65) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 34) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 70 :=
  .letOp (n := 67) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 34) (popR64Effect (π.pc code 34) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 34) (ForAllInputs (DataPopPre (π.pc code 34))) (popR64Effect (π.pc code 34) 2 14) (Reg.operands [.gpr 4] [])) #v[65]
    (.nil)))

theorem instr_b4_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 34)
      [0x41, 0x5E] (o_b4_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 35) := by
  have f4 := (spec_415E (place_matmul.pc code 34)).facts
  have r4 := (spec_415E (place_matmul.pc code 34)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f4 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 68) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 35) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 73 :=
  .letOp (n := 70) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 2 15) (Reg.operands [.gpr 4] [])) #v[68]
    (.nil)))

theorem instr_b4_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 68), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 35)
      [0x41, 0x5F] (o_b4_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 36) := by
  have f5 := (spec_415F (place_matmul.pc code 35)).facts
  have r5 := (spec_415F (place_matmul.pc code 35)).run cm blockCode
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f5 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 71) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 36) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[71]
    (.letOp (n := 74) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 36) (ForAllInputs (DataRetPre (π.pc code 36))) (retEffect) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 74), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76) (some ⟨73, by decide⟩)))))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 71), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 36)
      [0xC3] (t_b4 place_matmul) := by
  have f6 := (spec_C3 (place_matmul.pc code 36)).facts
  have r6 := (spec_C3 (place_matmul.pc code 36)).run cm blockCode
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f6 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 74) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 75) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 74), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 64), (14, 67), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f6 r6 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 0 (.sib 4 none 0 (.d8 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((π.pc code 37) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 37) 0 (.sib 4 none 0 (.d8 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_matmul.pc code 37)
      [0x48, 0x8B, 0x44, 0x24, 0xC8] (o_b5_0 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 38) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 37) (ForAllInputs (DataLoadPre (place_matmul.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((place_matmul.pc code 37) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_matmul.pc code 37) 0 (.sib 4 none 0 (.d8 0xc8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 37) 0 (.sib 4 none 0 (.d8 0xc8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x44, 0x24, 0xC8]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 37) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 37) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 38) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 38) (movR32R32Effect (π.pc code 38) 3 8 6) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6] []) (.reg (.gpr 8))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32R32Effect (π.pc code 38) 3 8 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 38)
      [0x41, 0x89, 0xF0] (o_b5_1 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 39) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 38) (fun s => s.RIP = (place_matmul.pc code 38)) (movR32R32Effect (place_matmul.pc code 38) 3 8 6)
      [.gpr 6] [] [.reg 8, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 38) 3 8 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xF0]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_matmul.pc code 38) 0x41 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_matmul.pc code 38) 0x41 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 39) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 39) 11 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 11, .gpr 4] [])) #v[11, 4]
    (.nil)

theorem instr_b5_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 39)
      [0x4C, 0x89, 0x5C, 0x24, 0xE8] (o_b5_2 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 40) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 39) (ForAllInputs (DataStorePre (place_matmul.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((place_matmul.pc code 39) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 39) 11 (.sib 4 none 0 (.d8 0xe8)))
      [.gpr 11, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 39) 11 (.sib 4 none 0 (.d8 0xe8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x5C, 0x24, 0xE8]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 39) 0x4c (by kernel_decide) 3 (.sib 4 none 0 (.d8 0xe8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 39) 0x4c (by kernel_decide) 3 (.sib 4 none 0 (.d8 0xe8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 40) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 40) (movsxdR64R32Effect (π.pc code 40) 3 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 61) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movsxdR64R32Effect (π.pc code 40) 3 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b5_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 40)
      [0x4C, 0x63, 0xE6] (o_b5_3 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 41) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 40) (fun s => s.RIP = (place_matmul.pc code 40)) (movsxdR64R32Effect (place_matmul.pc code 40) 3 12 6)
      [.gpr 6] [] [.reg 12, .rip] :=
    ((movsxdR64R32Effect_footprint (place_matmul.pc code 40) 3 12 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x63, 0xE6]) f3
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_matmul.pc code 40) 0x4c (by kernel_decide) 0xe6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_matmul.pc code 40) 0x4c (by kernel_decide) 0xe6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 41) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 41) 10 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.nil)

theorem instr_b5_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 41)
      [0x4C, 0x89, 0x54, 0x24, 0xF0] (o_b5_4 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 42) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 41) (ForAllInputs (DataStorePre (place_matmul.pc code 41) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((place_matmul.pc code 41) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 41) 10 (.sib 4 none 0 (.d8 0xf0)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 41) 10 (.sib 4 none 0 (.d8 0xf0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x54, 0x24, 0xF0]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 41) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 41) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 42) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 42) (shrR32Effect (π.pc code 42) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (shrR32Effect (π.pc code 42) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b5_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 57), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 42)
      [0x41, 0xC1, 0xE8, 0x04] (o_b5_5 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 43) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 42) (fun s => s.RIP = (place_matmul.pc code 42)) (shrR32Effect (place_matmul.pc code 42) 4 8 4)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    ((shrR32Effect_footprint (place_matmul.pc code 42) 4 8 4).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE8, 0x04]) f5
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_rex_effect_step (place_matmul.pc code 42) 0x41 0xe8 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_rex_effect_exact (place_matmul.pc code 42) 0x41 0xe8 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 43) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 43) (pxorXmmXmmEffect (π.pc code 43) 5 9 9) (EffectPart.reads (.reg (.xmm 9)) [.xmm 9, .xmm 9] []) (.reg (.xmm 9))) #v[32, 32]
    (.letOp (n := 66) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (pxorXmmXmmEffect (π.pc code 43) 5 9 9) (Reg.operands [.xmm 9, .xmm 9] [])) #v[32, 32]
    (.nil))

theorem instr_b5_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 43)
      [0x66, 0x45, 0x0F, 0xEF, 0xC9] (o_b5_6 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 44) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 43) (fun s => s.RIP = (place_matmul.pc code 43)) (pxorXmmXmmEffect (place_matmul.pc code 43) 5 9 9)
      [.xmm 9, .xmm 9] [] [.xmm 9, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_matmul.pc code 43) 5 9 9).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x45, 0x0F, 0xEF, 0xC9]) f6
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_rex_effect_step (place_matmul.pc code 43) 0x45 (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_rex_effect_exact (place_matmul.pc code 43) 0x45 (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.xmm 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 44) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 44) (pxorXmmXmmEffect (π.pc code 44) 5 8 8) (EffectPart.reads (.reg (.xmm 8)) [.xmm 8, .xmm 8] []) (.reg (.xmm 8))) #v[31, 31]
    (.letOp (n := 68) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (pxorXmmXmmEffect (π.pc code 44) 5 8 8) (Reg.operands [.xmm 8, .xmm 8] [])) #v[31, 31]
    (.nil))

theorem instr_b5_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 44)
      [0x66, 0x45, 0x0F, 0xEF, 0xC0] (o_b5_7 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 45) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 44) (fun s => s.RIP = (place_matmul.pc code 44)) (pxorXmmXmmEffect (place_matmul.pc code 44) 5 8 8)
      [.xmm 8, .xmm 8] [] [.xmm 8, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_matmul.pc code 44) 5 8 8).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x45, 0x0F, 0xEF, 0xC0]) f7
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_rex_effect_step (place_matmul.pc code 44) 0x45 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_rex_effect_exact (place_matmul.pc code 44) 0x45 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f7 (.reg (.xmm 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 45) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 13 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 45) 13 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b5_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 45)
      [0x4C, 0x8B, 0x68, 0x08] (o_b5_8 place_matmul)
      rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 46) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 45) (ForAllInputs (DataLoadPre (place_matmul.pc code 45) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((place_matmul.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_matmul.pc code 45) 13 (.base 0 (.d8 0x8)))
      [.gpr 0] [] [.reg 13, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 45) 13 (.base 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x68, 0x08]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 45) 0x4c (by kernel_decide) 5 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 45) 0x4c (by kernel_decide) 5 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f8 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 46) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 0 (.sib 4 none 0 (.d8 0xc0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 46) 0 (.sib 4 none 0 (.d8 0xc0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 46)
      [0x48, 0x8B, 0x44, 0x24, 0xC0] (o_b5_9 place_matmul)
      rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 47) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 46) (ForAllInputs (DataLoadPre (place_matmul.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((place_matmul.pc code 46) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_matmul.pc code 46) 0 (.sib 4 none 0 (.d8 0xc0)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 46) 0 (.sib 4 none 0 (.d8 0xc0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x44, 0x24, 0xC0]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 46) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 46) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 47) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 47) (shlR64Effect (π.pc code 47) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (shlR64Effect (π.pc code 47) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.nil))

theorem instr_b5_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 63), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 47)
      [0x49, 0xC1, 0xE0, 0x04] (o_b5_10 place_matmul)
      rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 48) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 47) (fun s => s.RIP = (place_matmul.pc code 47)) (shlR64Effect (place_matmul.pc code 47) 4 8 4)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    ((shlR64Effect_footprint (place_matmul.pc code 47) 4 8 4).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xC1, 0xE0, 0x04]) f10
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place_matmul.pc code 47) 0x49 0xe0 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place_matmul.pc code 47) 0x49 0xe0 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f10 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 48) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[71]
    (.nil))

theorem instr_b5_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 71), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 48)
      [0x48, 0x8B, 0x40, 0x08] (o_b5_11 place_matmul)
      rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 49) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 48) (ForAllInputs (DataLoadPre (place_matmul.pc code 48) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((place_matmul.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_matmul.pc code 48) 0 (.base 0 (.d8 0x8)))
      [.gpr 0] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 48) 0 (.base 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x40, 0x08]) f11
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 48) 0x48 (by kernel_decide) 0 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 48) 0x48 (by kernel_decide) 0 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f11 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 49) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 78 :=
  .letOp (n := 77) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb8)) s ((π.pc code 49) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 49) 0 (.sib 4 none 0 (.d8 0xb8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[75, 4]
    (.nil)

theorem instr_b5_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 49)
      [0x48, 0x89, 0x44, 0x24, 0xB8] (o_b5_12 place_matmul)
      rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 50) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 49) (ForAllInputs (DataStorePre (place_matmul.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb8)) s ((place_matmul.pc code 49) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 49) 0 (.sib 4 none 0 (.d8 0xb8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 49) 0 (.sib 4 none 0 (.d8 0xb8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0xB8]) f12
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 49) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 49) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 77) (InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 50) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 78 :=
  .letOp (n := 78) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (fun _ => nopEffect (π.pc code 50) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 78) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 50)
      [0x0F, 0x1F, 0x44, 0x00, 0x00] (t_b5 place_matmul) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 50) (fun s => s.RIP = (place_matmul.pc code 50)) (fun _ => nopEffect (place_matmul.pc code 50) 5)
      [] [] [.rip] :=
    ((nopEffect_footprint (place_matmul.pc code 50) 5).facts pre_rip)
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x1F, 0x44, 0x00, 0x00]) f13
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place_matmul.pc code 50) [] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place_matmul.pc code 50) [] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 78) (InstrLastInside.exec (n := 78) (ρ' := rmap%[(0, 75), (1, 1), (4, 4), (6, 6), (8, 73), (9, 9), (10, 10), (11, 11), (12, 60), (13, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 67), (32, 65), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 51)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 79) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd8)) s ((π.pc code 51) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 51) 1 (.sib 4 none 0 (.d8 0xd8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.nil)

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place_matmul.pc code 51)
      [0x48, 0x89, 0x4C, 0x24, 0xD8] (o_b6_0 place_matmul)
      rmap%[(1, 1), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 52) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 51) (ForAllInputs (DataStorePre (place_matmul.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd8)) s ((place_matmul.pc code 51) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 51) 1 (.sib 4 none 0 (.d8 0xd8)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 51) 1 (.sib 4 none 0 (.d8 0xd8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x4C, 0x24, 0xD8]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 51) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xd8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 51) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xd8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 52) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 52) (movR64R64Effect (π.pc code 52) 5 9) (EffectPart.reads (.reg (.gpr 5)) [.gpr 9] []) (.reg (.gpr 5))) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR64R64Effect (π.pc code 52) 5 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 52)
      [0x4C, 0x89, 0xCD] (o_b6_1 place_matmul)
      rmap%[(1, 1), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 53) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 52) (fun s => s.RIP = (place_matmul.pc code 52)) (movR64R64Effect (place_matmul.pc code 52) 5 9)
      [.gpr 9] [] [.reg 5, .rip] :=
    ((movR64R64Effect_footprint (place_matmul.pc code 52) 5 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xCD]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_matmul.pc code 52) 0x4c 0xcd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_matmul.pc code 52) 0x4c 0xcd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 53) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 53) (xorR32R32Effect (π.pc code 53) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (xorR32R32Effect (π.pc code 53) 2 3 3) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 53)
      [0x31, 0xDB] (o_b6_2 place_matmul)
      rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 54) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 53) (fun s => s.RIP = (place_matmul.pc code 53)) (xorR32R32Effect (place_matmul.pc code 53) 2 3 3)
      [] [] [.reg 3, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place_matmul.pc code 53) 2 3).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xDB]) f2
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place_matmul.pc code 53) 0xdb (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place_matmul.pc code 53) 0xdb (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 54) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 54) (pxorXmmXmmEffect (π.pc code 54) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 61) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (pxorXmmXmmEffect (π.pc code 54) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.nil))

theorem instr_b6_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 54)
      [0x66, 0x0F, 0xEF, 0xD2] (o_b6_3 place_matmul)
      rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 55) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 54) (fun s => s.RIP = (place_matmul.pc code 54)) (pxorXmmXmmEffect (place_matmul.pc code 54) 4 2 2)
      [.xmm 2, .xmm 2] [] [.xmm 2, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_matmul.pc code 54) 4 2 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xD2]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_matmul.pc code 54) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_matmul.pc code 54) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 55) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((π.pc code 55) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 55) 9 (.sib 4 none 0 (.d8 0xe0))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.nil)

theorem instr_b6_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 55)
      [0x4C, 0x89, 0x4C, 0x24, 0xE0] (o_b6_4 place_matmul)
      rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 56) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 55) (ForAllInputs (DataStorePre (place_matmul.pc code 55) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe0)) s ((place_matmul.pc code 55) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_matmul.pc code 55) 9 (.sib 4 none 0 (.d8 0xe0)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_matmul.pc code 55) 9 (.sib 4 none 0 (.d8 0xe0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x4C, 0x24, 0xE0]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_matmul.pc code 55) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_matmul.pc code 55) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 56) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b6_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 56) (pxorXmmXmmEffect (π.pc code 56) 4 7 7) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 7] []) (.reg (.xmm 7))) #v[30, 30]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (pxorXmmXmmEffect (π.pc code 56) 4 7 7) (Reg.operands [.xmm 7, .xmm 7] [])) #v[30, 30]
    (.nil))

theorem instr_b6_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 56)
      [0x66, 0x0F, 0xEF, 0xFF] (o_b6_5 place_matmul)
      rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 57) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 56) (fun s => s.RIP = (place_matmul.pc code 56)) (pxorXmmXmmEffect (place_matmul.pc code 56) 4 7 7)
      [.xmm 7, .xmm 7] [] [.xmm 7, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_matmul.pc code 56) 4 7 7).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_matmul.pc code 56) 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_matmul.pc code 56) 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 57) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (fun _ => nopEffect (π.pc code 57) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 57)
      [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (t_b6 place_matmul) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 57) (fun s => s.RIP = (place_matmul.pc code 57)) (fun _ => nopEffect (place_matmul.pc code 57) 9)
      [] [] [.rip] :=
    ((nopEffect_footprint (place_matmul.pc code 57) 9).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place_matmul.pc code 57) [0x66] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place_matmul.pc code 57) [0x66] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 65) (InstrLastInside.exec (n := 65) (ρ' := rmap%[(1, 1), (3, 58), (4, 4), (5, 56), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 63), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 58)) f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 66) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 2 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place_matmul.pc code 58)
      [0x89, 0xDF] (o_b7_0 place_matmul)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 59) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 58) (fun s => s.RIP = (place_matmul.pc code 58)) (movR32R32Effect (place_matmul.pc code 58) 2 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 58) 2 7 3).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xDF]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 58) 0xdf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 58) 0xdf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 59) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 59) (movR32R32Effect (π.pc code 59) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR32R32Effect (π.pc code 59) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b7_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 59)
      [0x89, 0xE8] (o_b7_1 place_matmul)
      rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 60) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 59) (fun s => s.RIP = (place_matmul.pc code 59)) (movR32R32Effect (place_matmul.pc code 59) 2 0 5)
      [.gpr 5] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 59) 2 0 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xE8]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 59) 0xe8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 59) 0xe8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 60) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 60) (pxorXmmXmmEffect (π.pc code 60) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (pxorXmmXmmEffect (π.pc code 60) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b7_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 60)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b7_2 place_matmul)
      rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 61) := by
  have f2 := (spec_660FEFC0 (place_matmul.pc code 60)).facts
  have r2 := (spec_660FEFC0 (place_matmul.pc code 60)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 61) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 65 :=
  .letOp (n := 61) (.out (π.pc code 61) (testR32R32Effect (π.pc code 61) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 62) (.out (π.pc code 61) (testR32R32Effect (π.pc code 61) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[6, 6]
    (.letOp (n := 63) (.out (π.pc code 61) (testR32R32Effect (π.pc code 61) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[6, 6]
    (.letOp (n := 64) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (testR32R32Effect (π.pc code 61) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.nil))))

theorem instr_b7_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 61)
      [0x85, 0xF6] (o_b7_3 place_matmul)
      rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 62) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 61) (fun s => s.RIP = (place_matmul.pc code 61)) (testR32R32Effect (place_matmul.pc code 61) 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_matmul.pc code 61) 2 6 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) f3
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place_matmul.pc code 61) 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place_matmul.pc code 61) 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 63) f3 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 62) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 14)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 25, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 8, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 61), (20, 62), (21, 63), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 62)
      [0x0F, 0x8E, 0xA6, 0x02, 0x00, 0x00] (t_b7 place_matmul) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0xA6, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 62) 14 0x2a6))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 62) 14 0x2a6))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 25) (fall := place_matmul.blockAddr code 8) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 63) (movR64M64Effect (π.pc code 63) 1 (.sib 4 none 0 (.d8 0xc0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 63) (ForAllInputs (DataLoadPre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 63) 1 (.sib 4 none 0 (.d8 0xc0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place_matmul.pc code 63)
      [0x48, 0x8B, 0x4C, 0x24, 0xC0] (o_b8_0 place_matmul)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 64) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 63) (ForAllInputs (DataLoadPre (place_matmul.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc0)) s ((place_matmul.pc code 63) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_matmul.pc code 63) 1 (.sib 4 none 0 (.d8 0xc0)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 63) 1 (.sib 4 none 0 (.d8 0xc0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4C, 0x24, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 63) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 63) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 64) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 64) (cmpMImm8Effect (π.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 64) (cmpMImm8Effect (π.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd4)) s ((π.pc code 64) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)))

theorem instr_b8_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 64)
      [0x83, 0x7C, 0x24, 0xD4, 0x0E] (o_b8_1 place_matmul)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 65) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 64) (ForAllInputs (DataLoadPre (place_matmul.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xd4)) s ((place_matmul.pc code 64) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (place_matmul.pc code 64) 5 32 (.sib 4 none 0 (.d8 0xd4)) 0xe)
      [.gpr 4] [] [.flags, .rip] :=
    ((cmpMImm8Effect32_footprint (place_matmul.pc code 64) 5 (.sib 4 none 0 (.d8 0xd4)) 0xe).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x7C, 0x24, 0xD4, 0x0E]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data (place_matmul.pc code 64) (.sib 4 none 0 (.d8 0xd4)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xe)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data (place_matmul.pc code 64) (.sib 4 none 0 (.d8 0xd4)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xe)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 65) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 65) (movR64M64Effect (π.pc code 65) 11 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 1] []) (.reg (.gpr 11))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 65) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 65) 11 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b8_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 65)
      [0x4C, 0x8B, 0x19] (o_b8_2 place_matmul)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 66) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 65) (ForAllInputs (DataLoadPre (place_matmul.pc code 65) (fun s => AddrMode.addr (.base 1 .none) s ((place_matmul.pc code 65) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (place_matmul.pc code 65) 11 (.base 1 .none))
      [.gpr 1] [] [.reg 11, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 65) 11 (.base 1 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x19]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 65) 0x4c (by kernel_decide) 3 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 65) 0x4c (by kernel_decide) 3 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 66) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 66) (movR64M64Effect (π.pc code 66) 1 (.sib 4 none 0 (.d8 0xc8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((π.pc code 66) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 66) 1 (.sib 4 none 0 (.d8 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b8_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 66)
      [0x48, 0x8B, 0x4C, 0x24, 0xC8] (o_b8_3 place_matmul)
      rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 67) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 66) (ForAllInputs (DataLoadPre (place_matmul.pc code 66) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc8)) s ((place_matmul.pc code 66) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_matmul.pc code 66) 1 (.sib 4 none 0 (.d8 0xc8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 66) 1 (.sib 4 none 0 (.d8 0xc8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4C, 0x24, 0xC8]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 66) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 66) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 67) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 10 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1] []) (.reg (.gpr 10))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 67) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 67) 10 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[62]
    (.nil))

theorem instr_b8_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 67)
      [0x4C, 0x8B, 0x11] (o_b8_4 place_matmul)
      rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 68) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 67) (ForAllInputs (DataLoadPre (place_matmul.pc code 67) (fun s => AddrMode.addr (.base 1 .none) s ((place_matmul.pc code 67) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (place_matmul.pc code 67) 10 (.base 1 .none))
      [.gpr 1] [] [.reg 10, .rip] :=
    ((movR64M64Effect_footprint (place_matmul.pc code 67) 10 (.base 1 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x11]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_matmul.pc code 67) 0x4c (by kernel_decide) 2 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_matmul.pc code 67) 0x4c (by kernel_decide) 2 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 68) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b8 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 66) ⟨.local 28, RegMap.args [(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 64), (11, 60), (12, 12), (13, 13), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 68)
      [0x0F, 0x86, 0xED, 0x02, 0x00, 0x00] (t_b8 place_matmul) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x86, 0xED, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 68) 6 0x2ed))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 68) 6 0x2ed))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 66) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 28) (fall := place_matmul.blockAddr code 9) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 69) (leaR64Effect (π.pc code 69) 9 (.sib 11 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 3] []) (.reg (.gpr 9))) #v[11, 3]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (leaR64Effect (π.pc code 69) 9 (.sib 11 (some 3) 0 .none)) (Reg.operands [.gpr 11, .gpr 3] [])) #v[11, 3]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place_matmul.pc code 69)
      [0x4D, 0x8D, 0x0C, 0x1B] (o_b9_0 place_matmul)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 70) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 69) (fun s => s.RIP = (place_matmul.pc code 69)) (leaR64Effect (place_matmul.pc code 69) 9 (.sib 11 (some 3) 0 .none))
      [.gpr 11, .gpr 3] [] [.reg 9, .rip] :=
    ((leaR64Effect_footprint (place_matmul.pc code 69) 9 (.sib 11 (some 3) 0 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x8D, 0x0C, 0x1B]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_matmul.pc code 69) 0x4d (by kernel_decide) 1 (.sib 11 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_matmul.pc code 69) 0x4d (by kernel_decide) 1 (.sib 11 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 70) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 70) (leaR64Effect (π.pc code 70) 1 (.sib 10 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10, .gpr 5] []) (.reg (.gpr 1))) #v[10, 5]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (leaR64Effect (π.pc code 70) 1 (.sib 10 (some 5) 0 .none)) (Reg.operands [.gpr 10, .gpr 5] [])) #v[10, 5]
    (.nil))

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 70)
      [0x49, 0x8D, 0x0C, 0x2A] (o_b9_1 place_matmul)
      rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 71) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 70) (fun s => s.RIP = (place_matmul.pc code 70)) (leaR64Effect (place_matmul.pc code 70) 1 (.sib 10 (some 5) 0 .none))
      [.gpr 10, .gpr 5] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place_matmul.pc code 70) 1 (.sib 10 (some 5) 0 .none)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x0C, 0x2A]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_matmul.pc code 70) 0x49 (by kernel_decide) 1 (.sib 10 (some 5) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_matmul.pc code 70) 0x49 (by kernel_decide) 1 (.sib 10 (some 5) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 71) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 71) (pxorXmmXmmEffect (π.pc code 71) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (pxorXmmXmmEffect (π.pc code 71) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b9_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 71)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b9_2 place_matmul)
      rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 72) := by
  have f2 := (spec_660FEFC9 (place_matmul.pc code 71)).facts
  have r2 := (spec_660FEFC9 (place_matmul.pc code 71)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 72) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 72) (xorR32R32Effect (π.pc code 72) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (xorR32R32Effect (π.pc code 72) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b9_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 72)
      [0x31, 0xD2] (o_b9_3 place_matmul)
      rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 73) := by
  have f3 := (spec_31D2 (place_matmul.pc code 72)).facts
  have r3 := (spec_31D2 (place_matmul.pc code 72)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 73) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (fun _ => nopEffect (π.pc code 73) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 73)
      [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00] (t_b9 place_matmul) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 73) (fun s => s.RIP = (place_matmul.pc code 73)) (fun _ => nopEffect (place_matmul.pc code 73) 7)
      [] [] [.rip] :=
    ((nopEffect_footprint (place_matmul.pc code 73) 7).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place_matmul.pc code 73) [] (by kernel_decide) (by kernel_decide) (.base 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place_matmul.pc code 73) [] (by kernel_decide) (by kernel_decide) (.base 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 63) (InstrLastInside.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (24, 59), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 74)) f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 64) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 74) (movdquXmmM128Effect (π.pc code 74) 5 0 (.sib 1 (some 2) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 1, .gpr 2] []) (.reg (.xmm 0))) #v[1, 2]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.sib 1 (some 2) 0 .none) s ((π.pc code 74) + BitVec.ofNat 64 5)) 16)) (movdquXmmM128Effect (π.pc code 74) 5 0 (.sib 1 (some 2) 0 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.nil))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place_matmul.pc code 74)
      [0xF3, 0x0F, 0x6F, 0x04, 0x11] (o_b10_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 75) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 74) (ForAllInputs (DataLoadPre (place_matmul.pc code 74) (fun s => AddrMode.addr (.sib 1 (some 2) 0 .none) s ((place_matmul.pc code 74) + BitVec.ofNat 64 5)) 16)) (movdquXmmM128Effect (place_matmul.pc code 74) 5 0 (.sib 1 (some 2) 0 .none))
      [.gpr 1, .gpr 2] [] [.xmm 0, .rip] :=
    ((movdquXmmM128Effect_footprint (place_matmul.pc code 74) 5 0 (.sib 1 (some 2) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x6F, 0x04, 0x11]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movdqu_xmm_m128_effect_step_data (place_matmul.pc code 74) 0 (.sib 1 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movdqu_xmm_m128_effect_exact_data (place_matmul.pc code 74) 0 (.sib 1 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 75) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 75) (movdquXmmM128Effect (π.pc code 75) 6 11 (.sib 9 (some 2) 0 .none)) (EffectPart.reads (.reg (.xmm 11)) [.gpr 9, .gpr 2] []) (.reg (.xmm 11))) #v[9, 2]
    (.letOp (n := 58) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 9 (some 2) 0 .none) s ((π.pc code 75) + BitVec.ofNat 64 6)) 16)) (movdquXmmM128Effect (π.pc code 75) 6 11 (.sib 9 (some 2) 0 .none)) (Reg.operands [.gpr 9, .gpr 2] [])) #v[9, 2]
    (.nil))

theorem instr_b10_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 75)
      [0xF3, 0x45, 0x0F, 0x6F, 0x1C, 0x11] (o_b10_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 76) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 75) (ForAllInputs (DataLoadPre (place_matmul.pc code 75) (fun s => AddrMode.addr (.sib 9 (some 2) 0 .none) s ((place_matmul.pc code 75) + BitVec.ofNat 64 6)) 16)) (movdquXmmM128Effect (place_matmul.pc code 75) 6 11 (.sib 9 (some 2) 0 .none))
      [.gpr 9, .gpr 2] [] [.xmm 11, .rip] :=
    ((movdquXmmM128Effect_footprint (place_matmul.pc code 75) 6 11 (.sib 9 (some 2) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x45, 0x0F, 0x6F, 0x1C, 0x11]) f1
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movdqu_xmm_m128_rex_effect_step_data (place_matmul.pc code 75) 0x45 (by kernel_decide) 3 (.sib 9 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movdqu_xmm_m128_rex_effect_exact_data (place_matmul.pc code 75) 0x45 (by kernel_decide) 3 (.sib 9 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 76) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 76) (movdqaXmmXmmEffect (π.pc code 76) 4 6 7) (EffectPart.reads (.reg (.xmm 6)) [.xmm 7] []) (.reg (.xmm 6))) #v[30]
    (.letOp (n := 60) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movdqaXmmXmmEffect (π.pc code 76) 4 6 7) (Reg.operands [.xmm 7] [])) #v[30]
    (.nil))

theorem instr_b10_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 76)
      [0x66, 0x0F, 0x6F, 0xF7] (o_b10_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 77) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 76) (fun s => s.RIP = (place_matmul.pc code 76)) (movdqaXmmXmmEffect (place_matmul.pc code 76) 4 6 7)
      [.xmm 7] [] [.xmm 6, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 76) 4 6 7).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0xF7]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_effect_step (place_matmul.pc code 76) 0xf7 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_effect_exact (place_matmul.pc code 76) 0xf7 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 77) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 77) (movdqaXmmXmmEffect (π.pc code 77) 4 5 7) (EffectPart.reads (.reg (.xmm 5)) [.xmm 7] []) (.reg (.xmm 5))) #v[30]
    (.letOp (n := 62) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movdqaXmmXmmEffect (π.pc code 77) 4 5 7) (Reg.operands [.xmm 7] [])) #v[30]
    (.nil))

theorem instr_b10_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 77)
      [0x66, 0x0F, 0x6F, 0xEF] (o_b10_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 78) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 77) (fun s => s.RIP = (place_matmul.pc code 77)) (movdqaXmmXmmEffect (place_matmul.pc code 77) 4 5 7)
      [.xmm 7] [] [.xmm 5, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 77) 4 5 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0xEF]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_effect_step (place_matmul.pc code 77) 0xef (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_effect_exact (place_matmul.pc code 77) 0xef (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 78) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 78) (addR64Imm8Effect (π.pc code 78) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (addR64Imm8Effect (π.pc code 78) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b10_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 78)
      [0x48, 0x83, 0xC2, 0x10] (o_b10_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 79) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 78) (fun s => s.RIP = (place_matmul.pc code 78)) (addR64Imm8Effect (place_matmul.pc code 78) 2 0x10)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_matmul.pc code 78) 2 0x10).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC2, 0x10]) f4
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_matmul.pc code 78) 0x48 0xc2 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_matmul.pc code 78) 0x48 0xc2 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 79) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 79) (pcmpgtbXmmXmmEffect (π.pc code 79) 4 6 0) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 0] []) (.reg (.xmm 6))) #v[59, 55]
    (.letOp (n := 66) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (pcmpgtbXmmXmmEffect (π.pc code 79) 4 6 0) (Reg.operands [.xmm 6, .xmm 0] [])) #v[59, 55]
    (.nil))

theorem instr_b10_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 59), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 79)
      [0x66, 0x0F, 0x64, 0xF0] (o_b10_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 80) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 79) (fun s => s.RIP = (place_matmul.pc code 79)) (pcmpgtbXmmXmmEffect (place_matmul.pc code 79) 4 6 0)
      [.xmm 6, .xmm 0] [] [.xmm 6, .rip] :=
    ((pcmpgtbXmmXmmEffect_footprint (place_matmul.pc code 79) 4 6 0).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x64, 0xF0]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (pcmpgtb_xmm_xmm_effect_step (place_matmul.pc code 79) 0xf0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pcmpgtb_xmm_xmm_effect_exact (place_matmul.pc code 79) 0xf0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 80) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.matmul
