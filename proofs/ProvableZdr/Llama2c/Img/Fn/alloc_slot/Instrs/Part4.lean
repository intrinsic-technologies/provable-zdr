/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.alloc_slot
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Adc
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.alloc_slot

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_48C7C0F0FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0xC7, 0xC0, 0xF0, 0xFF, 0xFF, 0xFF] (fun s => s.RIP = p) (movR64Imm32Effect p 0 0xfffffff0)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0xC0, 0xF0, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step p 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffffff0) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact p 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffffff0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64Imm32Effect_footprint p 0 0xfffffff0).facts pre_rip)

private theorem spec_4829D0 (p : BitVec 64) :
    EngineSpec p [0x48, 0x29, 0xD0] (fun s => s.RIP = p) (subR64R64Effect p 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step p 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact p 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64R64Effect_footprint p 0 2).facts pre_rip)

private theorem spec_25FF0F0000 (p : BitVec 64) :
    EngineSpec p [0x25, 0xFF, 0x0F, 0x00, 0x00] (fun s => s.RIP = p) (andEaxImm32Effect p 0xfff)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xFF, 0x0F, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step p 0xfff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact p 0xfff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andEaxImm32Effect_footprint p 0xfff).facts pre_rip)

private theorem spec_4C8D540210 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x8D, 0x54, 0x02, 0x10] (fun s => s.RIP = p) (leaR64Effect p 10 (.sib 2 (some 0) 0 (.d8 0x10)))
      [.gpr 2, .gpr 0] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x54, 0x02, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x4c (by kernel_decide) 2 (.sib 2 (some 0) 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x4c (by kernel_decide) 2 (.sib 2 (some 0) 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 10 (.sib 2 (some 0) 0 (.d8 0x10))).facts pre_rip)

private theorem spec_85F6 (p : BitVec 64) :
    EngineSpec p [0x85, 0xF6] (fun s => s.RIP = p) (testR32R32Effect p 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 6 6).facts pre_rip)

private theorem spec_4839D0 (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xD0] (fun s => s.RIP = p) (cmpR64R64Effect p 0 2)
      [.gpr 0, .gpr 2] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 0 2).facts pre_rip)

private theorem spec_4863D2 (p : BitVec 64) :
    EngineSpec p [0x48, 0x63, 0xD2] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 2 2)
      [.gpr 2] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x48 (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x48 (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 2 2).facts pre_rip)

private theorem spec_4839D1 (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xD1] (fun s => s.RIP = p) (cmpR64R64Effect p 1 2)
      [.gpr 1, .gpr 2] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 1 2).facts pre_rip)

private theorem spec_4C89D6 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xD6] (fun s => s.RIP = p) (movR64R64Effect p 6 10)
      [.gpr 10] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xD6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 6 10).facts pre_rip)

private theorem spec_31FF (p : BitVec 64) :
    EngineSpec p [0x31, 0xFF] (fun s => s.RIP = p) (xorR32R32Effect p 2 7 7)
      [] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 7).facts pre_rip)

private theorem spec_BA03000000 (p : BitVec 64) :
    EngineSpec p [0xBA, 0x03, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 2 0x3)
      [] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0x03, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xba (by kernel_decide) 0x3) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xba (by kernel_decide) 0x3) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 2 0x3).facts pre_rip)

private theorem spec_31D2 (p : BitVec 64) :
    EngineSpec p [0x31, 0xD2] (fun s => s.RIP = p) (xorR32R32Effect p 2 2 2)
      [] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 2).facts pre_rip)

private theorem spec_83E801 (p : BitVec 64) :
    EngineSpec p [0x83, 0xE8, 0x01] (fun s => s.RIP = p) (subR32Imm8Effect p 3 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE8, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step p 0xe8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact p 0xe8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR32Imm8Effect_footprint p 3 0 0x1).facts pre_rip)

private theorem spec_4863D3 (p : BitVec 64) :
    EngineSpec p [0x48, 0x63, 0xD3] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 2 3)
      [.gpr 3] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xD3]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x48 (by kernel_decide) 0xd3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x48 (by kernel_decide) 0xd3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 2 3).facts pre_rip)

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_B802000000 (p : BitVec 64) :
    EngineSpec p [0xB8, 0x02, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 0 0x2)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x02, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xb8 (by kernel_decide) 0x2) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xb8 (by kernel_decide) 0x2) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 0 0x2).facts pre_rip)

private theorem spec_D3E0 (p : BitVec 64) :
    EngineSpec p [0xD3, 0xE0] (fun s => s.RIP = p) (shlR32ClEffect p 2 0)
      [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xD3, 0xE0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_cl_effect_step p 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_cl_effect_exact p 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shlR32ClEffect_footprint p 2 0).facts pre_rip)

private theorem spec_83E01F (p : BitVec 64) :
    EngineSpec p [0x83, 0xE0, 0x1F] (fun s => s.RIP = p) (andR32Imm8Effect p 3 0 0x1f)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE0, 0x1F]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe0 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe0 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 0 0x1f).facts pre_rip)

private theorem spec_83E2E0 (p : BitVec 64) :
    EngineSpec p [0x83, 0xE2, 0xE0] (fun s => s.RIP = p) (andR32Imm8Effect p 3 2 0xe0)
      [.gpr 2] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE2, 0xE0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe2 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe2 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 2 0xe0).facts pre_rip)

noncomputable def o_b59_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 240) (imulR64R64Effect (π.pc code 240) 4 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13] []) (.reg (.gpr 2))) #v[2, 13]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (imulR64R64Effect (π.pc code 240) 4 2 13) (Reg.operands [.gpr 2, .gpr 13] [])) #v[2, 13]
    (.nil))

theorem instr_b59_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 59)) (place_alloc_slot.pc code 240)
      [0x49, 0x0F, 0xAF, 0xD5] (o_b59_0 place_alloc_slot)
      rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 241) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 240) (fun s => s.RIP = (place_alloc_slot.pc code 240)) (imulR64R64Effect (place_alloc_slot.pc code 240) 4 2 13)
      [.gpr 2, .gpr 13] [] [.reg 2, .flags, .rip] :=
    ((imulR64R64Effect_footprint (place_alloc_slot.pc code 240) 4 2 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x0F, 0xAF, 0xD5]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_effect_step (place_alloc_slot.pc code 240) 0x49 (by kernel_decide) 0xd5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_effect_exact (place_alloc_slot.pc code 240) 0x49 (by kernel_decide) 0xd5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 241) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b59_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 241) (movR64Imm32Effect (π.pc code 241) 0 0xfffffff0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movR64Imm32Effect (π.pc code 241) 0 0xfffffff0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b59_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 241)
      [0x48, 0xC7, 0xC0, 0xF0, 0xFF, 0xFF, 0xFF] (o_b59_1 place_alloc_slot)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 242) := by
  have f1 := (spec_48C7C0F0FFFFFF (place_alloc_slot.pc code 241)).facts
  have r1 := (spec_48C7C0F0FFFFFF (place_alloc_slot.pc code 241)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 242) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b59_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 242) (subR64R64Effect (π.pc code 242) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (subR64R64Effect (π.pc code 242) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.nil))

theorem instr_b59_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 242)
      [0x48, 0x29, 0xD0] (o_b59_2 place_alloc_slot)
      rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 243) := by
  have f2 := (spec_4829D0 (place_alloc_slot.pc code 242)).facts
  have r2 := (spec_4829D0 (place_alloc_slot.pc code 242)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 243) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b59_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 243) (andEaxImm32Effect (π.pc code 243) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (andEaxImm32Effect (π.pc code 243) 0xfff) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil))

theorem instr_b59_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 243)
      [0x25, 0xFF, 0x0F, 0x00, 0x00] (o_b59_3 place_alloc_slot)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 244) := by
  have f3 := (spec_25FF0F0000 (place_alloc_slot.pc code 243)).facts
  have r3 := (spec_25FF0F0000 (place_alloc_slot.pc code 243)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 244) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b59_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 244) (leaR64Effect (π.pc code 244) 10 (.sib 2 (some 0) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 0] []) (.reg (.gpr 10))) #v[55, 61]
    (.letOp (n := 64) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (leaR64Effect (π.pc code 244) 10 (.sib 2 (some 0) 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 61]
    (.nil))

theorem instr_b59_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 244)
      [0x4C, 0x8D, 0x54, 0x02, 0x10] (o_b59_4 place_alloc_slot)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 245) := by
  have f4 := (spec_4C8D540210 (place_alloc_slot.pc code 244)).facts
  have r4 := (spec_4C8D540210 (place_alloc_slot.pc code 244)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 245) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b59_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 245) (testR32R32Effect (π.pc code 245) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 66) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (testR32R32Effect (π.pc code 245) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.nil))

theorem instr_b59_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 245)
      [0x85, 0xF6] (o_b59_5 place_alloc_slot)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 246) := by
  have f5 := (spec_85F6 (place_alloc_slot.pc code 245)).facts
  have r5 := (spec_85F6 (place_alloc_slot.pc code 245)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 246) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b59 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 65, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 60, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))

theorem last_b59 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 246)
      [0x75, 0x3D] (t_b59 place_alloc_slot) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x3D])
    (fun _ => (jcc_rel8_effect_step (place_alloc_slot.pc code 246) 5 0x3d))
    (fun _ => (jcc_rel8_effect_exact (place_alloc_slot.pc code 246) 5 0x3d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 67) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_alloc_slot.blockAddr code 65) (fall := place_alloc_slot.blockAddr code 60) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b60_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 247) (testR8R8Effect (π.pc code 247) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 247) (fun s => s.RIP = (π.pc code 247)) (testR8R8Effect (π.pc code 247) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.nil))

theorem instr_b60_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 60)) (place_alloc_slot.pc code 247)
      [0x45, 0x84, 0xC0] (o_b60_0 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 248) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 247) (fun s => s.RIP = (place_alloc_slot.pc code 247)) (testR8R8Effect (place_alloc_slot.pc code 247) 3 8 8)
      [.gpr 8, .gpr 8] [] [.flags, .rip] :=
    ((testR8R8Effect_footprint (place_alloc_slot.pc code 247) 3 8 8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x84, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_rex_effect_step (place_alloc_slot.pc code 247) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_rex_effect_exact (place_alloc_slot.pc code 247) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 248) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b60 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 61, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b60 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 248)
      [0x74, 0x38] (t_b60 place_alloc_slot) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x38])
    (fun _ => (jcc_rel8_effect_step (place_alloc_slot.pc code 248) 4 0x38))
    (fun _ => (jcc_rel8_effect_exact (place_alloc_slot.pc code 248) 4 0x38))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_alloc_slot.blockAddr code 65) (fall := place_alloc_slot.blockAddr code 61) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b61_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 249) (movR64Imm32Effect (π.pc code 249) 0 0xffffffec) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (movR64Imm32Effect (π.pc code 249) 0 0xffffffec) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b61_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 61)) (place_alloc_slot.pc code 249)
      [0x48, 0xC7, 0xC0, 0xEC, 0xFF, 0xFF, 0xFF] (o_b61_0 place_alloc_slot)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 250) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 249) (fun s => s.RIP = (place_alloc_slot.pc code 249)) (movR64Imm32Effect (place_alloc_slot.pc code 249) 0 0xffffffec)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm32Effect_footprint (place_alloc_slot.pc code 249) 0 0xffffffec).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0xC0, 0xEC, 0xFF, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step (place_alloc_slot.pc code 249) 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffec) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact (place_alloc_slot.pc code 249) 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffec) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 250) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 250) (leaR64Effect (π.pc code 250) 2 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (leaR64Effect (π.pc code 250) 2 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b61_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 250)
      [0x49, 0x8D, 0x55, 0x10] (o_b61_1 place_alloc_slot)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 251) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 250) (fun s => s.RIP = (place_alloc_slot.pc code 250)) (leaR64Effect (place_alloc_slot.pc code 250) 2 (.base 13 (.d8 0x10)))
      [.gpr 13] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place_alloc_slot.pc code 250) 2 (.base 13 (.d8 0x10))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x55, 0x10]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_alloc_slot.pc code 250) 0x49 (by kernel_decide) 2 (.base 13 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_alloc_slot.pc code 250) 0x49 (by kernel_decide) 2 (.base 13 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 251) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 251) (subR64R64Effect (π.pc code 251) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (subR64R64Effect (π.pc code 251) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.nil))

theorem instr_b61_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 251)
      [0x48, 0x29, 0xF8] (o_b61_2 place_alloc_slot)
      rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 252) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 251) (fun s => s.RIP = (place_alloc_slot.pc code 251)) (subR64R64Effect (place_alloc_slot.pc code 251) 0 7)
      [.gpr 0, .gpr 7] [] [.reg 0, .flags, .rip] :=
    ((subR64R64Effect_footprint (place_alloc_slot.pc code 251) 0 7).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xF8]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place_alloc_slot.pc code 251) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place_alloc_slot.pc code 251) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 252) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 252) (andEaxImm32Effect (π.pc code 252) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 252) (fun s => s.RIP = (π.pc code 252)) (andEaxImm32Effect (π.pc code 252) 0xfff) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil))

theorem instr_b61_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 252)
      [0x25, 0xFF, 0x0F, 0x00, 0x00] (o_b61_3 place_alloc_slot)
      rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 253) := by
  have f3 := (spec_25FF0F0000 (place_alloc_slot.pc code 252)).facts
  have r3 := (spec_25FF0F0000 (place_alloc_slot.pc code 252)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 253) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 253) (leaR64Effect (π.pc code 253) 0 (.sib 7 (some 0) 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7, .gpr 0] []) (.reg (.gpr 0))) #v[7, 61]
    (.letOp (n := 64) (.exec (π.pc code 253) (fun s => s.RIP = (π.pc code 253)) (leaR64Effect (π.pc code 253) 0 (.sib 7 (some 0) 0 (.d8 0x14))) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 61]
    (.nil))

theorem instr_b61_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 253)
      [0x48, 0x8D, 0x44, 0x07, 0x14] (o_b61_4 place_alloc_slot)
      rmap%[(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 254) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 253) (fun s => s.RIP = (place_alloc_slot.pc code 253)) (leaR64Effect (place_alloc_slot.pc code 253) 0 (.sib 7 (some 0) 0 (.d8 0x14)))
      [.gpr 7, .gpr 0] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_alloc_slot.pc code 253) 0 (.sib 7 (some 0) 0 (.d8 0x14))).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x44, 0x07, 0x14]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_alloc_slot.pc code 253) 0x48 (by kernel_decide) 0 (.sib 7 (some 0) 0 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_alloc_slot.pc code 253) 0x48 (by kernel_decide) 0 (.sib 7 (some 0) 0 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 254) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 254) (cmpR64R64Effect (π.pc code 254) 0 2) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 2] []) (.flag .CF)) #v[63, 57]
    (.letOp (n := 66) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (cmpR64R64Effect (π.pc code 254) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[63, 57]
    (.nil))

theorem instr_b61_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 254)
      [0x48, 0x39, 0xD0] (o_b61_5 place_alloc_slot)
      rmap%[(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 255) := by
  have f5 := (spec_4839D0 (place_alloc_slot.pc code 254)).facts
  have r5 := (spec_4839D0 (place_alloc_slot.pc code 254)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 255) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b61 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.pure (condOp 2)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 64, RegMap.args [(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 62, RegMap.args [(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))

theorem last_b61 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 255)
      [0x72, 0x13] (t_b61 place_alloc_slot) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x72, 0x13])
    (fun _ => (jcc_rel8_effect_step (place_alloc_slot.pc code 255) 2 0x13))
    (fun _ => (jcc_rel8_effect_exact (place_alloc_slot.pc code 255) 2 0x13))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 67) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_alloc_slot.blockAddr code 64) (fall := place_alloc_slot.blockAddr code 62) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b62_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 256) (cmpRaxImm32Effect (π.pc code 256) 0x3fff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 256) (cmpRaxImm32Effect (π.pc code 256) 0x3fff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (cmpRaxImm32Effect (π.pc code 256) 0x3fff) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil)))

theorem instr_b62_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 62)) (place_alloc_slot.pc code 256)
      [0x48, 0x3D, 0xFF, 0x3F, 0x00, 0x00] (o_b62_0 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 257) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 256) (fun s => s.RIP = (place_alloc_slot.pc code 256)) (cmpRaxImm32Effect (place_alloc_slot.pc code 256) 0x3fff)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpRaxImm32Effect_footprint (place_alloc_slot.pc code 256) 0x3fff).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x3D, 0xFF, 0x3F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step (place_alloc_slot.pc code 256) 0x48 0x3fff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact (place_alloc_slot.pc code 256) 0x48 0x3fff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 257) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b62 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 63, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b62 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 257)
      [0x76, 0x13] (t_b62 place_alloc_slot) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x13])
    (fun _ => (jcc_rel8_effect_step (place_alloc_slot.pc code 257) 6 0x13))
    (fun _ => (jcc_rel8_effect_exact (place_alloc_slot.pc code 257) 6 0x13))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_alloc_slot.blockAddr code 65) (fall := place_alloc_slot.blockAddr code 63) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b63_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 258) (leaR32Effect (π.pc code 258) 3 2 (.sib 3 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3, .gpr 3] []) (.reg (.gpr 2))) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (leaR32Effect (π.pc code 258) 3 2 (.sib 3 (some 3) 0 .none)) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.nil))

theorem instr_b63_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 63)) (place_alloc_slot.pc code 258)
      [0x8D, 0x14, 0x1B] (o_b63_0 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 259) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 258) (fun s => s.RIP = (place_alloc_slot.pc code 258)) (leaR32Effect (place_alloc_slot.pc code 258) 3 2 (.sib 3 (some 3) 0 .none))
      [.gpr 3, .gpr 3] [] [.reg 2, .rip] :=
    ((leaR32Effect_footprint (place_alloc_slot.pc code 258) 3 2 (.sib 3 (some 3) 0 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x14, 0x1B]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_alloc_slot.pc code 258) 2 (.sib 3 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_alloc_slot.pc code 258) 2 (.sib 3 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 259) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 259) (movsxdR64R32Effect (π.pc code 259) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (movsxdR64R32Effect (π.pc code 259) 3 2 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b63_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 259)
      [0x48, 0x63, 0xD2] (o_b63_1 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 260) := by
  have f1 := (spec_4863D2 (place_alloc_slot.pc code 259)).facts
  have r1 := (spec_4863D2 (place_alloc_slot.pc code 259)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 260) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 260) (cmpR64R64Effect (π.pc code 260) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[1, 57]
    (.letOp (n := 60) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (cmpR64R64Effect (π.pc code 260) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 57]
    (.nil))

theorem instr_b63_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 260)
      [0x48, 0x39, 0xD1] (o_b63_2 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 261) := by
  have f2 := (spec_4839D1 (place_alloc_slot.pc code 260)).facts
  have r2 := (spec_4839D1 (place_alloc_slot.pc code 260)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 261) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b63 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b63 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 261)
      [0x73, 0x08] (t_b63 place_alloc_slot) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0x08])
    (fun _ => (jcc_rel8_effect_step (place_alloc_slot.pc code 261) 3 0x8))
    (fun _ => (jcc_rel8_effect_exact (place_alloc_slot.pc code 261) 3 0x8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_alloc_slot.blockAddr code 65) (fall := place_alloc_slot.blockAddr code 64) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b64_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 262) (movR64R64Effect (π.pc code 262) 10 0) (EffectPart.reads (.reg (.gpr 10)) [.gpr 0] []) (.reg (.gpr 10))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64R64Effect (π.pc code 262) 10 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b64_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 64)) (place_alloc_slot.pc code 262)
      [0x49, 0x89, 0xC2] (o_b64_0 place_alloc_slot)
      rmap%[(0, 0), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 263) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 262) (fun s => s.RIP = (place_alloc_slot.pc code 262)) (movR64R64Effect (place_alloc_slot.pc code 262) 10 0)
      [.gpr 0] [] [.reg 10, .rip] :=
    ((movR64R64Effect_footprint (place_alloc_slot.pc code 262) 10 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC2]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_alloc_slot.pc code 262) 0x49 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_alloc_slot.pc code 262) 0x49 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 263) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b64 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 263) (movR32Imm32Effect (π.pc code 263) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (movR32Imm32Effect (π.pc code 263) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 65, RegMap.args [(0, 0), (3, 57), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b64 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 0), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 263)
      [0xBB, 0x01, 0x00, 0x00, 0x00] (t_b64 place_alloc_slot) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 263) (fun s => s.RIP = (place_alloc_slot.pc code 263)) (movR32Imm32Effect (place_alloc_slot.pc code 263) 5 3 0x1)
      [] [] [.reg 3, .rip] :=
    ((movR32Imm32Effect_footprint (place_alloc_slot.pc code 263) 5 3 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBB, 0x01, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_alloc_slot.pc code 263) 0xbb (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_alloc_slot.pc code 263) 0xbb (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 57), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_alloc_slot.pc code 264)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b65_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 264) (movR64R64Effect (π.pc code 264) 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10] []) (.reg (.gpr 6))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (movR64R64Effect (π.pc code 264) 6 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b65_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 65)) (place_alloc_slot.pc code 264)
      [0x4C, 0x89, 0xD6] (o_b65_0 place_alloc_slot)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 265) := by
  have f0 := (spec_4C89D6 (place_alloc_slot.pc code 264)).facts
  have r0 := (spec_4C89D6 (place_alloc_slot.pc code 264)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 265) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 265) (xorR32R32Effect (π.pc code 265) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 265) (fun s => s.RIP = (π.pc code 265)) (xorR32R32Effect (π.pc code 265) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b65_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 265)
      [0x45, 0x31, 0xC9] (o_b65_1 place_alloc_slot)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 266) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 265) (fun s => s.RIP = (place_alloc_slot.pc code 265)) (xorR32R32Effect (place_alloc_slot.pc code 265) 3 9 9)
      [] [] [.reg 9, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place_alloc_slot.pc code 265) 3 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) f1
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place_alloc_slot.pc code 265) 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place_alloc_slot.pc code 265) 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 266) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 266) (xorR32R32Effect (π.pc code 266) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (xorR32R32Effect (π.pc code 266) 2 7 7) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b65_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 266)
      [0x31, 0xFF] (o_b65_2 place_alloc_slot)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 267) := by
  have f2 := (spec_31FF (place_alloc_slot.pc code 266)).facts
  have r2 := (spec_31FF (place_alloc_slot.pc code 266)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 267) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 267) (movR32Imm32Effect (π.pc code 267) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (movR32Imm32Effect (π.pc code 267) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b65_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 267)
      [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF] (o_b65_3 place_alloc_slot)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 268) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 267) (fun s => s.RIP = (place_alloc_slot.pc code 267)) (movR32Imm32Effect (place_alloc_slot.pc code 267) 6 8 0xffffffff)
      [] [] [.reg 8, .rip] :=
    ((movR32Imm32Effect_footprint (place_alloc_slot.pc code 267) 6 8 0xffffffff).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place_alloc_slot.pc code 267) 0x41 0xb8 (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place_alloc_slot.pc code 267) 0x41 0xb8 (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 268) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 268) (movR32Imm32Effect (π.pc code 268) 5 1 0x22) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 268) (fun s => s.RIP = (π.pc code 268)) (movR32Imm32Effect (π.pc code 268) 5 1 0x22) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b65_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 268)
      [0xB9, 0x22, 0x00, 0x00, 0x00] (o_b65_4 place_alloc_slot)
      rmap%[(0, 0), (1, 63), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 269) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 268) (fun s => s.RIP = (place_alloc_slot.pc code 268)) (movR32Imm32Effect (place_alloc_slot.pc code 268) 5 1 0x22)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place_alloc_slot.pc code 268) 5 1 0x22).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x22, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_alloc_slot.pc code 268) 0xb9 (by kernel_decide) 0x22) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_alloc_slot.pc code 268) 0xb9 (by kernel_decide) 0x22) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 63), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 269) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 269) (movR32Imm32Effect (π.pc code 269) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 269) (fun s => s.RIP = (π.pc code 269)) (movR32Imm32Effect (π.pc code 269) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b65_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 269)
      [0xBA, 0x03, 0x00, 0x00, 0x00] (o_b65_5 place_alloc_slot)
      rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 270) := by
  have f5 := (spec_BA03000000 (place_alloc_slot.pc code 269)).facts
  have r5 := (spec_BA03000000 (place_alloc_slot.pc code 269)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 270) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 270) (ForAllInputs (DataStorePre (π.pc code 270) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 270) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 270) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.nil)

theorem instr_b65_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 270)
      [0x4C, 0x89, 0x54, 0x24, 0x10] (o_b65_6 place_alloc_slot)
      rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 271) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 270) (ForAllInputs (DataStorePre (place_alloc_slot.pc code 270) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_alloc_slot.pc code 270) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_alloc_slot.pc code 270) 10 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_alloc_slot.pc code 270) 10 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x54, 0x24, 0x10]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_alloc_slot.pc code 270) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_alloc_slot.pc code 270) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 271) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b65 (π : Placement) : Body LinuxUser.KernelData 68 :=
  .letOp (n := 68) (.out (π.pc code 271) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 272)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 271) (ForAllInputs (DataPushPre (π.pc code 271))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 272)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 272⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 68), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 66, kept := #v[], arity := rfl, guard := some (Fin.last 70) }))))

theorem last_b65 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 271)
      [0xE8, 0xD8, 0x11, 0x00, 0x00] (t_b65 place_alloc_slot) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 271) (ForAllInputs (DataPushPre (place_alloc_slot.pc code 271))) (callEffect (fun _ => (place_alloc_slot.sym "__mmap")) (place_alloc_slot.pc code 272))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_alloc_slot.pc code 271) (place_alloc_slot.sym "__mmap") (place_alloc_slot.pc code 272)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xD8, 0x11, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_alloc_slot.pc code 271) 0x11d8 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_alloc_slot.pc code 271) 0x11d8 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 68) (InstrLastInside.out (n := 68) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 68), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.sym "__mmap") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 70) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b66_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 272) (movR64M64Effect (π.pc code 272) 10 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 272) (ForAllInputs (DataLoadPre (π.pc code 272) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 272) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 272) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b66_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 66)) (place_alloc_slot.pc code 272)
      [0x4C, 0x8B, 0x54, 0x24, 0x10] (o_b66_0 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 273) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 272) (ForAllInputs (DataLoadPre (place_alloc_slot.pc code 272) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_alloc_slot.pc code 272) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_alloc_slot.pc code 272) 10 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 10, .rip] :=
    ((movR64M64Effect_footprint (place_alloc_slot.pc code 272) 10 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x54, 0x24, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_alloc_slot.pc code 272) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_alloc_slot.pc code 272) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 273) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b66_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 273) (cmpR64Imm8Effect (π.pc code 273) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (cmpR64Imm8Effect (π.pc code 273) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b66_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 273)
      [0x48, 0x83, 0xF8, 0xFF] (o_b66_1 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 274) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 273) (fun s => s.RIP = (place_alloc_slot.pc code 273)) (cmpR64Imm8Effect (place_alloc_slot.pc code 273) 0 0xff)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place_alloc_slot.pc code 273) 0 0xff).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place_alloc_slot.pc code 273) 0x48 0xf8 0xff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place_alloc_slot.pc code 273) 0x48 0xf8 0xff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 274) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b66_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 274) (movR64R64Effect (π.pc code 274) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (movR64R64Effect (π.pc code 274) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b66_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 274)
      [0x48, 0x89, 0xC6] (o_b66_2 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 275) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 274) (fun s => s.RIP = (place_alloc_slot.pc code 274)) (movR64R64Effect (place_alloc_slot.pc code 274) 6 0)
      [.gpr 0] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place_alloc_slot.pc code 274) 6 0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC6]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_alloc_slot.pc code 274) 0x48 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_alloc_slot.pc code 274) 0x48 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 275) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b66 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 96, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b66 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 275)
      [0x0F, 0x84, 0xD0, 0x01, 0x00, 0x00] (t_b66 place_alloc_slot) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xD0, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_alloc_slot.pc code 275) 4 0x1d0))
    (fun _ => (jcc_rel32_effect_exact (place_alloc_slot.pc code 275) 4 0x1d0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_alloc_slot.blockAddr code 96) (fall := place_alloc_slot.blockAddr code 67) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b67_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 276) (movR64M64Effect (π.pc code 276) 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 276) (ForAllInputs (DataLoadPre (π.pc code 276) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 276) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 276) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b67_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 67)) (place_alloc_slot.pc code 276)
      [0x48, 0x8B, 0x45, 0x20] (o_b67_0 place_alloc_slot)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 277) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 276) (ForAllInputs (DataLoadPre (place_alloc_slot.pc code 276) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place_alloc_slot.pc code 276) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_alloc_slot.pc code 276) 0 (.base 5 (.d8 0x20)))
      [.gpr 5] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place_alloc_slot.pc code 276) 0 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x45, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_alloc_slot.pc code 276) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_alloc_slot.pc code 276) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 277) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 277) (andR64Imm32Effect (π.pc code 277) 10 0xfffff000) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (andR64Imm32Effect (π.pc code 277) 10 0xfffff000) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b67_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 277)
      [0x49, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF] (o_b67_1 place_alloc_slot)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 278) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 277) (fun s => s.RIP = (place_alloc_slot.pc code 277)) (andR64Imm32Effect (place_alloc_slot.pc code 277) 10 0xfffff000)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    ((andR64Imm32Effect_footprint (place_alloc_slot.pc code 277) 10 0xfffff000).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm32_effect_step (place_alloc_slot.pc code 277) 0x49 0xe2 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm32_effect_exact (place_alloc_slot.pc code 277) 0x49 0xe2 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 278) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 278) (xorR32R32Effect (π.pc code 278) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (xorR32R32Effect (π.pc code 278) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b67_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 278)
      [0x31, 0xD2] (o_b67_2 place_alloc_slot)
      rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 279) := by
  have f2 := (spec_31D2 (place_alloc_slot.pc code 278)).facts
  have r2 := (spec_31D2 (place_alloc_slot.pc code 278)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 279) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 279) (leaR32Effect (π.pc code 279) 4 8 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (leaR32Effect (π.pc code 279) 4 8 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b67_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 279)
      [0x44, 0x8D, 0x43, 0xFF] (o_b67_3 place_alloc_slot)
      rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 280) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 279) (fun s => s.RIP = (place_alloc_slot.pc code 279)) (leaR32Effect (place_alloc_slot.pc code 279) 4 8 (.base 3 (.d8 0xff)))
      [.gpr 3] [] [.reg 8, .rip] :=
    ((leaR32Effect_footprint (place_alloc_slot.pc code 279) 4 8 (.base 3 (.d8 0xff))).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x43, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_alloc_slot.pc code 279) 0x44 (by kernel_decide) 0 (.base 3 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_alloc_slot.pc code 279) 0x44 (by kernel_decide) 0 (.base 3 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 280) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 280) (andEaxImm32Effect (π.pc code 280) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (andEaxImm32Effect (π.pc code 280) 0xfff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b67_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 280)
      [0x25, 0xFF, 0x0F, 0x00, 0x00] (o_b67_4 place_alloc_slot)
      rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 281) := by
  have f4 := (spec_25FF0F0000 (place_alloc_slot.pc code 280)).facts
  have r4 := (spec_25FF0F0000 (place_alloc_slot.pc code 280)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 281) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 281) (orR64R64Effect (π.pc code 281) 10 0) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 0] []) (.reg (.gpr 10))) #v[57, 63]
    (.letOp (n := 66) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (orR64R64Effect (π.pc code 281) 10 0) (Reg.operands [.gpr 10, .gpr 0] [])) #v[57, 63]
    (.nil))

theorem instr_b67_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 281)
      [0x49, 0x09, 0xC2] (o_b67_5 place_alloc_slot)
      rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 282) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 281) (fun s => s.RIP = (place_alloc_slot.pc code 281)) (orR64R64Effect (place_alloc_slot.pc code 281) 10 0)
      [.gpr 10, .gpr 0] [] [.reg 10, .flags, .rip] :=
    ((orR64R64Effect_footprint (place_alloc_slot.pc code 281) 10 0).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x09, 0xC2]) f5
    (fun tsc pf => (StepEffectAt.of_model (or_r64_r64_effect_step (place_alloc_slot.pc code 281) 0x49 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r64_r64_effect_exact (place_alloc_slot.pc code 281) 0x49 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 282) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 282) (movR32Imm32Effect (π.pc code 282) 5 0 0xff0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 282) (fun s => s.RIP = (π.pc code 282)) (movR32Imm32Effect (π.pc code 282) 5 0 0xff0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b67_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 282)
      [0xB8, 0xF0, 0x0F, 0x00, 0x00] (o_b67_6 place_alloc_slot)
      rmap%[(0, 67), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 283) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 282) (fun s => s.RIP = (place_alloc_slot.pc code 282)) (movR32Imm32Effect (place_alloc_slot.pc code 282) 5 0 0xff0)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place_alloc_slot.pc code 282) 5 0 0xff0).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0xF0, 0x0F, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_alloc_slot.pc code 282) 0xb8 (by kernel_decide) 0xff0) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_alloc_slot.pc code 282) 0xb8 (by kernel_decide) 0xff0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 67), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 283) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 283) (divR64Effect (π.pc code 283) 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[13, 59, 67]
    (.letOp (n := 70) (.exec (π.pc code 283) (DivPre (fun s => s.RIP = (π.pc code 283)) (fun s => DivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s) ((Operand.reg 13 : Operand 64).read s))) (divR64Effect (π.pc code 283) 13) (Reg.operands [.gpr 13, .gpr 2, .gpr 0] [])) #v[13, 59, 67]
    (.nil))

theorem instr_b67_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 67), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 283)
      [0x49, 0xF7, 0xF5] (o_b67_7 place_alloc_slot)
      rmap%[(0, 69), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 284) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 283) (DivPre (fun s => s.RIP = (place_alloc_slot.pc code 283)) (fun s => DivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s) ((Operand.reg 13 : Operand 64).read s))) (divR64Effect (place_alloc_slot.pc code 283) 13)
      [.gpr 13, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] :=
    ((divR64Effect_footprint (place_alloc_slot.pc code 283) 13).facts (DivPre.of_stateOf pre_rip (by lift_reads)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xF7, 0xF5]) f7
    (fun tsc pf => (StepEffectAt.of_model (div_r64_effect_step (place_alloc_slot.pc code 283) 0x49 0xf5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (div_r64_effect_exact (place_alloc_slot.pc code 283) 0x49 0xf5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 69), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 284) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b67 (π : Placement) : Body LinuxUser.KernelData 71 :=
  .letOp (n := 71) (.exec (π.pc code 284) (ForAllInputs (DataStorePre (π.pc code 284) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 284) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 284) 10 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 10, .gpr 5] [])) #v[65, 5]
    (.terminate (.br ⟨.local 68, RegMap.args [(0, 69), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))

theorem last_b67 (cm blockCode : CodeMap) :
    InstrLast (n := 71) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 69), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 284)
      [0x4C, 0x89, 0x55, 0x20] (t_b67 place_alloc_slot) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 284) (ForAllInputs (DataStorePre (place_alloc_slot.pc code 284) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place_alloc_slot.pc code 284) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_alloc_slot.pc code 284) 10 (.base 5 (.d8 0x20)))
      [.gpr 10, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_alloc_slot.pc code 284) 10 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x55, 0x20]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_alloc_slot.pc code 284) 0x4c (by kernel_decide) 2 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_alloc_slot.pc code 284) 0x4c (by kernel_decide) 2 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 71) (InstrLastInside.exec (n := 71) (ρ' := rmap%[(0, 69), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_alloc_slot.pc code 285)) f8 r8 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 72) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b68_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 285) (ForAllInputs (DataRmwPre (π.pc code 285) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 285) + BitVec.ofNat 64 7)) 4)) (addMImm8Effect (π.pc code 285) 7 32 (.rip (π.rel32 code 7)) 0x1) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b68_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 68)) (place_alloc_slot.pc code 285)
      [0x83, 0x05, 0x9E, 0x02, 0x01, 0x00, 0x01] (o_b68_0 place_alloc_slot)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 286) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 285) (ForAllInputs (DataRmwPre (place_alloc_slot.pc code 285) (fun s => AddrMode.addr (.rip (place_alloc_slot.rel32 code 7)) s ((place_alloc_slot.pc code 285) + BitVec.ofNat 64 7)) 4)) (addMImm8Effect (place_alloc_slot.pc code 285) 7 32 (.rip (place_alloc_slot.rel32 code 7)) 0x1)
      [] [] [.flags, .rip] :=
    ((addMImm8Effect32_footprint (place_alloc_slot.pc code 285) 7 (.rip (place_alloc_slot.rel32 code 7)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x05, 0x9E, 0x02, 0x01, 0x00, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_m32_imm8_effect_step_data (place_alloc_slot.pc code 285) (.rip (place_alloc_slot.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_m32_imm8_effect_exact_data (place_alloc_slot.pc code 285) (.rip (place_alloc_slot.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 286) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b68_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 286) (subR32Imm8Effect (π.pc code 286) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (subR32Imm8Effect (π.pc code 286) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b68_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 286)
      [0x83, 0xE8, 0x01] (o_b68_1 place_alloc_slot)
      rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 287) := by
  have f1 := (spec_83E801 (place_alloc_slot.pc code 286)).facts
  have r1 := (spec_83E801 (place_alloc_slot.pc code 286)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 287) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b68_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 287) (cmpR32R32Effect (π.pc code 287) 2 0 3) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 3] []) (.flag .SF)) #v[56, 3]
    (.letOp (n := 59) (.out (π.pc code 287) (cmpR32R32Effect (π.pc code 287) 2 0 3) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 3] []) (.flag .OF)) #v[56, 3]
    (.letOp (n := 60) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (cmpR32R32Effect (π.pc code 287) 2 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.nil)))

theorem instr_b68_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 287)
      [0x39, 0xD8] (o_b68_2 place_alloc_slot)
      rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 288) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 287) (fun s => s.RIP = (place_alloc_slot.pc code 287)) (cmpR32R32Effect (place_alloc_slot.pc code 287) 2 0 3)
      [.gpr 0, .gpr 3] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_alloc_slot.pc code 287) 2 0 3).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xD8]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place_alloc_slot.pc code 287) 0xd8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place_alloc_slot.pc code 287) 0xd8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 288) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b68_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 288) (atFlags (condHolds 13) (cmovR32R32Effect (π.pc code 288) 4 0 8)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 0))) #v[56, 8, 58, 59]
    (.letOp (n := 62) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (atFlags (condHolds 13) (cmovR32R32Effect (π.pc code 288) 4 0 8)) (Reg.operands [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[56, 8, 58, 59]
    (.nil))

theorem instr_b68_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 288)
      [0x41, 0x0F, 0x4D, 0xC0] (o_b68_3 place_alloc_slot)
      rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 289) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 288) (fun s => s.RIP = (place_alloc_slot.pc code 288)) (atFlags (condHolds 13) (cmovR32R32Effect (place_alloc_slot.pc code 288) 4 0 8))
      [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF] [.reg 0, .rip] :=
    ((cmovR32R32Effect_footprint (place_alloc_slot.pc code 288) 4 0 8 13).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x4D, 0xC0]) f3
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step (place_alloc_slot.pc code 288) 13 0x41 (by kernel_decide) 0xc0 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact (place_alloc_slot.pc code 288) 13 0x41 (by kernel_decide) 0xc0 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 289) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b68_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 289) (xorR32R32Effect (π.pc code 289) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (xorR32R32Effect (π.pc code 289) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b68_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 289)
      [0x31, 0xD2] (o_b68_4 place_alloc_slot)
      rmap%[(0, 61), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 290) := by
  have f4 := (spec_31D2 (place_alloc_slot.pc code 289)).facts
  have r4 := (spec_31D2 (place_alloc_slot.pc code 289)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 290) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b68_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 290) (movR32R32Effect (π.pc code 290) 2 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 290) (fun s => s.RIP = (π.pc code 290)) (movR32R32Effect (π.pc code 290) 2 7 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b68_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 290)
      [0x89, 0xD7] (o_b68_5 place_alloc_slot)
      rmap%[(0, 61), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 291) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 290) (fun s => s.RIP = (place_alloc_slot.pc code 290)) (movR32R32Effect (place_alloc_slot.pc code 290) 2 7 2)
      [.gpr 2] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place_alloc_slot.pc code 290) 2 7 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD7]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_alloc_slot.pc code 290) 0xd7 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_alloc_slot.pc code 290) 0xd7 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 61), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 291) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b68_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 291) (movsxdR64R32Effect (π.pc code 291) 3 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 68) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (movsxdR64R32Effect (π.pc code 291) 3 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b68_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 61), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 291)
      [0x48, 0x63, 0xD3] (o_b68_6 place_alloc_slot)
      rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 292) := by
  have f6 := (spec_4863D3 (place_alloc_slot.pc code 291)).facts
  have r6 := (spec_4863D3 (place_alloc_slot.pc code 291)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 292) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b68_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 292) (testR32R32Effect (π.pc code 292) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[61, 61]
    (.letOp (n := 70) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (testR32R32Effect (π.pc code 292) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[61, 61]
    (.nil))

theorem instr_b68_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 292)
      [0x85, 0xC0] (o_b68_7 place_alloc_slot)
      rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 293) := by
  have f7 := (spec_85C0 (place_alloc_slot.pc code 292)).facts
  have r7 := (spec_85C0 (place_alloc_slot.pc code 292)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 293) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b68 (π : Placement) : Body LinuxUser.KernelData 71 :=
  .letOp (n := 71) (.out (π.pc code 293) (atFlags (condHolds 9) (cmovR32R32Effect (π.pc code 293) 3 7 0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 7))) #v[65, 61, 69]
    (.letOp (n := 72) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (atFlags (condHolds 9) (cmovR32R32Effect (π.pc code 293) 3 7 0)) (Reg.operands [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[65, 61, 69]
    (.terminate (.br ⟨.local 69, RegMap.args [(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 71), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))

theorem last_b68 (cm blockCode : CodeMap) :
    InstrLast (n := 71) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 293)
      [0x0F, 0x49, 0xF8] (t_b68 place_alloc_slot) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 293) (fun s => s.RIP = (place_alloc_slot.pc code 293)) (atFlags (condHolds 9) (cmovR32R32Effect (place_alloc_slot.pc code 293) 3 7 0))
      [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF] [.reg 7, .rip] :=
    ((cmovR32R32Effect_footprint (place_alloc_slot.pc code 293) 3 7 0 9).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x49, 0xF8]) f8
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step (place_alloc_slot.pc code 293) 9 0xf8 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact (place_alloc_slot.pc code 293) 9 0xf8 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 71) (InstrLastInside.out (n := 71) f8 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 72) (ρ' := rmap%[(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 71), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_alloc_slot.pc code 294)) f8 r8 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 73) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b69_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 294) (movR32Imm32Effect (π.pc code 294) 5 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR32Imm32Effect (π.pc code 294) 5 0 0x2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b69_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 69)) (place_alloc_slot.pc code 294)
      [0xB8, 0x02, 0x00, 0x00, 0x00] (o_b69_0 place_alloc_slot)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 295) := by
  have f0 := (spec_B802000000 (place_alloc_slot.pc code 294)).facts
  have r0 := (spec_B802000000 (place_alloc_slot.pc code 294)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 295) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 295) (ForAllInputs (DataRmwPre (π.pc code 295) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d32 0x1d0)) s ((π.pc code 295) + BitVec.ofNat 64 8)) 8)) (addMREffect (π.pc code 295) 8 64 2 (.sib 15 (some 14) 3 (.d32 0x1d0))) (Reg.operands [.gpr 2, .gpr 15, .gpr 14] [])) #v[2, 15, 14]
    (.nil)

theorem instr_b69_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 295)
      [0x4B, 0x01, 0x94, 0xF7, 0xD0, 0x01, 0x00, 0x00] (o_b69_1 place_alloc_slot)
      rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 296) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 295) (ForAllInputs (DataRmwPre (place_alloc_slot.pc code 295) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d32 0x1d0)) s ((place_alloc_slot.pc code 295) + BitVec.ofNat 64 8)) 8)) (addMREffect (place_alloc_slot.pc code 295) 8 64 2 (.sib 15 (some 14) 3 (.d32 0x1d0)))
      [.gpr 2, .gpr 15, .gpr 14] [] [.flags, .rip] :=
    ((addMREffect64_footprint (place_alloc_slot.pc code 295) 8 2 (.sib 15 (some 14) 3 (.d32 0x1d0))).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4B, 0x01, 0x94, 0xF7, 0xD0, 0x01, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_m64_r64_effect_step_data (place_alloc_slot.pc code 295) 0x4b (by kernel_decide) 2 (.sib 15 (some 14) 3 (.d32 0x1d0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_m64_r64_effect_exact_data (place_alloc_slot.pc code 295) 0x4b (by kernel_decide) 2 (.sib 15 (some 14) 3 (.d32 0x1d0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 296) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b69_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 296) (movR32R32Effect (π.pc code 296) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 296) (fun s => s.RIP = (π.pc code 296)) (movR32R32Effect (π.pc code 296) 2 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b69_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 296)
      [0x89, 0xF9] (o_b69_2 place_alloc_slot)
      rmap%[(0, 55), (1, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 297) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 296) (fun s => s.RIP = (place_alloc_slot.pc code 296)) (movR32R32Effect (place_alloc_slot.pc code 296) 2 1 7)
      [.gpr 7] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place_alloc_slot.pc code 296) 2 1 7).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF9]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_alloc_slot.pc code 296) 0xf9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_alloc_slot.pc code 296) 0xf9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 297) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 297) (movR32R32Effect (π.pc code 297) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (movR32R32Effect (π.pc code 297) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b69_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 297)
      [0x89, 0xC2] (o_b69_3 place_alloc_slot)
      rmap%[(0, 55), (1, 58), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 298) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 297) (fun s => s.RIP = (place_alloc_slot.pc code 297)) (movR32R32Effect (place_alloc_slot.pc code 297) 2 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_alloc_slot.pc code 297) 2 2 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC2]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_alloc_slot.pc code 297) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_alloc_slot.pc code 297) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 58), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 298) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 298) (ForAllInputs (DataStorePre (π.pc code 298) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 298) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 298) 6 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 5] [])) #v[6, 5]
    (.nil)

theorem instr_b69_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 58), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 298)
      [0x48, 0x89, 0x75, 0x10] (o_b69_4 place_alloc_slot)
      rmap%[(0, 55), (1, 58), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 299) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 298) (ForAllInputs (DataStorePre (place_alloc_slot.pc code 298) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((place_alloc_slot.pc code 298) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_alloc_slot.pc code 298) 6 (.base 5 (.d8 0x10)))
      [.gpr 6, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_alloc_slot.pc code 298) 6 (.base 5 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x75, 0x10]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_alloc_slot.pc code 298) 0x48 (by kernel_decide) 6 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_alloc_slot.pc code 298) 0x48 (by kernel_decide) 6 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 58), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 299) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b69_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 299) (subR32Imm8Effect (π.pc code 299) 3 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (subR32Imm8Effect (π.pc code 299) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b69_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 58), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 299)
      [0x83, 0xEB, 0x01] (o_b69_5 place_alloc_slot)
      rmap%[(0, 55), (1, 58), (2, 60), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 300) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 299) (fun s => s.RIP = (place_alloc_slot.pc code 299)) (subR32Imm8Effect (place_alloc_slot.pc code 299) 3 3 0x1)
      [.gpr 3] [] [.reg 3, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_alloc_slot.pc code 299) 3 3 0x1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xEB, 0x01]) f5
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place_alloc_slot.pc code 299) 0xeb 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place_alloc_slot.pc code 299) 0xeb 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 58), (2, 60), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 300) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 300) (andR32Imm8Effect (π.pc code 300) 4 12 0x3f) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 66) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (andR32Imm8Effect (π.pc code 300) 4 12 0x3f) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b69_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (1, 58), (2, 60), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 300)
      [0x41, 0x83, 0xE4, 0x3F] (o_b69_6 place_alloc_slot)
      rmap%[(0, 55), (1, 58), (2, 60), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 301) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 300) (fun s => s.RIP = (place_alloc_slot.pc code 300)) (andR32Imm8Effect (place_alloc_slot.pc code 300) 4 12 0x3f)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_alloc_slot.pc code 300) 4 12 0x3f).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xE4, 0x3F]) f6
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step (place_alloc_slot.pc code 300) 0x41 0xe4 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact (place_alloc_slot.pc code 300) 0x41 0xe4 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (1, 58), (2, 60), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 301) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 301) (shlR32ClEffect (π.pc code 301) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[60, 58]
    (.letOp (n := 68) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (shlR32ClEffect (π.pc code 301) 2 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[60, 58]
    (.nil))

theorem instr_b69_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 55), (1, 58), (2, 60), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 301)
      [0xD3, 0xE2] (o_b69_7 place_alloc_slot)
      rmap%[(0, 55), (1, 58), (2, 67), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 302) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 301) (fun s => s.RIP = (place_alloc_slot.pc code 301)) (shlR32ClEffect (place_alloc_slot.pc code 301) 2 2)
      [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shlR32ClEffect_footprint (place_alloc_slot.pc code 301) 2 2).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xD3, 0xE2]) f7
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_cl_effect_step (place_alloc_slot.pc code 301) 0xe2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_cl_effect_exact (place_alloc_slot.pc code 301) 0xe2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f7 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 55), (1, 58), (2, 67), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 302) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 302) (movR32R32Effect (π.pc code 302) 3 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[8]
    (.letOp (n := 70) (.exec (π.pc code 302) (fun s => s.RIP = (π.pc code 302)) (movR32R32Effect (π.pc code 302) 3 1 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b69_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 55), (1, 58), (2, 67), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 302)
      [0x44, 0x89, 0xC1] (o_b69_8 place_alloc_slot)
      rmap%[(0, 55), (1, 69), (2, 67), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 303) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 302) (fun s => s.RIP = (place_alloc_slot.pc code 302)) (movR32R32Effect (place_alloc_slot.pc code 302) 3 1 8)
      [.gpr 8] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place_alloc_slot.pc code 302) 3 1 8).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xC1]) f8
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_alloc_slot.pc code 302) 0x44 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_alloc_slot.pc code 302) 0x44 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 55), (1, 69), (2, 67), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 303) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 303) (andR32Imm8Effect (π.pc code 303) 3 3 0x1f) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[63]
    (.letOp (n := 72) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (andR32Imm8Effect (π.pc code 303) 3 3 0x1f) (Reg.operands [.gpr 3] [])) #v[63]
    (.nil))

theorem instr_b69_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 55), (1, 69), (2, 67), (3, 63), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 303)
      [0x83, 0xE3, 0x1F] (o_b69_9 place_alloc_slot)
      rmap%[(0, 55), (1, 69), (2, 67), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 304) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 303) (fun s => s.RIP = (place_alloc_slot.pc code 303)) (andR32Imm8Effect (place_alloc_slot.pc code 303) 3 3 0x1f)
      [.gpr 3] [] [.reg 3, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_alloc_slot.pc code 303) 3 3 0x1f).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE3, 0x1F]) f9
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place_alloc_slot.pc code 303) 0xe3 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place_alloc_slot.pc code 303) 0xe3 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f9 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 55), (1, 69), (2, 67), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 304) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 304) (shlR32Effect (π.pc code 304) 4 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[65]
    (.letOp (n := 74) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (shlR32Effect (π.pc code 304) 4 12 6) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.nil))

theorem instr_b69_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 55), (1, 69), (2, 67), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 304)
      [0x41, 0xC1, 0xE4, 0x06] (o_b69_10 place_alloc_slot)
      rmap%[(0, 55), (1, 69), (2, 67), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 305) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 304) (fun s => s.RIP = (place_alloc_slot.pc code 304)) (shlR32Effect (place_alloc_slot.pc code 304) 4 12 6)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    ((shlR32Effect_footprint (place_alloc_slot.pc code 304) 4 12 6).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE4, 0x06]) f10
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step (place_alloc_slot.pc code 304) 0x41 0xe4 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact (place_alloc_slot.pc code 304) 0x41 0xe4 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f10 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 55), (1, 69), (2, 67), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 305) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b69_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 305) (subR32Imm8Effect (π.pc code 305) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 76) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (subR32Imm8Effect (π.pc code 305) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[67]
    (.nil))

theorem instr_b69_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 55), (1, 69), (2, 67), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 305)
      [0x83, 0xEA, 0x01] (o_b69_11 place_alloc_slot)
      rmap%[(0, 55), (1, 69), (2, 75), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 306) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 305) (fun s => s.RIP = (place_alloc_slot.pc code 305)) (subR32Imm8Effect (place_alloc_slot.pc code 305) 3 2 0x1)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_alloc_slot.pc code 305) 3 2 0x1).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xEA, 0x01]) f11
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place_alloc_slot.pc code 305) 0xea 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place_alloc_slot.pc code 305) 0xea 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f11 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 55), (1, 69), (2, 75), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 306) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b69 (π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.out (π.pc code 306) (shlR32ClEffect (π.pc code 306) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55, 69]
    (.letOp (n := 78) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (shlR32ClEffect (π.pc code 306) 2 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 69]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 77), (1, 69), (2, 75), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))

theorem last_b69 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 55), (1, 69), (2, 75), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 306)
      [0xD3, 0xE0] (t_b69 place_alloc_slot) := by
  have f12 := (spec_D3E0 (place_alloc_slot.pc code 306)).facts
  have r12 := (spec_D3E0 (place_alloc_slot.pc code 306)).run cm blockCode
  refine InstrLast.ofInside (n := 77) (InstrLastInside.out (n := 77) f12 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 78) (ρ' := rmap%[(0, 77), (1, 69), (2, 75), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_alloc_slot.pc code 307)) f12 r12 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 79) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b70_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 307) (orR32Imm8Effect (π.pc code 307) 3 3 0x20) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (orR32Imm8Effect (π.pc code 307) 3 3 0x20) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b70_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 70)) (place_alloc_slot.pc code 307)
      [0x83, 0xCB, 0x20] (o_b70_0 place_alloc_slot)
      rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 308) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 307) (fun s => s.RIP = (place_alloc_slot.pc code 307)) (orR32Imm8Effect (place_alloc_slot.pc code 307) 3 3 0x20)
      [.gpr 3] [] [.reg 3, .flags, .rip] :=
    ((orR32Imm8Effect_footprint (place_alloc_slot.pc code 307) 3 3 0x20).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xCB, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_model (or_r32_imm8_effect_step (place_alloc_slot.pc code 307) 0xcb 0x20 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_imm8_effect_exact (place_alloc_slot.pc code 307) 0xcb 0x20 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 308) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 308) (ForAllInputs (DataStorePre (π.pc code 308) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 308) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 308) 2 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 2, .gpr 5] [])) #v[2, 5]
    (.nil)

theorem instr_b70_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 308)
      [0x89, 0x55, 0x18] (o_b70_1 place_alloc_slot)
      rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 309) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 308) (ForAllInputs (DataStorePre (place_alloc_slot.pc code 308) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((place_alloc_slot.pc code 308) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (place_alloc_slot.pc code 308) 2 (.base 5 (.d8 0x18)))
      [.gpr 2, .gpr 5] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_alloc_slot.pc code 308) 2 (.base 5 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x55, 0x18]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_alloc_slot.pc code 308) 2 (.base 5 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_alloc_slot.pc code 308) 2 (.base 5 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 309) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b70_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 309) (movR32M32LowEffect (π.pc code 309) 2 (.base 5 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 309) (ForAllInputs (DataLoadPre (π.pc code 309) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 309) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 309) 2 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b70_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 309)
      [0x8B, 0x55, 0x18] (o_b70_2 place_alloc_slot)
      rmap%[(0, 0), (2, 58), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 310) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 309) (ForAllInputs (DataLoadPre (place_alloc_slot.pc code 309) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((place_alloc_slot.pc code 309) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_alloc_slot.pc code 309) 2 (.base 5 (.d8 0x18)))
      [.gpr 5] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place_alloc_slot.pc code 309) 2 (.base 5 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x55, 0x18]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_alloc_slot.pc code 309) 2 (.base 5 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_alloc_slot.pc code 309) 2 (.base 5 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (2, 58), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 310) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 310) (orR32R32Effect (π.pc code 310) 3 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 12] []) (.reg (.gpr 3))) #v[55, 12]
    (.letOp (n := 61) (.exec (π.pc code 310) (fun s => s.RIP = (π.pc code 310)) (orR32R32Effect (π.pc code 310) 3 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[55, 12]
    (.nil))

theorem instr_b70_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (2, 58), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 310)
      [0x44, 0x09, 0xE3] (o_b70_3 place_alloc_slot)
      rmap%[(0, 0), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 311) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 310) (fun s => s.RIP = (place_alloc_slot.pc code 310)) (orR32R32Effect (place_alloc_slot.pc code 310) 3 3 12)
      [.gpr 3, .gpr 12] [] [.reg 3, .flags, .rip] :=
    ((orR32R32Effect_footprint (place_alloc_slot.pc code 310) 3 3 12).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x09, 0xE3]) f3
    (fun tsc pf => (StepEffectAt.of_model (or_r32_r32_rex_effect_step (place_alloc_slot.pc code 310) 0x44 0xe3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_r32_rex_effect_exact (place_alloc_slot.pc code 310) 0x44 0xe3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 311) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 311) (subR32R32Effect (π.pc code 311) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 58]
    (.letOp (n := 63) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (subR32R32Effect (π.pc code 311) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 58]
    (.nil))

theorem instr_b70_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 311)
      [0x29, 0xD0] (o_b70_4 place_alloc_slot)
      rmap%[(0, 62), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 312) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 311) (fun s => s.RIP = (place_alloc_slot.pc code 311)) (subR32R32Effect (place_alloc_slot.pc code 311) 2 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_alloc_slot.pc code 311) 2 0 2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xD0]) f4
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_alloc_slot.pc code 311) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_alloc_slot.pc code 311) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 62), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 312) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 312) (subR32Imm8Effect (π.pc code 312) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (subR32Imm8Effect (π.pc code 312) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[62]
    (.nil))

theorem instr_b70_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 62), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 312)
      [0x83, 0xE8, 0x01] (o_b70_5 place_alloc_slot)
      rmap%[(0, 64), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 313) := by
  have f5 := (spec_83E801 (place_alloc_slot.pc code 312)).facts
  have r5 := (spec_83E801 (place_alloc_slot.pc code 312)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 64), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 313) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 313) (ForAllInputs (DataStorePre (π.pc code 313) (fun s => AddrMode.addr (.base 5 (.d8 0x1c)) s ((π.pc code 313) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 313) 0 (.base 5 (.d8 0x1c))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[64, 5]
    (.nil)

theorem instr_b70_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 64), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 313)
      [0x89, 0x45, 0x1C] (o_b70_6 place_alloc_slot)
      rmap%[(0, 64), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 314) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 313) (ForAllInputs (DataStorePre (place_alloc_slot.pc code 313) (fun s => AddrMode.addr (.base 5 (.d8 0x1c)) s ((place_alloc_slot.pc code 313) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (place_alloc_slot.pc code 313) 0 (.base 5 (.d8 0x1c)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_alloc_slot.pc code 313) 0 (.base 5 (.d8 0x1c))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x45, 0x1C]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_alloc_slot.pc code 313) 0 (.base 5 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_alloc_slot.pc code 313) 0 (.base 5 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 64), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 314) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b70_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 314) (movR32R32Effect (π.pc code 314) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (movR32R32Effect (π.pc code 314) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b70_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 64), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 314)
      [0x89, 0xF8] (o_b70_7 place_alloc_slot)
      rmap%[(0, 67), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 315) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 314) (fun s => s.RIP = (place_alloc_slot.pc code 314)) (movR32R32Effect (place_alloc_slot.pc code 314) 2 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_alloc_slot.pc code 314) 2 0 7).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF8]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_alloc_slot.pc code 314) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_alloc_slot.pc code 314) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 67), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 315) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 315) (ForAllInputs (DataStorePre (π.pc code 315) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 315) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 315) 5 (.base 6 .none)) (Reg.operands [.gpr 5, .gpr 6] [])) #v[5, 6]
    (.nil)

theorem instr_b70_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 67), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 315)
      [0x48, 0x89, 0x2E] (o_b70_8 place_alloc_slot)
      rmap%[(0, 67), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 316) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 315) (ForAllInputs (DataStorePre (place_alloc_slot.pc code 315) (fun s => AddrMode.addr (.base 6 .none) s ((place_alloc_slot.pc code 315) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (place_alloc_slot.pc code 315) 5 (.base 6 .none))
      [.gpr 5, .gpr 6] [] [.rip] :=
    ((movM64R64Effect_footprint (place_alloc_slot.pc code 315) 5 (.base 6 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x2E]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_alloc_slot.pc code 315) 0x48 (by kernel_decide) 5 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_alloc_slot.pc code 315) 0x48 (by kernel_decide) 5 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 67), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 316) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b70_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 316) (movR64M64Effect (π.pc code 316) 1 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 71) (.exec (π.pc code 316) (ForAllInputs (DataLoadPre (π.pc code 316) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 316) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 316) 1 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b70_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 67), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 316)
      [0x48, 0x8B, 0x4D, 0x10] (o_b70_9 place_alloc_slot)
      rmap%[(0, 67), (1, 70), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 317) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 316) (ForAllInputs (DataLoadPre (place_alloc_slot.pc code 316) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((place_alloc_slot.pc code 316) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_alloc_slot.pc code 316) 1 (.base 5 (.d8 0x10)))
      [.gpr 5] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_alloc_slot.pc code 316) 1 (.base 5 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4D, 0x10]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_alloc_slot.pc code 316) 0x48 (by kernel_decide) 1 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_alloc_slot.pc code 316) 0x48 (by kernel_decide) 1 (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f9 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 67), (1, 70), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 317) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b70_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 317) (andR32Imm8Effect (π.pc code 317) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[67]
    (.letOp (n := 73) (.exec (π.pc code 317) (fun s => s.RIP = (π.pc code 317)) (andR32Imm8Effect (π.pc code 317) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[67]
    (.nil))

theorem instr_b70_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 67), (1, 70), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 317)
      [0x83, 0xE0, 0x1F] (o_b70_10 place_alloc_slot)
      rmap%[(0, 72), (1, 70), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 318) := by
  have f10 := (spec_83E01F (place_alloc_slot.pc code 317)).facts
  have r10 := (spec_83E01F (place_alloc_slot.pc code 317)).run cm blockCode
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f10 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 72), (1, 70), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 318) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b70 (π : Placement) : Body LinuxUser.KernelData 74 :=
  .letOp (n := 74) (.out (π.pc code 318) (movzxR32M8Effect (π.pc code 318) 4 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[70]
    (.letOp (n := 75) (.exec (π.pc code 318) (ForAllInputs (DataLoadPre (π.pc code 318) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 318) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 318) 4 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[70]
    (.terminate (.br ⟨.local 71, RegMap.args [(0, 72), (1, 70), (2, 74), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩)))

theorem last_b70 (cm blockCode : CodeMap) :
    InstrLast (n := 74) engineMachine cm blockCode (ReachedV engineMachine cm code place_alloc_slot ctx (ir place_alloc_slot)) rmap%[(0, 72), (1, 70), (2, 58), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 318)
      [0x0F, 0xB6, 0x51, 0x08] (t_b70 place_alloc_slot) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_alloc_slot.pc code 318) (ForAllInputs (DataLoadPre (place_alloc_slot.pc code 318) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((place_alloc_slot.pc code 318) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (place_alloc_slot.pc code 318) 4 2 (.base 1 (.d8 0x8)))
      [.gpr 1] [] [.reg 2, .rip] :=
    ((movzxR32M8Effect_footprint (place_alloc_slot.pc code 318) 4 2 (.base 1 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x51, 0x08]) f11
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place_alloc_slot.pc code 318) 2 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place_alloc_slot.pc code 318) 2 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 74) (InstrLastInside.out (n := 74) f11 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 75) (ρ' := rmap%[(0, 72), (1, 70), (2, 74), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_alloc_slot.pc code 319)) f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 76) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b71_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 319) (andR32Imm8Effect (π.pc code 319) 3 2 0xe0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 319) (fun s => s.RIP = (π.pc code 319)) (andR32Imm8Effect (π.pc code 319) 3 2 0xe0) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b71_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 71)) (place_alloc_slot.pc code 319)
      [0x83, 0xE2, 0xE0] (o_b71_0 place_alloc_slot)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_alloc_slot.pc code 320) := by
  have f0 := (spec_83E2E0 (place_alloc_slot.pc code 319)).facts
  have r0 := (spec_83E2E0 (place_alloc_slot.pc code 319)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_alloc_slot.pc code 320) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.alloc_slot
