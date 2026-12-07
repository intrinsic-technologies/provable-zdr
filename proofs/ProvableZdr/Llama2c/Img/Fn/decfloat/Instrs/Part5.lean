/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.decfloat
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.decfloat

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_85C9 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC9] (fun s => s.RIP = p) (testR32R32Effect p 2 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 1 1).facts pre_rip)

private theorem spec_4183C701 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xC7, 0x01] (fun s => s.RIP = p) (addR32Imm8Effect p 4 15 0x1)
      [.gpr 15] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC7, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step p 0x41 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact p 0x41 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 4 15 0x1).facts pre_rip)

private theorem spec_4183EA09 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xEA, 0x09] (fun s => s.RIP = p) (subR32Imm8Effect p 4 10 0x9)
      [.gpr 10] [] [.reg 10, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xEA, 0x09]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_rex_effect_step p 0x41 0xea 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_rex_effect_exact p 0x41 0xea 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR32Imm8Effect_footprint p 4 10 0x9).facts pre_rip)

private theorem spec_4181E7FF070000 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 7 15 0x7ff)
      [.gpr 15] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step p 0x41 0xe7 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact p 0x41 0xe7 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 7 15 0x7ff).facts pre_rip)

private theorem spec_4589FC (p : BitVec 64) :
    EngineSpec p [0x45, 0x89, 0xFC] (fun s => s.RIP = p) (movR32R32Effect p 3 12 15)
      [.gpr 15] [] [.reg 12, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xFC]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x45 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x45 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 12 15).facts pre_rip)

private theorem spec_4183C209 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xC2, 0x09] (fun s => s.RIP = p) (addR32Imm8Effect p 4 10 0x9)
      [.gpr 10] [] [.reg 10, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC2, 0x09]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step p 0x41 0xc2 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact p 0x41 0xc2 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 4 10 0x9).facts pre_rip)

private theorem spec_31ED (p : BitVec 64) :
    EngineSpec p [0x31, 0xED] (fun s => s.RIP = p) (xorR32R32Effect p 2 5 5)
      [] [] [.reg 5, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xED]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xed (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xed (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 5).facts pre_rip)

private theorem spec_89748C60 (p : BitVec 64) :
    EngineSpec p [0x89, 0x74, 0x8C, 0x60] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect p 6 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 6, .gpr 4, .gpr 1] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x74, 0x8C, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 6 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4439E7 (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xE7] (fun s => s.RIP = p) (cmpR32R32Effect p 3 7 12)
      [.gpr 7, .gpr 12] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xE7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 7 12).facts pre_rip)

private theorem spec_81E7FF070000 (p : BitVec 64) :
    EngineSpec p [0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 6 7 0x7ff)
      [.gpr 7] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step p 0xe7 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact p 0xe7 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 6 7 0x7ff).facts pre_rip)

private theorem spec_8B748C60 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x74, 0x8C, 0x60] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect p 6 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 4, .gpr 1] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x74, 0x8C, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 6 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

private theorem spec_81E1FF070000 (p : BitVec 64) :
    EngineSpec p [0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 6 1 0x7ff)
      [.gpr 1] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step p 0xe1 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact p 0xe1 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 6 1 0x7ff).facts pre_rip)

private theorem spec_85F6 (p : BitVec 64) :
    EngineSpec p [0x85, 0xF6] (fun s => s.RIP = p) (testR32R32Effect p 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 6 6).facts pre_rip)

private theorem spec_89CF (p : BitVec 64) :
    EngineSpec p [0x89, 0xCF] (fun s => s.RIP = p) (movR32R32Effect p 2 7 1)
      [.gpr 1] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xCF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xcf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xcf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 7 1).facts pre_rip)

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_4183FA1A (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xFA, 0x1A] (fun s => s.RIP = p) (cmpR32Imm8Effect p 4 10 0x1a)
      [.gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFA, 0x1A]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step p 0x41 0xfa 0x1a (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact p 0x41 0xfa 0x1a (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 4 10 0x1a).facts pre_rip)

private theorem spec_4963C4 (p : BitVec 64) :
    EngineSpec p [0x49, 0x63, 0xC4] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 0 12)
      [.gpr 12] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x49 (by kernel_decide) 0xc4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x49 (by kernel_decide) 0xc4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 0 12).facts pre_rip)

private theorem spec_4183FA1B (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xFA, 0x1B] (fun s => s.RIP = p) (cmpR32Imm8Effect p 4 10 0x1b)
      [.gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFA, 0x1B]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step p 0x41 0xfa 0x1b (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact p 0x41 0xfa 0x1b (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 4 10 0x1b).facts pre_rip)

noncomputable def o_b97_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 320) (testR32R32Effect (π.pc code 320) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 320) (fun s => s.RIP = (π.pc code 320)) (testR32R32Effect (π.pc code 320) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.nil))

theorem instr_b97_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 97)) (place_decfloat.pc code 320)
      [0x85, 0xC9] (o_b97_0 place_decfloat)
      rmap%[(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 321) := by
  have f0 := (spec_85C9 (place_decfloat.pc code 320)).facts
  have r0 := (spec_85C9 (place_decfloat.pc code 320)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 321) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b97 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 94, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 98, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b97 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 321)
      [0x75, 0xC9] (t_b97 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xC9])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 321) 5 0xc9))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 321) 5 0xc9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 94) (fall := place_decfloat.blockAddr code 98) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b98_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 322) (addR32Imm8Effect (π.pc code 322) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (addR32Imm8Effect (π.pc code 322) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b98_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 98)) (place_decfloat.pc code 322)
      [0x41, 0x83, 0xC7, 0x01] (o_b98_0 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 55)] (place_decfloat.pc code 323) := by
  have f0 := (spec_4183C701 (place_decfloat.pc code 322)).facts
  have r0 := (spec_4183C701 (place_decfloat.pc code 322)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 55)]) (p' := place_decfloat.pc code 323) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b98_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 323) (subR32Imm8Effect (π.pc code 323) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 323) (fun s => s.RIP = (π.pc code 323)) (subR32Imm8Effect (π.pc code 323) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b98_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 55)] (place_decfloat.pc code 323)
      [0x41, 0x83, 0xEA, 0x09] (o_b98_1 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 55)] (place_decfloat.pc code 324) := by
  have f1 := (spec_4183EA09 (place_decfloat.pc code 323)).facts
  have r1 := (spec_4183EA09 (place_decfloat.pc code 323)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 55)]) (p' := place_decfloat.pc code 324) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b98_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 324) (andR32Imm32Effect (π.pc code 324) 7 15 0x7ff) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 324) (fun s => s.RIP = (π.pc code 324)) (andR32Imm32Effect (π.pc code 324) 7 15 0x7ff) (Reg.operands [.gpr 15] [])) #v[55]
    (.nil))

theorem instr_b98_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 55)] (place_decfloat.pc code 324)
      [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (o_b98_2 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 59)] (place_decfloat.pc code 325) := by
  have f2 := (spec_4181E7FF070000 (place_decfloat.pc code 324)).facts
  have r2 := (spec_4181E7FF070000 (place_decfloat.pc code 324)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 59)]) (p' := place_decfloat.pc code 325) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b98 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 94, RegMap.args [(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 59)] 61⟩)

theorem last_b98 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 59)] (place_decfloat.pc code 325)
      [0xEB, 0xB8] (t_b98 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xB8])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 325) 0xb8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 325) 0xb8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 94) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b99_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 326) (testR32R32Effect (π.pc code 326) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 326) (fun s => s.RIP = (π.pc code 326)) (testR32R32Effect (π.pc code 326) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.nil))

theorem instr_b99_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 99)) (place_decfloat.pc code 326)
      [0x45, 0x85, 0xC0] (o_b99_0 place_decfloat)
      rmap%[(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 327) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 326) (fun s => s.RIP = (place_decfloat.pc code 326)) (testR32R32Effect (place_decfloat.pc code 326) 3 8 8)
      [.gpr 8, .gpr 8] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_decfloat.pc code 326) 3 8 8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step (place_decfloat.pc code 326) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact (place_decfloat.pc code 326) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 327) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b99 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 101, RegMap.args [(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 100, RegMap.args [(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b99 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 327)
      [0x74, 0x0C] (t_b99 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x0C])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 327) 4 0xc))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 327) 4 0xc))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 101) (fall := place_decfloat.blockAddr code 100) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b100_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 328) (movsxdR64R32Effect (π.pc code 328) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 328) (fun s => s.RIP = (π.pc code 328)) (movsxdR64R32Effect (π.pc code 328) 3 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b100_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 100)) (place_decfloat.pc code 328)
      [0x48, 0x63, 0xC6] (o_b100_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (15, 15)] (place_decfloat.pc code 329) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 328) (fun s => s.RIP = (place_decfloat.pc code 328)) (movsxdR64R32Effect (place_decfloat.pc code 328) 3 0 6)
      [.gpr 6] [] [.reg 0, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 328) 3 0 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xC6]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 328) 0x48 (by kernel_decide) 0xc6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 328) 0x48 (by kernel_decide) 0xc6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (15, 15)]) (p' := place_decfloat.pc code 329) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b100_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 329) (leaR32Effect (π.pc code 329) 4 13 (.base 6 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 329) (fun s => s.RIP = (π.pc code 329)) (leaR32Effect (π.pc code 329) 4 13 (.base 6 (.d8 0x1))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b100_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (15, 15)] (place_decfloat.pc code 329)
      [0x44, 0x8D, 0x6E, 0x01] (o_b100_1 place_decfloat)
      rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 330) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 329) (fun s => s.RIP = (place_decfloat.pc code 329)) (leaR32Effect (place_decfloat.pc code 329) 4 13 (.base 6 (.d8 0x1)))
      [.gpr 6] [] [.reg 13, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 329) 4 13 (.base 6 (.d8 0x1))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x6E, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 329) 0x44 (by kernel_decide) 5 (.base 6 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 329) 0x44 (by kernel_decide) 5 (.base 6 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 330) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b100 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.exec (π.pc code 330) (ForAllInputs (DataStorePre (π.pc code 330) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 330) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 330) 8 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 8, .gpr 4, .gpr 0] [])) #v[8, 4, 55]
    (.terminate (.br ⟨.local 101, RegMap.args [(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 57), (15, 15)] 60⟩))

theorem last_b100 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 330)
      [0x44, 0x89, 0x44, 0x84, 0x60] (t_b100 place_decfloat) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 330) (ForAllInputs (DataStorePre (place_decfloat.pc code 330) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((place_decfloat.pc code 330) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (place_decfloat.pc code 330) 8 (.sib 4 (some 0) 2 (.d8 0x60)))
      [.gpr 8, .gpr 4, .gpr 0] [] [.rip] :=
    ((movM32R32Effect_footprint (place_decfloat.pc code 330) 8 (.sib 4 (some 0) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x44, 0x84, 0x60]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data (place_decfloat.pc code 330) 0x44 (by kernel_decide) 0 (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data (place_decfloat.pc code 330) 0x44 (by kernel_decide) 0 (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 59) (InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 57), (15, 15)]) (p' := (place_decfloat.pc code 331)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b101_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 331) (subR32R32Effect (π.pc code 331) 3 10 12) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 12] []) (.reg (.gpr 10))) #v[10, 12]
    (.letOp (n := 56) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (subR32R32Effect (π.pc code 331) 3 10 12) (Reg.operands [.gpr 10, .gpr 12] [])) #v[10, 12]
    (.nil))

theorem instr_b101_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 101)) (place_decfloat.pc code 331)
      [0x45, 0x29, 0xE2] (o_b101_0 place_decfloat)
      rmap%[(4, 4), (10, 55), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 332) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 331) (fun s => s.RIP = (place_decfloat.pc code 331)) (subR32R32Effect (place_decfloat.pc code 331) 3 10 12)
      [.gpr 10, .gpr 12] [] [.reg 10, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_decfloat.pc code 331) 3 10 12).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x29, 0xE2]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step (place_decfloat.pc code 331) 0x45 0xe2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact (place_decfloat.pc code 331) 0x45 0xe2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (10, 55), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 332) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b101_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 332) (movR32R32Effect (π.pc code 332) 3 12 15) (EffectPart.reads (.reg (.gpr 12)) [.gpr 15] []) (.reg (.gpr 12))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 332) (fun s => s.RIP = (π.pc code 332)) (movR32R32Effect (π.pc code 332) 3 12 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b101_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (10, 55), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 332)
      [0x45, 0x89, 0xFC] (o_b101_1 place_decfloat)
      rmap%[(4, 4), (10, 55), (12, 57), (13, 13), (15, 15)] (place_decfloat.pc code 333) := by
  have f1 := (spec_4589FC (place_decfloat.pc code 332)).facts
  have r1 := (spec_4589FC (place_decfloat.pc code 332)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (10, 55), (12, 57), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 333) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b101 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 333) (addR32Imm8Effect (π.pc code 333) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (addR32Imm8Effect (π.pc code 333) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[55]
    (.terminate (.br ⟨.local 102, RegMap.args [(4, 4), (10, 59), (12, 57), (13, 13), (15, 15)] 61⟩)))

theorem last_b101 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (10, 55), (12, 57), (13, 13), (15, 15)] (place_decfloat.pc code 333)
      [0x41, 0x83, 0xC2, 0x09] (t_b101 place_decfloat) := by
  have f2 := (spec_4183C209 (place_decfloat.pc code 333)).facts
  have r2 := (spec_4183C209 (place_decfloat.pc code 333)).run cm blockCode
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(4, 4), (10, 59), (12, 57), (13, 13), (15, 15)]) (p' := (place_decfloat.pc code 334)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b102_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 334) (movR64Imm64Effect (π.pc code 334) 11 0x44b82fa09b5a53) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (movR64Imm64Effect (π.pc code 334) 11 0x44b82fa09b5a53) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b102_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 102)) (place_decfloat.pc code 334)
      [0x49, 0xBB, 0x53, 0x5A, 0x9B, 0xA0, 0x2F, 0xB8, 0x44, 0x00] (o_b102_0 place_decfloat)
      rmap%[(4, 4), (10, 10), (11, 55), (12, 12), (13, 13)] (place_decfloat.pc code 335) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 334) (fun s => s.RIP = (place_decfloat.pc code 334)) (movR64Imm64Effect (place_decfloat.pc code 334) 11 0x44b82fa09b5a53)
      [] [] [.reg 11, .rip] :=
    ((movR64Imm64Effect_footprint (place_decfloat.pc code 334) 11 0x44b82fa09b5a53).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xBB, 0x53, 0x5A, 0x9B, 0xA0, 0x2F, 0xB8, 0x44, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step (place_decfloat.pc code 334) 0x49 0xbb (by kernel_decide) (by kernel_decide) 0x44b82fa09b5a53) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact (place_decfloat.pc code 334) 0x49 0xbb (by kernel_decide) (by kernel_decide) 0x44b82fa09b5a53) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (10, 10), (11, 55), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 335) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b102_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 335) (xorR32R32Effect (π.pc code 335) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (xorR32R32Effect (π.pc code 335) 2 5 5) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b102_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (10, 10), (11, 55), (12, 12), (13, 13)] (place_decfloat.pc code 335)
      [0x31, 0xED] (o_b102_1 place_decfloat)
      rmap%[(4, 4), (5, 57), (10, 10), (11, 55), (12, 12), (13, 13)] (place_decfloat.pc code 336) := by
  have f1 := (spec_31ED (place_decfloat.pc code 335)).facts
  have r1 := (spec_31ED (place_decfloat.pc code 335)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 57), (10, 10), (11, 55), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 336) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b102 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 119, RegMap.args [(4, 4), (5, 57), (10, 10), (11, 55), (12, 12), (13, 13)] 59⟩)

theorem last_b102 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 57), (10, 10), (11, 55), (12, 12), (13, 13)] (place_decfloat.pc code 336)
      [0xE9, 0xBA, 0x00, 0x00, 0x00] (t_b102 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xBA, 0x00, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 336) 0xba (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 336) 0xba (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 119) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b103_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 337) (movR32R32Effect (π.pc code 337) 3 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 337) (fun s => s.RIP = (π.pc code 337)) (movR32R32Effect (π.pc code 337) 3 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b103_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 103)) (place_decfloat.pc code 337)
      [0x44, 0x89, 0xCA] (o_b103_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 338) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 337) (fun s => s.RIP = (place_decfloat.pc code 337)) (movR32R32Effect (place_decfloat.pc code 337) 3 2 9)
      [.gpr 9] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 337) 3 2 9).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xCA]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 337) 0x44 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 337) 0x44 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 338) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b103_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 338) (ForAllInputs (DataStorePre (π.pc code 338) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 338) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 338) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 1] [])) #v[6, 4, 1]
    (.nil)

theorem instr_b103_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 338)
      [0x89, 0x74, 0x8C, 0x60] (o_b103_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 339) := by
  have f1 := (spec_89748C60 (place_decfloat.pc code 338)).facts
  have r1 := (spec_89748C60 (place_decfloat.pc code 338)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 339) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b103_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 339) (andR32Imm32Effect (π.pc code 339) 6 2 0x7ff) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 339) (fun s => s.RIP = (π.pc code 339)) (andR32Imm32Effect (π.pc code 339) 6 2 0x7ff) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b103_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 339)
      [0x81, 0xE2, 0xFF, 0x07, 0x00, 0x00] (o_b103_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 340) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 339) (fun s => s.RIP = (place_decfloat.pc code 339)) (andR32Imm32Effect (place_decfloat.pc code 339) 6 2 0x7ff)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR32Imm32Effect_footprint (place_decfloat.pc code 339) 6 2 0x7ff).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE2, 0xFF, 0x07, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step (place_decfloat.pc code 339) 0xe2 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact (place_decfloat.pc code 339) 0xe2 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 340) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b103_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 340) (cmpR32R32Effect (π.pc code 340) 2 2 7) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 7] []) (.flag .ZF)) #v[58, 7]
    (.letOp (n := 61) (.exec (π.pc code 340) (fun s => s.RIP = (π.pc code 340)) (cmpR32R32Effect (π.pc code 340) 2 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[58, 7]
    (.nil))

theorem instr_b103_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 340)
      [0x39, 0xFA] (o_b103_3 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)] (place_decfloat.pc code 341) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 340) (fun s => s.RIP = (place_decfloat.pc code 340)) (cmpR32R32Effect (place_decfloat.pc code 340) 2 2 7)
      [.gpr 2, .gpr 7] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 340) 2 2 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xFA]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place_decfloat.pc code 340) 0xfa (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place_decfloat.pc code 340) 0xfa (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)]) (p' := place_decfloat.pc code 341) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b103 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)] 63⟩ ⟨.local 104, RegMap.args [(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)] 63⟩))

theorem last_b103 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)] (place_decfloat.pc code 341)
      [0x74, 0x45] (t_b103 place_decfloat) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x45])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 341) 4 0x45))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 341) 4 0x45))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 108) (fall := place_decfloat.blockAddr code 104) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b104_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 342) (cmpR32R32Effect (π.pc code 342) 3 7 12) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 12] []) (.flag .ZF)) #v[7, 12]
    (.letOp (n := 56) (.exec (π.pc code 342) (fun s => s.RIP = (π.pc code 342)) (cmpR32R32Effect (π.pc code 342) 3 7 12) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.nil))

theorem instr_b104_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 104)) (place_decfloat.pc code 342)
      [0x44, 0x39, 0xE7] (o_b104_0 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 343) := by
  have f0 := (spec_4439E7 (place_decfloat.pc code 342)).facts
  have r0 := (spec_4439E7 (place_decfloat.pc code 342)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)]) (p' := place_decfloat.pc code 343) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b104 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 112, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 105, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))

theorem last_b104 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 343)
      [0x74, 0x61] (t_b104 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x61])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 343) 4 0x61))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 343) 4 0x61))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 112) (fall := place_decfloat.blockAddr code 105) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b105_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 344) (subR32Imm8Effect (π.pc code 344) 3 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 344) (fun s => s.RIP = (π.pc code 344)) (subR32Imm8Effect (π.pc code 344) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b105_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 105)) (place_decfloat.pc code 344)
      [0x83, 0xEF, 0x01] (o_b105_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 345) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 344) (fun s => s.RIP = (place_decfloat.pc code 344)) (subR32Imm8Effect (place_decfloat.pc code 344) 3 7 0x1)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_decfloat.pc code 344) 3 7 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xEF, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place_decfloat.pc code 344) 0xef 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place_decfloat.pc code 344) 0xef 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 345) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b105 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 345) (andR32Imm32Effect (π.pc code 345) 6 7 0x7ff) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 345) (fun s => s.RIP = (π.pc code 345)) (andR32Imm32Effect (π.pc code 345) 6 7 0x7ff) (Reg.operands [.gpr 7] [])) #v[55]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 0), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 59⟩)))

theorem last_b105 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 345)
      [0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (t_b105 place_decfloat) := by
  have f1 := (spec_81E7FF070000 (place_decfloat.pc code 345)).facts
  have r1 := (spec_81E7FF070000 (place_decfloat.pc code 345)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := (place_decfloat.pc code 346)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b106_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 346) (movsxdR64R32Effect (π.pc code 346) 3 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 346) (fun s => s.RIP = (π.pc code 346)) (movsxdR64R32Effect (π.pc code 346) 3 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b106_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 106)) (place_decfloat.pc code 346)
      [0x48, 0x63, 0xCF] (o_b106_0 place_decfloat)
      rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 347) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 346) (fun s => s.RIP = (place_decfloat.pc code 346)) (movsxdR64R32Effect (place_decfloat.pc code 346) 3 1 7)
      [.gpr 7] [] [.reg 1, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 346) 3 1 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xCF]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 346) 0x48 (by kernel_decide) 0xcf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 346) 0x48 (by kernel_decide) 0xcf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 347) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b106_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 347) (movR32M32LowEffect (π.pc code 347) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4, .gpr 1] []) (.reg (.gpr 6))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 347) (ForAllInputs (DataLoadPre (π.pc code 347) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 347) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 347) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 1] [])) #v[4, 55]
    (.nil))

theorem instr_b106_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 347)
      [0x8B, 0x74, 0x8C, 0x60] (o_b106_1 place_decfloat)
      rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 348) := by
  have f1 := (spec_8B748C60 (place_decfloat.pc code 347)).facts
  have r1 := (spec_8B748C60 (place_decfloat.pc code 347)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 348) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b106_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 348) (shlR64Effect (π.pc code 348) 4 6 29) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 348) (fun s => s.RIP = (π.pc code 348)) (shlR64Effect (π.pc code 348) 4 6 29) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b106_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 348)
      [0x48, 0xC1, 0xE6, 0x1D] (o_b106_2 place_decfloat)
      rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 59), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 349) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 348) (fun s => s.RIP = (place_decfloat.pc code 348)) (shlR64Effect (place_decfloat.pc code 348) 4 6 29)
      [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    ((shlR64Effect_footprint (place_decfloat.pc code 348) 4 6 29).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE6, 0x1D]) f2
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place_decfloat.pc code 348) 0x48 0xe6 0x1d (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place_decfloat.pc code 348) 0x48 0xe6 0x1d (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 59), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 349) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b106_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 349) (addR64R64Effect (π.pc code 349) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[59, 0]
    (.letOp (n := 62) (.exec (π.pc code 349) (fun s => s.RIP = (π.pc code 349)) (addR64R64Effect (π.pc code 349) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[59, 0]
    (.nil))

theorem instr_b106_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 59), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 349)
      [0x48, 0x01, 0xC6] (o_b106_3 place_decfloat)
      rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 350) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 349) (fun s => s.RIP = (place_decfloat.pc code 349)) (addR64R64Effect (place_decfloat.pc code 349) 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_decfloat.pc code 349) 6 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xC6]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_decfloat.pc code 349) 0x48 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_decfloat.pc code 349) 0x48 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 350) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b106_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 350) (xorR32R32Effect (π.pc code 350) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 350) (fun s => s.RIP = (π.pc code 350)) (xorR32R32Effect (π.pc code 350) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b106_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 350)
      [0x31, 0xC0] (o_b106_4 place_decfloat)
      rmap%[(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 351) := by
  have f4 := (spec_31C0 (place_decfloat.pc code 350)).facts
  have r4 := (spec_31C0 (place_decfloat.pc code 350)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 351) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b106_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 351) (cmpR64Imm32Effect (π.pc code 351) 6 0x3b9aca00) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[61]
    (.letOp (n := 66) (.out (π.pc code 351) (cmpR64Imm32Effect (π.pc code 351) 6 0x3b9aca00) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 351) (fun s => s.RIP = (π.pc code 351)) (cmpR64Imm32Effect (π.pc code 351) 6 0x3b9aca00) (Reg.operands [.gpr 6] [])) #v[61]
    (.nil)))

theorem instr_b106_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 351)
      [0x48, 0x81, 0xFE, 0x00, 0xCA, 0x9A, 0x3B] (o_b106_5 place_decfloat)
      rmap%[(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)] (place_decfloat.pc code 352) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 351) (fun s => s.RIP = (place_decfloat.pc code 351)) (cmpR64Imm32Effect (place_decfloat.pc code 351) 6 0x3b9aca00)
      [.gpr 6] [] [.flags, .rip] :=
    ((cmpR64Imm32Effect_footprint (place_decfloat.pc code 351) 6 0x3b9aca00).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xFE, 0x00, 0xCA, 0x9A, 0x3B]) f5
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step (place_decfloat.pc code 351) 0x48 0xfe 0x3b9aca00 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact (place_decfloat.pc code 351) 0x48 0xfe 0x3b9aca00 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)]) (p' := place_decfloat.pc code 352) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b106 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .letOp (n := 68) (.pure (condOp 6)) #v[65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 103, RegMap.args [(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)] 69⟩ ⟨.local 107, RegMap.args [(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)] 69⟩))

theorem last_b106 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)] (place_decfloat.pc code 352)
      [0x76, 0xC8] (t_b106 place_decfloat) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0xC8])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 352) 6 0xc8))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 352) 6 0xc8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 68) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 103) (fall := place_decfloat.blockAddr code 107) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b107_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 353) (movR64R64Effect (π.pc code 353) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (movR64R64Effect (π.pc code 353) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b107_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 107)) (place_decfloat.pc code 353)
      [0x48, 0x89, 0xF2] (o_b107_0 place_decfloat)
      rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 354) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 353) (fun s => s.RIP = (place_decfloat.pc code 353)) (movR64R64Effect (place_decfloat.pc code 353) 2 6)
      [.gpr 6] [] [.reg 2, .rip] :=
    ((movR64R64Effect_footprint (place_decfloat.pc code 353) 2 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xF2]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_decfloat.pc code 353) 0x48 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_decfloat.pc code 353) 0x48 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 354) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 354) (shrR64Effect (π.pc code 354) 4 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 354) (fun s => s.RIP = (π.pc code 354)) (shrR64Effect (π.pc code 354) 4 2 9) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b107_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 354)
      [0x48, 0xC1, 0xEA, 0x09] (o_b107_1 place_decfloat)
      rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 355) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 354) (fun s => s.RIP = (place_decfloat.pc code 354)) (shrR64Effect (place_decfloat.pc code 354) 4 2 9)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR64Effect_footprint (place_decfloat.pc code 354) 4 2 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xEA, 0x09]) f1
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step (place_decfloat.pc code 354) 0x48 0xea 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact (place_decfloat.pc code 354) 0x48 0xea 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 355) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 355) (movR64R64Effect (π.pc code 355) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 355) (fun s => s.RIP = (π.pc code 355)) (movR64R64Effect (π.pc code 355) 0 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b107_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 355)
      [0x48, 0x89, 0xD0] (o_b107_2 place_decfloat)
      rmap%[(0, 59), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 356) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 355) (fun s => s.RIP = (place_decfloat.pc code 355)) (movR64R64Effect (place_decfloat.pc code 355) 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place_decfloat.pc code 355) 0 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD0]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_decfloat.pc code 355) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_decfloat.pc code 355) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 356) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 356) (mulR64Effect (π.pc code 356) 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 11, .gpr 0] []) (.reg (.gpr 2))) #v[11, 59]
    (.letOp (n := 62) (.exec (π.pc code 356) (fun s => s.RIP = (π.pc code 356)) (mulR64Effect (π.pc code 356) 11) (Reg.operands [.gpr 11, .gpr 0] [])) #v[11, 59]
    (.nil))

theorem instr_b107_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 356)
      [0x49, 0xF7, 0xE3] (o_b107_3 place_decfloat)
      rmap%[(1, 1), (2, 61), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 357) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 356) (fun s => s.RIP = (place_decfloat.pc code 356)) (mulR64Effect (place_decfloat.pc code 356) 11)
      [.gpr 11, .gpr 0] [] [.reg 0, .reg 2, .flags, .rip] :=
    ((mulR64Effect_footprint (place_decfloat.pc code 356) 11).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xF7, 0xE3]) f3
    (fun tsc pf => (StepEffectAt.of_model (mul_r64_effect_step (place_decfloat.pc code 356) 0x49 0xe3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mul_r64_effect_exact (place_decfloat.pc code 356) 0x49 0xe3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 61), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 357) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 357) (shrR64Effect (π.pc code 357) 4 2 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (shrR64Effect (π.pc code 357) 4 2 11) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.nil))

theorem instr_b107_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (2, 61), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 357)
      [0x48, 0xC1, 0xEA, 0x0B] (o_b107_4 place_decfloat)
      rmap%[(1, 1), (2, 63), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 358) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 357) (fun s => s.RIP = (place_decfloat.pc code 357)) (shrR64Effect (place_decfloat.pc code 357) 4 2 11)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR64Effect_footprint (place_decfloat.pc code 357) 4 2 11).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xEA, 0x0B]) f4
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step (place_decfloat.pc code 357) 0x48 0xea 0xb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact (place_decfloat.pc code 357) 0x48 0xea 0xb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (2, 63), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 358) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 358) (movR32R32Effect (π.pc code 358) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 358) (fun s => s.RIP = (π.pc code 358)) (movR32R32Effect (π.pc code 358) 2 0 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b107_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(1, 1), (2, 63), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 358)
      [0x89, 0xD0] (o_b107_5 place_decfloat)
      rmap%[(0, 65), (1, 1), (2, 63), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 359) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 358) (fun s => s.RIP = (place_decfloat.pc code 358)) (movR32R32Effect (place_decfloat.pc code 358) 2 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 358) 2 0 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD0]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_decfloat.pc code 358) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_decfloat.pc code 358) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (1, 1), (2, 63), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 359) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 359) (imulR64R64Imm32Effect (π.pc code 359) 7 2 2 0x3b9aca00) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 359) (fun s => s.RIP = (π.pc code 359)) (imulR64R64Imm32Effect (π.pc code 359) 7 2 2 0x3b9aca00) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b107_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 65), (1, 1), (2, 63), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 359)
      [0x48, 0x69, 0xD2, 0x00, 0xCA, 0x9A, 0x3B] (o_b107_6 place_decfloat)
      rmap%[(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 360) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 359) (fun s => s.RIP = (place_decfloat.pc code 359)) (imulR64R64Imm32Effect (place_decfloat.pc code 359) 7 2 2 0x3b9aca00)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((imulR64R64Imm32Effect_footprint (place_decfloat.pc code 359) 7 2 2 0x3b9aca00).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x69, 0xD2, 0x00, 0xCA, 0x9A, 0x3B]) f6
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_imm32_effect_step (place_decfloat.pc code 359) 0x48 (by kernel_decide) 0xd2 (by kernel_decide) 0x3b9aca00) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_imm32_effect_exact (place_decfloat.pc code 359) 0x48 (by kernel_decide) 0xd2 (by kernel_decide) 0x3b9aca00) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 360) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 360) (subR32R32Effect (π.pc code 360) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 67]
    (.letOp (n := 70) (.exec (π.pc code 360) (fun s => s.RIP = (π.pc code 360)) (subR32R32Effect (π.pc code 360) 2 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 67]
    (.nil))

theorem instr_b107_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 360)
      [0x29, 0xD6] (o_b107_7 place_decfloat)
      rmap%[(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 69), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 361) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 360) (fun s => s.RIP = (place_decfloat.pc code 360)) (subR32R32Effect (place_decfloat.pc code 360) 2 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_decfloat.pc code 360) 2 6 2).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xD6]) f7
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_decfloat.pc code 360) 0xd6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_decfloat.pc code 360) 0xd6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 69), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 361) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b107 (_π : Placement) : Body LinuxUser.KernelData 71 :=
  .terminate (.br ⟨.local 103, RegMap.args [(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 69), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 71⟩)

theorem last_b107 (cm blockCode : CodeMap) :
    InstrLast (n := 71) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 69), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 361)
      [0xEB, 0xAA] (t_b107 place_decfloat) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xAA])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 361) 0xaa (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 361) 0xaa (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 71) r8 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 103) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b108_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 362) (cmpR32R32Effect (π.pc code 362) 3 7 12) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 12] []) (.flag .ZF)) #v[7, 12]
    (.letOp (n := 56) (.exec (π.pc code 362) (fun s => s.RIP = (π.pc code 362)) (cmpR32R32Effect (π.pc code 362) 3 7 12) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.nil))

theorem instr_b108_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 108)) (place_decfloat.pc code 362)
      [0x44, 0x39, 0xE7] (o_b108_0 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 363) := by
  have f0 := (spec_4439E7 (place_decfloat.pc code 362)).facts
  have r0 := (spec_4439E7 (place_decfloat.pc code 362)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)]) (p' := place_decfloat.pc code 363) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b108 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 112, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 109, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))

theorem last_b108 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 363)
      [0x74, 0x1C] (t_b108 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1C])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 363) 4 0x1c))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 363) 4 0x1c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 112) (fall := place_decfloat.blockAddr code 109) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b109_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 364) (leaR32Effect (π.pc code 364) 3 1 (.base 7 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (leaR32Effect (π.pc code 364) 3 1 (.base 7 (.d8 0xff))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b109_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 109)) (place_decfloat.pc code 364)
      [0x8D, 0x4F, 0xFF] (o_b109_0 place_decfloat)
      rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 365) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 364) (fun s => s.RIP = (place_decfloat.pc code 364)) (leaR32Effect (place_decfloat.pc code 364) 3 1 (.base 7 (.d8 0xff)))
      [.gpr 7] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 364) 3 1 (.base 7 (.d8 0xff))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x4F, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 364) 1 (.base 7 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 364) 1 (.base 7 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 365) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b109_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 365) (andR32Imm32Effect (π.pc code 365) 6 1 0x7ff) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 365) (fun s => s.RIP = (π.pc code 365)) (andR32Imm32Effect (π.pc code 365) 6 1 0x7ff) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b109_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 365)
      [0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00] (o_b109_1 place_decfloat)
      rmap%[(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 366) := by
  have f1 := (spec_81E1FF070000 (place_decfloat.pc code 365)).facts
  have r1 := (spec_81E1FF070000 (place_decfloat.pc code 365)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 366) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b109_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 366) (testR32R32Effect (π.pc code 366) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 60) (.exec (π.pc code 366) (fun s => s.RIP = (π.pc code 366)) (testR32R32Effect (π.pc code 366) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.nil))

theorem instr_b109_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 366)
      [0x85, 0xF6] (o_b109_2 place_decfloat)
      rmap%[(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)] (place_decfloat.pc code 367) := by
  have f2 := (spec_85F6 (place_decfloat.pc code 366)).facts
  have r2 := (spec_85F6 (place_decfloat.pc code 366)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)]) (p' := place_decfloat.pc code 367) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b109 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 111, RegMap.args [(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)] 62⟩ ⟨.local 110, RegMap.args [(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)] 62⟩))

theorem last_b109 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)] (place_decfloat.pc code 367)
      [0x75, 0x0B] (t_b109 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x0B])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 367) 5 0xb))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 367) 5 0xb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 111) (fall := place_decfloat.blockAddr code 110) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b110_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 368) (movR32R32Effect (π.pc code 368) 3 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 368) (fun s => s.RIP = (π.pc code 368)) (movR32R32Effect (π.pc code 368) 3 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b110_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 110)) (place_decfloat.pc code 368)
      [0x41, 0x89, 0xFD] (o_b110_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 55)] (place_decfloat.pc code 369) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 368) (fun s => s.RIP = (place_decfloat.pc code 368)) (movR32R32Effect (place_decfloat.pc code 368) 3 13 7)
      [.gpr 7] [] [.reg 13, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 368) 3 13 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xFD]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 368) 0x41 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 368) 0x41 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 55)]) (p' := place_decfloat.pc code 369) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b110_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 369) (leaR32Effect (π.pc code 369) 4 9 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 369) (fun s => s.RIP = (π.pc code 369)) (leaR32Effect (π.pc code 369) 4 9 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b110_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 55)] (place_decfloat.pc code 369)
      [0x44, 0x8D, 0x4A, 0xFF] (o_b110_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)] (place_decfloat.pc code 370) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 369) (fun s => s.RIP = (place_decfloat.pc code 369)) (leaR32Effect (place_decfloat.pc code 369) 4 9 (.base 2 (.d8 0xff)))
      [.gpr 2] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 369) 4 9 (.base 2 (.d8 0xff))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x4A, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 369) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 369) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)]) (p' := place_decfloat.pc code 370) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b110_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 370) (movR32R32Effect (π.pc code 370) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (movR32R32Effect (π.pc code 370) 2 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b110_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)] (place_decfloat.pc code 370)
      [0x89, 0xCF] (o_b110_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)] (place_decfloat.pc code 371) := by
  have f2 := (spec_89CF (place_decfloat.pc code 370)).facts
  have r2 := (spec_89CF (place_decfloat.pc code 370)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)]) (p' := place_decfloat.pc code 371) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b110 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)] 61⟩)

theorem last_b110 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)] (place_decfloat.pc code 371)
      [0xEB, 0xAC] (t_b110 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xAC])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 371) 0xac (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 371) 0xac (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 106) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b111_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 372) (movR32R32Effect (π.pc code 372) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (movR32R32Effect (π.pc code 372) 2 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b111_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 111)) (place_decfloat.pc code 372)
      [0x89, 0xCF] (o_b111_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 373) := by
  have f0 := (spec_89CF (place_decfloat.pc code 372)).facts
  have r0 := (spec_89CF (place_decfloat.pc code 372)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 373) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b111 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 106, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 57⟩)

theorem last_b111 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 373)
      [0xEB, 0xA8] (t_b111 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xA8])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 373) 0xa8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 373) 0xa8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 106) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b112_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 374) (testR32R32Effect (π.pc code 374) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (testR32R32Effect (π.pc code 374) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b112_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 112)) (place_decfloat.pc code 374)
      [0x85, 0xC0] (o_b112_0 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 375) := by
  have f0 := (spec_85C0 (place_decfloat.pc code 374)).facts
  have r0 := (spec_85C0 (place_decfloat.pc code 374)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)]) (p' := place_decfloat.pc code 375) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b112 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 117, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 113, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))

theorem last_b112 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 375)
      [0x75, 0x24] (t_b112 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x24])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 375) 5 0x24))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 375) 5 0x24))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 117) (fall := place_decfloat.blockAddr code 113) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b113_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))))

theorem instr_b113_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 113)) (place_decfloat.pc code 376)
      [0x41, 0x83, 0xFA, 0x1A] (o_b113_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 377) := by
  have f0 := (spec_4183FA1A (place_decfloat.pc code 376)).facts
  have r0 := (spec_4183FA1A (place_decfloat.pc code 376)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 377) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b113 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 116, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 114, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b113 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 377)
      [0x7E, 0x0E] (t_b113 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x0E])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 377) 14 0xe))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 377) 14 0xe))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 116) (fall := place_decfloat.blockAddr code 114) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b114_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 378) (movsxdR64R32Effect (π.pc code 378) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 378) (fun s => s.RIP = (π.pc code 378)) (movsxdR64R32Effect (π.pc code 378) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b114_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 114)) (place_decfloat.pc code 378)
      [0x49, 0x63, 0xC4] (o_b114_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 379) := by
  have f0 := (spec_4963C4 (place_decfloat.pc code 378)).facts
  have r0 := (spec_4963C4 (place_decfloat.pc code 378)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 379) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b114_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 379) (cmpMImm8Effect (π.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11) (EffectPart.reads (.flag .CF) [.gpr 4, .gpr 0] []) (.flag .CF)) #v[4, 55]
    (.letOp (n := 58) (.out (π.pc code 379) (cmpMImm8Effect (π.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 0] []) (.flag .ZF)) #v[4, 55]
    (.letOp (n := 59) (.exec (π.pc code 379) (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 379) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 55]
    (.nil)))

theorem instr_b114_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 379)
      [0x83, 0x7C, 0x84, 0x60, 0x11] (o_b114_1 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)] (place_decfloat.pc code 380) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 379) (ForAllInputs (DataLoadPre (place_decfloat.pc code 379) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((place_decfloat.pc code 379) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (place_decfloat.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11)
      [.gpr 4, .gpr 0] [] [.flags, .rip] :=
    ((cmpMImm8Effect32_footprint (place_decfloat.pc code 379) 5 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x7C, 0x84, 0x60, 0x11]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data (place_decfloat.pc code 379) (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x11)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data (place_decfloat.pc code 379) (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x11)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)]) (p' := place_decfloat.pc code 380) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b114 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 121, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)] 61⟩ ⟨.local 115, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)] 61⟩))

theorem last_b114 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)] (place_decfloat.pc code 380)
      [0x77, 0x3B] (t_b114 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x3B])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 380) 7 0x3b))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 380) 7 0x3b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 121) (fall := place_decfloat.blockAddr code 115) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b115 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 381) (leaR32Effect (π.pc code 381) 4 9 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 13] []) (.reg (.gpr 9))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 381) (fun s => s.RIP = (π.pc code 381)) (leaR32Effect (π.pc code 381) 4 9 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 116, RegMap.args [(4, 4), (5, 5), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13)] 57⟩)))

theorem last_b115 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 115)) (place_decfloat.pc code 381)
      [0x45, 0x8D, 0x4D, 0xFF] (t_b115 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 381) (fun s => s.RIP = (place_decfloat.pc code 381)) (leaR32Effect (place_decfloat.pc code 381) 4 9 (.base 13 (.d8 0xff)))
      [.gpr 13] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 381) 4 9 (.base 13 (.d8 0xff))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x4D, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 381) 0x45 (by kernel_decide) 1 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 381) 0x45 (by kernel_decide) 1 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := (place_decfloat.pc code 382)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b116_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 382) (movR32R32Effect (π.pc code 382) 3 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (movR32R32Effect (π.pc code 382) 3 7 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b116_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 116)) (place_decfloat.pc code 382)
      [0x44, 0x89, 0xCF] (o_b116_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 383) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 382) (fun s => s.RIP = (place_decfloat.pc code 382)) (movR32R32Effect (place_decfloat.pc code 382) 3 7 9)
      [.gpr 9] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 382) 3 7 9).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xCF]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 382) 0x44 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 382) 0x44 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 383) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b116_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 383) (subR32Imm8Effect (π.pc code 383) 3 5 0x1d) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 383) (fun s => s.RIP = (π.pc code 383)) (subR32Imm8Effect (π.pc code 383) 3 5 0x1d) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b116_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 383)
      [0x83, 0xED, 0x1D] (o_b116_1 place_decfloat)
      rmap%[(4, 4), (5, 57), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 384) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 383) (fun s => s.RIP = (place_decfloat.pc code 383)) (subR32Imm8Effect (place_decfloat.pc code 383) 3 5 0x1d)
      [.gpr 5] [] [.reg 5, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_decfloat.pc code 383) 3 5 0x1d).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xED, 0x1D]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place_decfloat.pc code 383) 0xed 0x1d (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place_decfloat.pc code 383) 0xed 0x1d (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 57), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 384) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b116_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 384) (xorR32R32Effect (π.pc code 384) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 384) (fun s => s.RIP = (π.pc code 384)) (xorR32R32Effect (π.pc code 384) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b116_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (5, 57), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 384)
      [0x31, 0xC0] (o_b116_2 place_decfloat)
      rmap%[(0, 59), (4, 4), (5, 57), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 385) := by
  have f2 := (spec_31C0 (place_decfloat.pc code 384)).facts
  have r2 := (spec_31C0 (place_decfloat.pc code 384)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (4, 4), (5, 57), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 385) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b116_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 385) (andR32Imm32Effect (π.pc code 385) 6 7 0x7ff) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (andR32Imm32Effect (π.pc code 385) 6 7 0x7ff) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b116_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (4, 4), (5, 57), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 385)
      [0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (o_b116_3 place_decfloat)
      rmap%[(0, 59), (4, 4), (5, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 386) := by
  have f3 := (spec_81E7FF070000 (place_decfloat.pc code 385)).facts
  have r3 := (spec_81E7FF070000 (place_decfloat.pc code 385)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (4, 4), (5, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 386) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b116 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 106, RegMap.args [(0, 59), (4, 4), (5, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 63⟩)

theorem last_b116 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 59), (4, 4), (5, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 386)
      [0xEB, 0x80] (t_b116 place_decfloat) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x80])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 386) 0x80 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 386) 0x80 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 106) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b117_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 387) (subR32Imm8Effect (π.pc code 387) 4 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 387) (fun s => s.RIP = (π.pc code 387)) (subR32Imm8Effect (π.pc code 387) 4 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b117_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 117)) (place_decfloat.pc code 387)
      [0x41, 0x83, 0xEC, 0x01] (o_b117_0 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 10), (11, 11), (12, 55), (13, 13)] (place_decfloat.pc code 388) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 387) (fun s => s.RIP = (place_decfloat.pc code 387)) (subR32Imm8Effect (place_decfloat.pc code 387) 4 12 0x1)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_decfloat.pc code 387) 4 12 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xEC, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_rex_effect_step (place_decfloat.pc code 387) 0x41 0xec 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_rex_effect_exact (place_decfloat.pc code 387) 0x41 0xec 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 10), (11, 11), (12, 55), (13, 13)]) (p' := place_decfloat.pc code 388) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b117_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 388) (addR32Imm8Effect (π.pc code 388) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 388) (fun s => s.RIP = (π.pc code 388)) (addR32Imm8Effect (π.pc code 388) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b117_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 10), (11, 11), (12, 55), (13, 13)] (place_decfloat.pc code 388)
      [0x41, 0x83, 0xC2, 0x09] (o_b117_1 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 55), (13, 13)] (place_decfloat.pc code 389) := by
  have f1 := (spec_4183C209 (place_decfloat.pc code 388)).facts
  have r1 := (spec_4183C209 (place_decfloat.pc code 388)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 55), (13, 13)]) (p' := place_decfloat.pc code 389) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b117_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 389) (andR32Imm32Effect (π.pc code 389) 7 12 0x7ff) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 389) (fun s => s.RIP = (π.pc code 389)) (andR32Imm32Effect (π.pc code 389) 7 12 0x7ff) (Reg.operands [.gpr 12] [])) #v[55]
    (.nil))

theorem instr_b117_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 55), (13, 13)] (place_decfloat.pc code 389)
      [0x41, 0x81, 0xE4, 0xFF, 0x07, 0x00, 0x00] (o_b117_2 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13)] (place_decfloat.pc code 390) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 389) (fun s => s.RIP = (place_decfloat.pc code 389)) (andR32Imm32Effect (place_decfloat.pc code 389) 7 12 0x7ff)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((andR32Imm32Effect_footprint (place_decfloat.pc code 389) 7 12 0x7ff).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE4, 0xFF, 0x07, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step (place_decfloat.pc code 389) 0x41 0xe4 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact (place_decfloat.pc code 389) 0x41 0xe4 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13)]) (p' := place_decfloat.pc code 390) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b117_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 390) (cmpR32R32Effect (π.pc code 390) 3 13 12) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 12] []) (.flag .ZF)) #v[13, 59]
    (.letOp (n := 62) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (cmpR32R32Effect (π.pc code 390) 3 13 12) (Reg.operands [.gpr 13, .gpr 12] [])) #v[13, 59]
    (.nil))

theorem instr_b117_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13)] (place_decfloat.pc code 390)
      [0x45, 0x39, 0xE5] (o_b117_3 place_decfloat)
      rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)] (place_decfloat.pc code 391) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 390) (fun s => s.RIP = (place_decfloat.pc code 390)) (cmpR32R32Effect (place_decfloat.pc code 390) 3 13 12)
      [.gpr 13, .gpr 12] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 390) 3 13 12).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xE5]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 390) 0x45 0xe5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 390) 0x45 0xe5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)]) (p' := place_decfloat.pc code 391) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b117 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 122, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)] 64⟩ ⟨.local 118, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)] 64⟩))

theorem last_b117 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)] (place_decfloat.pc code 391)
      [0x74, 0x1D] (t_b117 place_decfloat) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1D])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 391) 4 0x1d))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 391) 4 0x1d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 122) (fall := place_decfloat.blockAddr code 118) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b118_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 392) (movsxdR64R32Effect (π.pc code 392) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (movsxdR64R32Effect (π.pc code 392) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b118_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 118)) (place_decfloat.pc code 392)
      [0x49, 0x63, 0xD4] (o_b118_0 place_decfloat)
      rmap%[(0, 0), (2, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 393) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 392) (fun s => s.RIP = (place_decfloat.pc code 392)) (movsxdR64R32Effect (place_decfloat.pc code 392) 3 2 12)
      [.gpr 12] [] [.reg 2, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 392) 3 2 12).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xD4]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 392) 0x49 (by kernel_decide) 0xd4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 392) 0x49 (by kernel_decide) 0xd4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 393) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b118 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.exec (π.pc code 393) (ForAllInputs (DataStorePre (π.pc code 393) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x60)) s ((π.pc code 393) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 393) 0 (.sib 4 (some 2) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 2] [])) #v[0, 4, 55]
    (.terminate (.br ⟨.local 119, RegMap.args [(0, 0), (2, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)] 58⟩))

theorem last_b118 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (2, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)] (place_decfloat.pc code 393)
      [0x89, 0x44, 0x94, 0x60] (t_b118 place_decfloat) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 393) (ForAllInputs (DataStorePre (place_decfloat.pc code 393) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x60)) s ((place_decfloat.pc code 393) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_decfloat.pc code 393) 0 (.sib 4 (some 2) 2 (.d8 0x60)))
      [.gpr 0, .gpr 4, .gpr 2] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_decfloat.pc code 393) 0 (.sib 4 (some 2) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x94, 0x60]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_decfloat.pc code 393) 0 (.sib 4 (some 2) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_decfloat.pc code 393) 0 (.sib 4 (some 2) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 57) (InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 0), (2, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)]) (p' := (place_decfloat.pc code 394)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b119_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 394) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 394) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 394) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 394) (fun s => s.RIP = (π.pc code 394)) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))))

theorem instr_b119_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 119)) (place_decfloat.pc code 394)
      [0x41, 0x83, 0xFA, 0x1A] (o_b119_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 395) := by
  have f0 := (spec_4183FA1A (place_decfloat.pc code 394)).facts
  have r0 := (spec_4183FA1A (place_decfloat.pc code 394)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 395) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b119 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 115, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 120, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b119 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 395)
      [0x7E, 0xCB] (t_b119 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0xCB])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 395) 14 0xcb))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 395) 14 0xcb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 115) (fall := place_decfloat.blockAddr code 120) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b120_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 4 10 0x1b) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (cmpR32Imm8Effect (π.pc code 396) 4 10 0x1b) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b120_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 120)) (place_decfloat.pc code 396)
      [0x41, 0x83, 0xFA, 0x1B] (o_b120_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 397) := by
  have f0 := (spec_4183FA1B (place_decfloat.pc code 396)).facts
  have r0 := (spec_4183FA1B (place_decfloat.pc code 396)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)]) (p' := place_decfloat.pc code 397) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b120 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 114, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 121, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))

theorem last_b120 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 397)
      [0x74, 0xBB] (t_b120 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xBB])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 397) 4 0xbb))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 397) 4 0xbb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 114) (fall := place_decfloat.blockAddr code 121) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b121_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 398) (leaR32Effect (π.pc code 398) 5 15 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 12] []) (.reg (.gpr 15))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (leaR32Effect (π.pc code 398) 5 15 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b121_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 121)) (place_decfloat.pc code 398)
      [0x45, 0x8D, 0x7C, 0x24, 0x01] (o_b121_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 55)] (place_decfloat.pc code 399) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 398) (fun s => s.RIP = (place_decfloat.pc code 398)) (leaR32Effect (place_decfloat.pc code 398) 5 15 (.sib 12 none 0 (.d8 0x1)))
      [.gpr 12] [] [.reg 15, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 398) 5 15 (.sib 12 none 0 (.d8 0x1))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x7C, 0x24, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 398) 0x45 (by kernel_decide) 7 (.sib 12 none 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 398) 0x45 (by kernel_decide) 7 (.sib 12 none 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 55)]) (p' := place_decfloat.pc code 399) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b121 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 164, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 55)] 57⟩)

theorem last_b121 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 55)] (place_decfloat.pc code 399)
      [0xE9, 0xE4, 0x02, 0x00, 0x00] (t_b121 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xE4, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 399) 0x2e4 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 399) 0x2e4 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 164) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.decfloat
