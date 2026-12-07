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

private theorem spec_81E1FF070000 (p : BitVec 64) :
    EngineSpec p [0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 6 1 0x7ff)
      [.gpr 1] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step p 0xe1 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact p 0xe1 0x7ff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 6 1 0x7ff).facts pre_rip)

private theorem spec_8B748C60 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x74, 0x8C, 0x60] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect p 6 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 4, .gpr 1] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x74, 0x8C, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 6 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_89748C60 (p : BitVec 64) :
    EngineSpec p [0x89, 0x74, 0x8C, 0x60] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect p 6 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 6, .gpr 4, .gpr 1] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x74, 0x8C, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 6 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 6 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4539EC (p : BitVec 64) :
    EngineSpec p [0x45, 0x39, 0xEC] (fun s => s.RIP = p) (cmpR32R32Effect p 3 12 13)
      [.gpr 12, .gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xEC]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x45 0xec (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x45 0xec (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 12 13).facts pre_rip)

private theorem spec_4963C4 (p : BitVec 64) :
    EngineSpec p [0x49, 0x63, 0xC4] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 0 12)
      [.gpr 12] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x49 (by kernel_decide) 0xc4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x49 (by kernel_decide) 0xc4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 0 12).facts pre_rip)

private theorem spec_4181E7FF070000 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 7 15 0x7ff)
      [.gpr 15] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step p 0x41 0xe7 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact p 0x41 0xe7 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 7 15 0x7ff).facts pre_rip)

private theorem spec_8B448460 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x44, 0x84, 0x60] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect p 0 (.sib 4 (some 0) 2 (.d8 0x60)))
      [.gpr 4, .gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x44, 0x84, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.sib 4 (some 0) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_48890424 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x04, 0x24] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 8)) (movM64R64Effect p 0 (.sib 4 none 0 .none))
      [.gpr 0, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x04, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_B840000000 (p : BitVec 64) :
    EngineSpec p [0xB8, 0x40, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 0 0x40)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x40, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xb8 (by kernel_decide) 0x40) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xb8 (by kernel_decide) 0x40) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 0 0x40).facts pre_rip)

private theorem spec_BF7F000000 (p : BitVec 64) :
    EngineSpec p [0xBF, 0x7F, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 7 0x7f)
      [] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x7F, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbf (by kernel_decide) 0x7f) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbf (by kernel_decide) 0x7f) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 7 0x7f).facts pre_rip)

private theorem spec_29C8 (p : BitVec 64) :
    EngineSpec p [0x29, 0xC8] (fun s => s.RIP = p) (subR32R32Effect p 2 0 1)
      [.gpr 0, .gpr 1] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step p 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact p 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR32R32Effect_footprint p 2 0 1).facts pre_rip)

private theorem spec_F20F11442410 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (p + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect p 6 0 (.sib 4 none 0 (.d8 0x10)))
      [.xmm 0, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data p 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data p 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsdM64XmmEffect_footprint p 6 0 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_25FF070000 (p : BitVec 64) :
    EngineSpec p [0x25, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andEaxImm32Effect p 0x7ff)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step p 0x7ff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact p 0x7ff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andEaxImm32Effect_footprint p 0x7ff).facts pre_rip)

private theorem spec_4439E8 (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xE8] (fun s => s.RIP = p) (cmpR32R32Effect p 3 0 13)
      [.gpr 0, .gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xE8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 0 13).facts pre_rip)

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_418D442404 (p : BitVec 64) :
    EngineSpec p [0x41, 0x8D, 0x44, 0x24, 0x04] (fun s => s.RIP = p) (leaR32Effect p 5 0 (.sib 12 none 0 (.d8 0x4)))
      [.gpr 12] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x44, 0x24, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 5 0 (.sib 12 none 0 (.d8 0x4))).facts pre_rip)

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_F20F2A442454 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54] (FpMasked (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s (p + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect p 6 0 (.sib 4 none 0 (.d8 0x54)))
      [.xmm 0, .mxcsr, .gpr 4] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_effect_step_data p 0 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_effect_exact_data p 0 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cvtsi2sdXmmM32Effect_footprint p 6 0 (.sib 4 none 0 (.d8 0x54))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))

private theorem spec_4181E5FF070000 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 7 13 0x7ff)
      [.gpr 13] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step p 0x41 0xe5 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact p 0x41 0xe5 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 7 13 0x7ff).facts pre_rip)

noncomputable def o_b122_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 400) (leaR32Effect (π.pc code 400) 3 1 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 400) (fun s => s.RIP = (π.pc code 400)) (leaR32Effect (π.pc code 400) 3 1 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b122_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 122)) (place_decfloat.pc code 400)
      [0x8D, 0x4A, 0xFF] (o_b122_0 place_decfloat)
      rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12)] (place_decfloat.pc code 401) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 400) (fun s => s.RIP = (place_decfloat.pc code 400)) (leaR32Effect (place_decfloat.pc code 400) 3 1 (.base 2 (.d8 0xff)))
      [.gpr 2] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 400) 3 1 (.base 2 (.d8 0xff))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x4A, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 400) 1 (.base 2 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 400) 1 (.base 2 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12)]) (p' := place_decfloat.pc code 401) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 401) (movsxdR64R32Effect (π.pc code 401) 3 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (movsxdR64R32Effect (π.pc code 401) 3 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b122_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12)] (place_decfloat.pc code 401)
      [0x48, 0x63, 0xFA] (o_b122_1 place_decfloat)
      rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12)] (place_decfloat.pc code 402) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 401) (fun s => s.RIP = (place_decfloat.pc code 401)) (movsxdR64R32Effect (place_decfloat.pc code 401) 3 7 2)
      [.gpr 2] [] [.reg 7, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 401) 3 7 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xFA]) f1
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 401) 0x48 (by kernel_decide) 0xfa (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 401) 0x48 (by kernel_decide) 0xfa (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12)]) (p' := place_decfloat.pc code 402) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 402) (movR32R32Effect (π.pc code 402) 3 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 402) (fun s => s.RIP = (π.pc code 402)) (movR32R32Effect (π.pc code 402) 3 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b122_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12)] (place_decfloat.pc code 402)
      [0x41, 0x89, 0xD5] (o_b122_2 place_decfloat)
      rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 403) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 402) (fun s => s.RIP = (place_decfloat.pc code 402)) (movR32R32Effect (place_decfloat.pc code 402) 3 13 2)
      [.gpr 2] [] [.reg 13, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 402) 3 13 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xD5]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 402) 0x41 0xd5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 402) 0x41 0xd5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)]) (p' := place_decfloat.pc code 403) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 403) (andR32Imm32Effect (π.pc code 403) 6 1 0x7ff) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 403) (fun s => s.RIP = (π.pc code 403)) (andR32Imm32Effect (π.pc code 403) 6 1 0x7ff) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b122_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 403)
      [0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00] (o_b122_3 place_decfloat)
      rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 404) := by
  have f3 := (spec_81E1FF070000 (place_decfloat.pc code 403)).facts
  have r3 := (spec_81E1FF070000 (place_decfloat.pc code 403)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)]) (p' := place_decfloat.pc code 404) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 404) (movR32M32LowEffect (π.pc code 404) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4, .gpr 1] []) (.reg (.gpr 6))) #v[4, 61]
    (.letOp (n := 64) (.exec (π.pc code 404) (ForAllInputs (DataLoadPre (π.pc code 404) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 404) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 404) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 1] [])) #v[4, 61]
    (.nil))

theorem instr_b122_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 404)
      [0x8B, 0x74, 0x8C, 0x60] (o_b122_4 place_decfloat)
      rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 63), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 405) := by
  have f4 := (spec_8B748C60 (place_decfloat.pc code 404)).facts
  have r4 := (spec_8B748C60 (place_decfloat.pc code 404)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 63), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)]) (p' := place_decfloat.pc code 405) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 405) (orR32M32Effect (π.pc code 405) 4 6 (.sib 4 (some 7) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 4, .gpr 7] []) (.reg (.gpr 6))) #v[63, 4, 57]
    (.letOp (n := 66) (.exec (π.pc code 405) (ForAllInputs (DataLoadPre (π.pc code 405) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((π.pc code 405) + BitVec.ofNat 64 4)) 4)) (orR32M32Effect (π.pc code 405) 4 6 (.sib 4 (some 7) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 7] [])) #v[63, 4, 57]
    (.nil))

theorem instr_b122_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 63), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 405)
      [0x0B, 0x74, 0xBC, 0x60] (o_b122_5 place_decfloat)
      rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 406) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 405) (ForAllInputs (DataLoadPre (place_decfloat.pc code 405) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((place_decfloat.pc code 405) + BitVec.ofNat 64 4)) 4)) (orR32M32Effect (place_decfloat.pc code 405) 4 6 (.sib 4 (some 7) 2 (.d8 0x60)))
      [.gpr 6, .gpr 4, .gpr 7] [] [.reg 6, .flags, .rip] :=
    ((orR32M32Effect_footprint (place_decfloat.pc code 405) 4 6 (.sib 4 (some 7) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0B, 0x74, 0xBC, 0x60]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (or_r32_m32_effect_step_data (place_decfloat.pc code 405) 6 (.sib 4 (some 7) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (or_r32_m32_effect_exact_data (place_decfloat.pc code 405) 6 (.sib 4 (some 7) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)]) (p' := place_decfloat.pc code 406) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 406) (ForAllInputs (DataStorePre (π.pc code 406) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 406) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 406) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 1] [])) #v[65, 4, 61]
    (.nil)

theorem instr_b122_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 406)
      [0x89, 0x74, 0x8C, 0x60] (o_b122_6 place_decfloat)
      rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 407) := by
  have f6 := (spec_89748C60 (place_decfloat.pc code 406)).facts
  have r6 := (spec_89748C60 (place_decfloat.pc code 406)).run cm blockCode
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)]) (p' := place_decfloat.pc code 407) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b122 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .terminate (.br ⟨.local 118, RegMap.args [(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] 68⟩)

theorem last_b122 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] (place_decfloat.pc code 407)
      [0xEB, 0xC6] (t_b122 place_decfloat) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xC6])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 407) 0xc6 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 407) 0xc6 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 68) r7 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 118) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b123_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 408) (cmpR32R32Effect (π.pc code 408) 3 12 13) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 13] []) (.flag .ZF)) #v[12, 13]
    (.letOp (n := 56) (.exec (π.pc code 408) (fun s => s.RIP = (π.pc code 408)) (cmpR32R32Effect (π.pc code 408) 3 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[12, 13]
    (.nil))

theorem instr_b123_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 123)) (place_decfloat.pc code 408)
      [0x45, 0x39, 0xEC] (o_b123_0 place_decfloat)
      rmap%[(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 409) := by
  have f0 := (spec_4539EC (place_decfloat.pc code 408)).facts
  have r0 := (spec_4539EC (place_decfloat.pc code 408)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 409) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b123 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 152, RegMap.args [(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 124, RegMap.args [(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b123 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 409)
      [0x0F, 0x84, 0xDA, 0x01, 0x00, 0x00] (t_b123 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xDA, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 409) 4 0x1da))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 409) 4 0x1da))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 152) (fall := place_decfloat.blockAddr code 124) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b124_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 410) (movsxdR64R32Effect (π.pc code 410) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 410) (fun s => s.RIP = (π.pc code 410)) (movsxdR64R32Effect (π.pc code 410) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b124_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 124)) (place_decfloat.pc code 410)
      [0x49, 0x63, 0xC4] (o_b124_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (12, 12), (15, 15)] (place_decfloat.pc code 411) := by
  have f0 := (spec_4963C4 (place_decfloat.pc code 410)).facts
  have r0 := (spec_4963C4 (place_decfloat.pc code 410)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (12, 12), (15, 15)]) (p' := place_decfloat.pc code 411) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b124_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 411) (fun s => s.RIP = (π.pc code 411)) (andR32Imm32Effect (π.pc code 411) 7 15 0x7ff) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil)

theorem instr_b124_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (12, 12), (15, 15)] (place_decfloat.pc code 411)
      [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (o_b124_1 place_decfloat)
      rmap%[(0, 55), (4, 4), (12, 12)] (place_decfloat.pc code 412) := by
  have f1 := (spec_4181E7FF070000 (place_decfloat.pc code 411)).facts
  have r1 := (spec_4181E7FF070000 (place_decfloat.pc code 411)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (4, 4), (12, 12)]) (p' := place_decfloat.pc code 412) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b124_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 412) (movR32M32LowEffect (π.pc code 412) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 55]
    (.letOp (n := 59) (.exec (π.pc code 412) (ForAllInputs (DataLoadPre (π.pc code 412) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 412) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 412) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 55]
    (.nil))

theorem instr_b124_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (12, 12)] (place_decfloat.pc code 412)
      [0x8B, 0x44, 0x84, 0x60] (o_b124_2 place_decfloat)
      rmap%[(0, 58), (4, 4), (12, 12)] (place_decfloat.pc code 413) := by
  have f2 := (spec_8B448460 (place_decfloat.pc code 412)).facts
  have r2 := (spec_8B448460 (place_decfloat.pc code 412)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (4, 4), (12, 12)]) (p' := place_decfloat.pc code 413) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b124_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 413) (ForAllInputs (DataStorePre (π.pc code 413) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 413) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 413) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[58, 4]
    (.nil)

theorem instr_b124_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 58), (4, 4), (12, 12)] (place_decfloat.pc code 413)
      [0x48, 0x89, 0x04, 0x24] (o_b124_3 place_decfloat)
      rmap%[(0, 58), (4, 4), (12, 12)] (place_decfloat.pc code 414) := by
  have f3 := (spec_48890424 (place_decfloat.pc code 413)).facts
  have r3 := (spec_48890424 (place_decfloat.pc code 413)).run cm blockCode
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 58), (4, 4), (12, 12)]) (p' := place_decfloat.pc code 414) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b124 (π : Placement) : Body LinuxUser.KernelData 61 :=
  cutBlock (π.pc code 414)

theorem last_b124 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 58), (4, 4), (12, 12)] (place_decfloat.pc code 414)
      [0xDF, 0x2C, 0x24] (t_b124 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b125_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 415) (ForAllInputs (DataLoadPre (π.pc code 415) (fun s => AddrMode.addr (.sib 4 (some 15) 2 (.d8 0x60)) s ((π.pc code 415) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 415) 0 (.sib 4 (some 15) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil)

theorem instr_b125_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 125)) (place_decfloat.pc code 415)
      [0x42, 0x8B, 0x44, 0xBC, 0x60] (o_b125_0 place_decfloat)
      rmap%[(4, 4), (15, 15)] (place_decfloat.pc code 416) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 415) (ForAllInputs (DataLoadPre (place_decfloat.pc code 415) (fun s => AddrMode.addr (.sib 4 (some 15) 2 (.d8 0x60)) s ((place_decfloat.pc code 415) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_decfloat.pc code 415) 0 (.sib 4 (some 15) 2 (.d8 0x60)))
      [.gpr 4, .gpr 15] [] [.reg 0, .rip] :=
    ((movR32M32Effect_footprint (place_decfloat.pc code 415) 0 (.sib 4 (some 15) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x42, 0x8B, 0x44, 0xBC, 0x60]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_decfloat.pc code 415) 0x42 (by kernel_decide) 0 (.sib 4 (some 15) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_decfloat.pc code 415) 0x42 (by kernel_decide) 0 (.sib 4 (some 15) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4), (15, 15)]) (p' := place_decfloat.pc code 416) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b125 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 416)

theorem last_b125 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (15, 15)] (place_decfloat.pc code 416)
      [0xD8, 0x0D, 0xED, 0x63, 0x00, 0x00] (t_b125 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b126_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 417) (ForAllInputs (DataLoadPre (π.pc code 417) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 417) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 417) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.nil)

theorem instr_b126_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 126)) (place_decfloat.pc code 417)
      [0x8B, 0x44, 0x84, 0x60] (o_b126_0 place_decfloat)
      rmap%[(4, 4)] (place_decfloat.pc code 418) := by
  have f0 := (spec_8B448460 (place_decfloat.pc code 417)).facts
  have r0 := (spec_8B448460 (place_decfloat.pc code 417)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4)]) (p' := place_decfloat.pc code 418) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b126 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 418)

theorem last_b126 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4)] (place_decfloat.pc code 418)
      [0xD8, 0x0D, 0xC7, 0x63, 0x00, 0x00] (t_b126 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b127 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 419) (ForAllInputs (DataStorePre (π.pc code 419) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 419) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 419) 7 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 128, RegMap.args [(1, 1), (4, 4)] 56⟩))

theorem last_b127 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 127)) (place_decfloat.pc code 419)
      [0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00] (t_b127 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 419) (ForAllInputs (DataStorePre (place_decfloat.pc code 419) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_decfloat.pc code 419) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (place_decfloat.pc code 419) 7 (.sib 4 none 0 .none) 0x0)
      [.gpr 4] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_decfloat.pc code 419) 7 (.sib 4 none 0 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_decfloat.pc code 419) (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_decfloat.pc code 419) (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(1, 1), (4, 4)]) (p' := (place_decfloat.pc code 420)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b128_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 420) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 420) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 420) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))))

theorem instr_b128_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 128)) (place_decfloat.pc code 420)
      [0x83, 0xF9, 0x3F] (o_b128_0 place_decfloat)
      rmap%[(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 421) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 420) (fun s => s.RIP = (place_decfloat.pc code 420)) (cmpR32Imm8Effect (place_decfloat.pc code 420) 3 1 0x3f)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 420) 3 1 0x3f).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF9, 0x3F]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 420) 0xf9 0x3f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 420) 0xf9 0x3f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 421) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b128 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 180, RegMap.args [(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 129, RegMap.args [(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b128 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 421)
      [0x0F, 0x8F, 0xF0, 0x02, 0x00, 0x00] (t_b128 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xF0, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 421) 15 0x2f0))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 421) 15 0x2f0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 180) (fall := place_decfloat.blockAddr code 129) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b129_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 422) (movR32Imm32Effect (π.pc code 422) 5 0 0x40) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 422) (fun s => s.RIP = (π.pc code 422)) (movR32Imm32Effect (π.pc code 422) 5 0 0x40) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b129_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 129)) (place_decfloat.pc code 422)
      [0xB8, 0x40, 0x00, 0x00, 0x00] (o_b129_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (4, 4)] (place_decfloat.pc code 423) := by
  have f0 := (spec_B840000000 (place_decfloat.pc code 422)).facts
  have r0 := (spec_B840000000 (place_decfloat.pc code 422)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (4, 4)]) (p' := place_decfloat.pc code 423) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b129_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 423) (movR32Imm32Effect (π.pc code 423) 5 7 0x7f) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (movR32Imm32Effect (π.pc code 423) 5 7 0x7f) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b129_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4)] (place_decfloat.pc code 423)
      [0xBF, 0x7F, 0x00, 0x00, 0x00] (o_b129_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (4, 4), (7, 57)] (place_decfloat.pc code 424) := by
  have f1 := (spec_BF7F000000 (place_decfloat.pc code 423)).facts
  have r1 := (spec_BF7F000000 (place_decfloat.pc code 423)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (7, 57)]) (p' := place_decfloat.pc code 424) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b129_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 424) (subR32R32Effect (π.pc code 424) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 1]
    (.letOp (n := 60) (.exec (π.pc code 424) (fun s => s.RIP = (π.pc code 424)) (subR32R32Effect (π.pc code 424) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 1]
    (.nil))

theorem instr_b129_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4), (7, 57)] (place_decfloat.pc code 424)
      [0x29, 0xC8] (o_b129_2 place_decfloat)
      rmap%[(0, 59), (1, 1), (4, 4), (7, 57)] (place_decfloat.pc code 425) := by
  have f2 := (spec_29C8 (place_decfloat.pc code 424)).facts
  have r2 := (spec_29C8 (place_decfloat.pc code 424)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (4, 4), (7, 57)]) (p' := place_decfloat.pc code 425) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b129_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 425) (fun s => s.RIP = (π.pc code 425)) (subR32R32Effect (π.pc code 425) 2 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[57, 1]
    (.nil)

theorem instr_b129_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (4, 4), (7, 57)] (place_decfloat.pc code 425)
      [0x29, 0xCF] (o_b129_3 place_decfloat)
      rmap%[(0, 59), (1, 1), (4, 4)] (place_decfloat.pc code 426) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 425) (fun s => s.RIP = (place_decfloat.pc code 425)) (subR32R32Effect (place_decfloat.pc code 425) 2 7 1)
      [.gpr 7, .gpr 1] [] [.reg 7, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_decfloat.pc code 425) 2 7 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xCF]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_decfloat.pc code 425) 0xcf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_decfloat.pc code 425) 0xcf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 59), (1, 1), (4, 4)]) (p' := place_decfloat.pc code 426) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b129 (π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.exec (π.pc code 426) (fun s => s.RIP = (π.pc code 426)) (movR32R32Effect (π.pc code 426) 2 3 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.terminate (.br ⟨.local 130, RegMap.args [(0, 59), (1, 1), (4, 4)] 63⟩))

theorem last_b129 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 59), (1, 1), (4, 4)] (place_decfloat.pc code 426)
      [0x89, 0xC3] (t_b129 place_decfloat) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 426) (fun s => s.RIP = (place_decfloat.pc code 426)) (movR32R32Effect (place_decfloat.pc code 426) 2 3 0)
      [.gpr 0] [] [.reg 3, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 426) 2 3 0).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC3]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_decfloat.pc code 426) 0xc3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_decfloat.pc code 426) 0xc3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 62) (InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (4, 4)]) (p' := (place_decfloat.pc code 427)) f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 63) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b130_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 427) (ForAllInputs (DataLoadPre (π.pc code 427) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 427) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 427) 8 0 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b130_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 130)) (place_decfloat.pc code 427)
      [0xF2, 0x0F, 0x10, 0x05, 0xA9, 0x63, 0x00, 0x00] (o_b130_0 place_decfloat)
      rmap%[(1, 1), (4, 4)] (place_decfloat.pc code 428) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 427) (ForAllInputs (DataLoadPre (place_decfloat.pc code 427) (fun s => AddrMode.addr (.rip (place_decfloat.rel32 code 12)) s ((place_decfloat.pc code 427) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_decfloat.pc code 427) 8 0 (.rip (place_decfloat.rel32 code 12)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place_decfloat.pc code 427) 8 0 (.rip (place_decfloat.rel32 code 12))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0xA9, 0x63, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_decfloat.pc code 427) 0 (.rip (place_decfloat.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_decfloat.pc code 427) 0 (.rip (place_decfloat.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (4, 4)]) (p' := place_decfloat.pc code 428) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b130_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 428) (ForAllInputs (DataStorePre (π.pc code 428) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 428) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 428) 1 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.nil)

theorem instr_b130_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (4, 4)] (place_decfloat.pc code 428)
      [0x89, 0x4C, 0x24, 0x5C] (o_b130_1 place_decfloat)
      rmap%[(1, 1), (4, 4)] (place_decfloat.pc code 429) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 428) (ForAllInputs (DataStorePre (place_decfloat.pc code 428) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((place_decfloat.pc code 428) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_decfloat.pc code 428) 1 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_decfloat.pc code 428) 1 (.sib 4 none 0 (.d8 0x5c))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x4C, 0x24, 0x5C]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_decfloat.pc code 428) 1 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_decfloat.pc code 428) 1 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (4, 4)]) (p' := place_decfloat.pc code 429) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b130 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 429)

theorem last_b130 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 1), (4, 4)] (place_decfloat.pc code 429)
      [0xDB, 0x7C, 0x24, 0x30] (t_b130 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b131 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 430)

theorem last_b131 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 131)) (place_decfloat.pc code 430)
      [0xDB, 0x6C, 0x24, 0x30] (t_b131 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b132_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 431) (ForAllInputs (DataLoadPre (π.pc code 431) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 431) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 431) 8 0 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b132_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 132)) (place_decfloat.pc code 431)
      [0xF2, 0x0F, 0x10, 0x05, 0x70, 0x63, 0x00, 0x00] (o_b132_0 place_decfloat)
      rmap%[(3, 3)] (place_decfloat.pc code 432) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 431) (ForAllInputs (DataLoadPre (place_decfloat.pc code 431) (fun s => AddrMode.addr (.rip (place_decfloat.rel32 code 13)) s ((place_decfloat.pc code 431) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_decfloat.pc code 431) 8 0 (.rip (place_decfloat.rel32 code 13)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place_decfloat.pc code 431) 8 0 (.rip (place_decfloat.rel32 code 13))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0x70, 0x63, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_decfloat.pc code 431) 0 (.rip (place_decfloat.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_decfloat.pc code 431) 0 (.rip (place_decfloat.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(3, 3)]) (p' := place_decfloat.pc code 432) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b132_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (movR32R32Effect (π.pc code 432) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b132_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(3, 3)] (place_decfloat.pc code 432)
      [0x89, 0xDF] (o_b132_1 place_decfloat)
      rmap%[(3, 3)] (place_decfloat.pc code 433) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 432) (fun s => s.RIP = (place_decfloat.pc code 432)) (movR32R32Effect (place_decfloat.pc code 432) 2 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 432) 2 7 3).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xDF]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_decfloat.pc code 432) 0xdf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_decfloat.pc code 432) 0xdf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3)]) (p' := place_decfloat.pc code 433) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b132 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 433)

theorem last_b132 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(3, 3)] (place_decfloat.pc code 433)
      [0xDB, 0x7C, 0x24, 0x50] (t_b132 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b133_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 434) (ForAllInputs (DataStorePre (π.pc code 434) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 434) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 434) 6 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.nil)

theorem instr_b133_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 133)) (place_decfloat.pc code 434)
      [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10] (o_b133_0 place_decfloat)
      rmap%[(4, 4), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_decfloat.pc code 435) := by
  have f0 := (spec_F20F11442410 (place_decfloat.pc code 434)).facts
  have r0 := (spec_F20F11442410 (place_decfloat.pc code 434)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)]) (p' := place_decfloat.pc code 435) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b133_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 435) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 435) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 435) + BitVec.ofNat 64 4)) 8))) (fld64Effect (π.pc code 435) 4 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.nil)

theorem instr_b133_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(4, 4), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_decfloat.pc code 435)
      [0xDD, 0x44, 0x24, 0x10] (o_b133_1 place_decfloat)
      rmap%[(4, 4), (23, 23), (51, 51)] (place_decfloat.pc code 436) := by
  have x1 : EngineSpec (place_decfloat.pc code 435) [0xDD, 0x44, 0x24, 0x10] (X87Guard false (ForAllInputs (DataLoadPre (place_decfloat.pc code 435) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_decfloat.pc code 435) + BitVec.ofNat 64 4)) 8))) (fld64Effect (place_decfloat.pc code 435) 4 (.sib 4 none 0 (.d8 0x10)))
      [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [] [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .ftw, .fsw, .fcc, .fpuPtr, .rip] :=
    (fld64EngineSpec (place_decfloat.pc code 435) [] (.sib 4 none 0 (.d8 0x10)) (by decide) (X87Prefixes.legacy (.sib 4 none 0 (.d8 0x10)) rfl rfl) rfl (by decide) (by decide) (by decide))
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (23, 23), (51, 51)]) (p' := place_decfloat.pc code 436) x1.facts (x1.run cm blockCode) (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b133_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 436) (fun s => s.RIP = (π.pc code 436)) (subR64Imm8Effect (π.pc code 436) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b133_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (23, 23), (51, 51)] (place_decfloat.pc code 436)
      [0x48, 0x83, 0xEC, 0x20] (o_b133_2 place_decfloat)
      rmap%[(23, 23), (51, 51)] (place_decfloat.pc code 437) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 436) (fun s => s.RIP = (place_decfloat.pc code 436)) (subR64Imm8Effect (place_decfloat.pc code 436) 4 0x20)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_decfloat.pc code 436) 4 0x20).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x20]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_decfloat.pc code 436) 0x48 0xec 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_decfloat.pc code 436) 0x48 0xec 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(23, 23), (51, 51)]) (p' := place_decfloat.pc code 437) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b133 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 437)

theorem last_b133 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(23, 23), (51, 51)] (place_decfloat.pc code 437)
      [0xDB, 0x7C, 0x24, 0x10] (t_b133 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b134 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 438)

theorem last_b134 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 134)) (place_decfloat.pc code 438)
      [0xD9, 0xC0] (t_b134 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b135_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 439) (leaR32Effect (π.pc code 439) 5 0 (.sib 12 none 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 439) (fun s => s.RIP = (π.pc code 439)) (leaR32Effect (π.pc code 439) 5 0 (.sib 12 none 0 (.d8 0x3))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b135_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 135)) (place_decfloat.pc code 439)
      [0x41, 0x8D, 0x44, 0x24, 0x03] (o_b135_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)] (place_decfloat.pc code 440) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 439) (fun s => s.RIP = (place_decfloat.pc code 439)) (leaR32Effect (place_decfloat.pc code 439) 5 0 (.sib 12 none 0 (.d8 0x3)))
      [.gpr 12] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 439) 5 0 (.sib 12 none 0 (.d8 0x3))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x44, 0x24, 0x03]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 439) 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 439) 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)]) (p' := place_decfloat.pc code 440) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b135_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 440) (andEaxImm32Effect (π.pc code 440) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 440) (fun s => s.RIP = (π.pc code 440)) (andEaxImm32Effect (π.pc code 440) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b135_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)] (place_decfloat.pc code 440)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b135_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)] (place_decfloat.pc code 441) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 440)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 440)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)]) (p' := place_decfloat.pc code 441) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b135_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 441) (cmpR32R32Effect (π.pc code 441) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 441) (fun s => s.RIP = (π.pc code 441)) (cmpR32R32Effect (π.pc code 441) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.nil))

theorem instr_b135_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)] (place_decfloat.pc code 441)
      [0x44, 0x39, 0xE8] (o_b135_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)] (place_decfloat.pc code 442) := by
  have f2 := (spec_4439E8 (place_decfloat.pc code 441)).facts
  have r2 := (spec_4439E8 (place_decfloat.pc code 441)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)]) (p' := place_decfloat.pc code 442) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b135 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 145, RegMap.args [(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)] 62⟩ ⟨.local 136, RegMap.args [(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)] 62⟩))

theorem last_b135 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)] (place_decfloat.pc code 442)
      [0x74, 0x5A] (t_b135 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x5A])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 442) 4 0x5a))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 442) 4 0x5a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 145) (fall := place_decfloat.blockAddr code 136) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b136_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 443) (movR32M32LowEffect (π.pc code 443) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 0]
    (.letOp (n := 56) (.exec (π.pc code 443) (ForAllInputs (DataLoadPre (π.pc code 443) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 443) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 443) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.nil))

theorem instr_b136_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 136)) (place_decfloat.pc code 443)
      [0x8B, 0x44, 0x84, 0x60] (o_b136_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)] (place_decfloat.pc code 444) := by
  have f0 := (spec_8B448460 (place_decfloat.pc code 443)).facts
  have r0 := (spec_8B448460 (place_decfloat.pc code 443)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)]) (p' := place_decfloat.pc code 444) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b136_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 444) (cmpEaxImm32Effect (π.pc code 444) 0x1dcd64ff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 444) (cmpEaxImm32Effect (π.pc code 444) 0x1dcd64ff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 444) (fun s => s.RIP = (π.pc code 444)) (cmpEaxImm32Effect (π.pc code 444) 0x1dcd64ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil)))

theorem instr_b136_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (23, 23), (39, 39)] (place_decfloat.pc code 444)
      [0x3D, 0xFF, 0x64, 0xCD, 0x1D] (o_b136_1 place_decfloat)
      rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)] (place_decfloat.pc code 445) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 444) (fun s => s.RIP = (place_decfloat.pc code 444)) (cmpEaxImm32Effect (place_decfloat.pc code 444) 0x1dcd64ff)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpEaxImm32Effect_footprint (place_decfloat.pc code 444) 0x1dcd64ff).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x3D, 0xFF, 0x64, 0xCD, 0x1D]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step (place_decfloat.pc code 444) 0x1dcd64ff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact (place_decfloat.pc code 444) 0x1dcd64ff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)]) (p' := place_decfloat.pc code 445) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b136 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 181, RegMap.args [(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)] 61⟩ ⟨.local 137, RegMap.args [(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)] 61⟩))

theorem last_b136 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)] (place_decfloat.pc code 445)
      [0x0F, 0x87, 0x41, 0x02, 0x00, 0x00] (t_b136 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x87, 0x41, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 445) 7 0x241))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 445) 7 0x241))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 181) (fall := place_decfloat.blockAddr code 137) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b137_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 446) (testR32R32Effect (π.pc code 446) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 446) (fun s => s.RIP = (π.pc code 446)) (testR32R32Effect (π.pc code 446) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b137_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 137)) (place_decfloat.pc code 446)
      [0x85, 0xC0] (o_b137_0 place_decfloat)
      rmap%[(0, 0), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 447) := by
  have f0 := (spec_85C0 (place_decfloat.pc code 446)).facts
  have r0 := (spec_85C0 (place_decfloat.pc code 446)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (12, 12), (13, 13), (19, 55)]) (p' := place_decfloat.pc code 447) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b137 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 140, RegMap.args [(0, 0), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 138, RegMap.args [(0, 0), (12, 12), (13, 13), (19, 55)] 58⟩))

theorem last_b137 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (12, 12), (13, 13), (19, 55)] (place_decfloat.pc code 447)
      [0x75, 0x13] (t_b137 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x13])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 447) 5 0x13))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 447) 5 0x13))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 140) (fall := place_decfloat.blockAddr code 138) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b138_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 448) (leaR32Effect (π.pc code 448) 5 0 (.sib 12 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (leaR32Effect (π.pc code 448) 5 0 (.sib 12 none 0 (.d8 0x4))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b138_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 138)) (place_decfloat.pc code 448)
      [0x41, 0x8D, 0x44, 0x24, 0x04] (o_b138_0 place_decfloat)
      rmap%[(0, 55), (12, 12), (13, 13)] (place_decfloat.pc code 449) := by
  have f0 := (spec_418D442404 (place_decfloat.pc code 448)).facts
  have r0 := (spec_418D442404 (place_decfloat.pc code 448)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 449) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b138_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 449) (andEaxImm32Effect (π.pc code 449) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (andEaxImm32Effect (π.pc code 449) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b138_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (12, 12), (13, 13)] (place_decfloat.pc code 449)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b138_1 place_decfloat)
      rmap%[(0, 57), (12, 12), (13, 13)] (place_decfloat.pc code 450) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 449)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 449)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 450) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b138_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 450) (cmpR32R32Effect (π.pc code 450) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 450) (fun s => s.RIP = (π.pc code 450)) (cmpR32R32Effect (π.pc code 450) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.nil))

theorem instr_b138_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (12, 12), (13, 13)] (place_decfloat.pc code 450)
      [0x44, 0x39, 0xE8] (o_b138_2 place_decfloat)
      rmap%[(0, 57), (12, 12), (13, 13), (19, 59)] (place_decfloat.pc code 451) := by
  have f2 := (spec_4439E8 (place_decfloat.pc code 450)).facts
  have r2 := (spec_4439E8 (place_decfloat.pc code 450)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (12, 12), (13, 13), (19, 59)]) (p' := place_decfloat.pc code 451) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b138 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 142, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩ ⟨.local 139, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩))

theorem last_b138 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (12, 12), (13, 13), (19, 59)] (place_decfloat.pc code 451)
      [0x74, 0x24] (t_b138 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x24])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 451) 4 0x24))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 451) 4 0x24))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 142) (fall := place_decfloat.blockAddr code 139) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b139 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 452)

theorem last_b139 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 139)) (place_decfloat.pc code 452)
      [0xD9, 0xC9] (t_b139 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b140 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 453)

theorem last_b140 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 140)) (place_decfloat.pc code 453)
      [0xD9, 0xC9] (t_b140 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b141_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 454) (pxorXmmXmmEffect (π.pc code 454) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 454) (fun s => s.RIP = (π.pc code 454)) (pxorXmmXmmEffect (π.pc code 454) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b141_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 141)) (place_decfloat.pc code 454)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b141_0 place_decfloat)
      rmap%[(4, 4), (23, 55), (39, 39)] (place_decfloat.pc code 455) := by
  have f0 := (spec_660FEFC0 (place_decfloat.pc code 454)).facts
  have r0 := (spec_660FEFC0 (place_decfloat.pc code 454)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (23, 55), (39, 39)]) (p' := place_decfloat.pc code 455) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b141_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 455) (cvtsi2sdXmmM32Effect (π.pc code 455) 6 0 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[55, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 455) (cvtsi2sdXmmM32Effect (π.pc code 455) 6 0 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[55, 39, 4]
    (.letOp (n := 59) (.exec (π.pc code 455) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 455) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 455) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 455) 6 0 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.nil)))

theorem instr_b141_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (23, 55), (39, 39)] (place_decfloat.pc code 455)
      [0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54] (o_b141_1 place_decfloat)
      rmap%[(4, 4), (23, 58), (39, 57)] (place_decfloat.pc code 456) := by
  have f1 := (spec_F20F2A442454 (place_decfloat.pc code 455)).facts
  have r1 := (spec_F20F2A442454 (place_decfloat.pc code 455)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(4, 4), (23, 58), (39, 57)]) (p' := place_decfloat.pc code 456) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b141_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 456) (mulsdXmmM64Effect (π.pc code 456) 8 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[58, 57]
    (.letOp (n := 61) (.exec (π.pc code 456) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 456) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 456) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 456) 8 0 (.rip (π.rel32 code 14))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[58, 57]
    (.nil))

theorem instr_b141_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(4, 4), (23, 58), (39, 57)] (place_decfloat.pc code 456)
      [0xF2, 0x0F, 0x59, 0x05, 0x16, 0x63, 0x00, 0x00] (o_b141_2 place_decfloat)
      rmap%[(4, 4), (23, 60)] (place_decfloat.pc code 457) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 456) (FpMasked (ForAllInputs (DataLoadPre (place_decfloat.pc code 456) (fun s => AddrMode.addr (.rip (place_decfloat.rel32 code 14)) s ((place_decfloat.pc code 456) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (place_decfloat.pc code 456) 8 0 (.rip (place_decfloat.rel32 code 14)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulsdXmmM64Effect_footprint (place_decfloat.pc code 456) 8 0 (.rip (place_decfloat.rel32 code 14))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0x05, 0x16, 0x63, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_step_data (place_decfloat.pc code 456) 0 (.rip (place_decfloat.rel32 code 14)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_exact_data (place_decfloat.pc code 456) 0 (.rip (place_decfloat.rel32 code 14)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(4, 4), (23, 60)]) (p' := place_decfloat.pc code 457) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b141_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 457) (ForAllInputs (DataStorePre (π.pc code 457) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 457) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 457) 6 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[60, 4]
    (.nil)

theorem instr_b141_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(4, 4), (23, 60)] (place_decfloat.pc code 457)
      [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10] (o_b141_3 place_decfloat)
      rmap%[(4, 4), (23, 60)] (place_decfloat.pc code 458) := by
  have f3 := (spec_F20F11442410 (place_decfloat.pc code 457)).facts
  have r3 := (spec_F20F11442410 (place_decfloat.pc code 457)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(4, 4), (23, 60)]) (p' := place_decfloat.pc code 458) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b141 (π : Placement) : Body LinuxUser.KernelData 63 :=
  cutBlock (π.pc code 458)

theorem last_b141 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (23, 60)] (place_decfloat.pc code 458)
      [0xDC, 0x44, 0x24, 0x10] (t_b141 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b142 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 459)

theorem last_b142 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 142)) (place_decfloat.pc code 459)
      [0xD9, 0xC9] (t_b142 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b143_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 460) (movR32Imm32Effect (π.pc code 460) 5 0 0x40) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 460) (fun s => s.RIP = (π.pc code 460)) (movR32Imm32Effect (π.pc code 460) 5 0 0x40) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b143_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 143)) (place_decfloat.pc code 460)
      [0xB8, 0x40, 0x00, 0x00, 0x00] (o_b143_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (4, 4)] (place_decfloat.pc code 461) := by
  have f0 := (spec_B840000000 (place_decfloat.pc code 460)).facts
  have r0 := (spec_B840000000 (place_decfloat.pc code 460)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (4, 4)]) (p' := place_decfloat.pc code 461) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b143_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 461) (subR32R32Effect (π.pc code 461) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (subR32R32Effect (π.pc code 461) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 1]
    (.nil))

theorem instr_b143_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 4)] (place_decfloat.pc code 461)
      [0x29, 0xC8] (o_b143_1 place_decfloat)
      rmap%[(0, 57), (1, 1), (4, 4)] (place_decfloat.pc code 462) := by
  have f1 := (spec_29C8 (place_decfloat.pc code 461)).facts
  have r1 := (spec_29C8 (place_decfloat.pc code 461)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (4, 4)]) (p' := place_decfloat.pc code 462) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b143_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 63 :=
  .letOp (n := 59) (.out (π.pc code 462) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 462) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[57]
    (.letOp (n := 61) (.out (π.pc code 462) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 462) (fun s => s.RIP = (π.pc code 462)) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))))

theorem instr_b143_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (4, 4)] (place_decfloat.pc code 462)
      [0x83, 0xF8, 0x01] (o_b143_2 place_decfloat)
      rmap%[(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)] (place_decfloat.pc code 463) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 462) (fun s => s.RIP = (place_decfloat.pc code 462)) (cmpR32Imm8Effect (place_decfloat.pc code 462) 3 0 0x1)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 462) 3 0 0x1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x01]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 462) 0xf8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 462) 0xf8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 61) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)]) (p' := place_decfloat.pc code 463) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b143 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 187, RegMap.args [(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)] 64⟩ ⟨.local 144, RegMap.args [(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)] 64⟩))

theorem last_b143 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)] (place_decfloat.pc code 463)
      [0x0F, 0x8F, 0x4E, 0x02, 0x00, 0x00] (t_b143 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0x4E, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 463) 15 0x24e))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 463) 15 0x24e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 187) (fall := place_decfloat.blockAddr code 144) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b144 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 148, RegMap.args (entryMap (live 144)) 55⟩)

theorem last_b144 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 144)) (place_decfloat.pc code 464)
      [0xEB, 0x0E] (t_b144 place_decfloat) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x0E])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 464) 0xe (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 464) 0xe (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 148) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b145 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 465)

theorem last_b145 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 145)) (place_decfloat.pc code 465)
      [0xD9, 0xC9] (t_b145 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b146 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 466)

theorem last_b146 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 146)) (place_decfloat.pc code 466)
      [0xD9, 0xC9] (t_b146 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b147 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 467)

theorem last_b147 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 147)) (place_decfloat.pc code 467)
      [0xD9, 0xC9] (t_b147 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b148_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 468) (ForAllInputs (DataLoadPre (π.pc code 468) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 468) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 468) 3 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b148_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 148)) (place_decfloat.pc code 468)
      [0x8B, 0x5C, 0x24, 0x20] (o_b148_0 place_decfloat)
      rmap%[(4, 4)] (place_decfloat.pc code 469) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 468) (ForAllInputs (DataLoadPre (place_decfloat.pc code 468) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((place_decfloat.pc code 468) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 468) 3 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 3, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 468) 3 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x5C, 0x24, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 468) 3 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 468) 3 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4)]) (p' := place_decfloat.pc code 469) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b148_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 469) (ForAllInputs (DataLoadPre (π.pc code 469) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 469) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 469) 0 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b148_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(4, 4)] (place_decfloat.pc code 469)
      [0x8B, 0x44, 0x24, 0x58] (o_b148_1 place_decfloat)
      rmap%[(4, 4)] (place_decfloat.pc code 470) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 469) (ForAllInputs (DataLoadPre (place_decfloat.pc code 469) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((place_decfloat.pc code 469) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 469) 0 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 469) 0 (.sib 4 none 0 (.d8 0x58))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x44, 0x24, 0x58]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 469) 0 (.sib 4 none 0 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 469) 0 (.sib 4 none 0 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4)]) (p' := place_decfloat.pc code 470) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b148 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 470)

theorem last_b148 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4)] (place_decfloat.pc code 470)
      [0xDC, 0xC2] (t_b148 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b149 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 471)

theorem last_b149 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 149)) (place_decfloat.pc code 471)
      [0xDD, 0xD9] (t_b149 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b150_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 472) (fun s => s.RIP = (π.pc code 472)) (subR64Imm8Effect (π.pc code 472) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b150_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 150)) (place_decfloat.pc code 472)
      [0x48, 0x83, 0xEC, 0x10] (o_b150_0 place_decfloat)
      rmap%[(5, 5)] (place_decfloat.pc code 473) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 472) (fun s => s.RIP = (place_decfloat.pc code 472)) (subR64Imm8Effect (place_decfloat.pc code 472) 4 0x10)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_decfloat.pc code 472) 4 0x10).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_decfloat.pc code 472) 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_decfloat.pc code 472) 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5)]) (p' := place_decfloat.pc code 473) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b150_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 473) (fun s => s.RIP = (π.pc code 473)) (movR32R32Effect (π.pc code 473) 2 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b150_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5)] (place_decfloat.pc code 473)
      [0x89, 0xEF] (o_b150_1 place_decfloat)
      rmap%[(5, 5)] (place_decfloat.pc code 474) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 473) (fun s => s.RIP = (place_decfloat.pc code 473)) (movR32R32Effect (place_decfloat.pc code 473) 2 7 5)
      [.gpr 5] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 473) 2 7 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xEF]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_decfloat.pc code 473) 0xef (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_decfloat.pc code 473) 0xef (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5)]) (p' := place_decfloat.pc code 474) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b150 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 474)

theorem last_b150 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(5, 5)] (place_decfloat.pc code 474)
      [0xDB, 0x3C, 0x24] (t_b150 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b151_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 475) (popR64Effect (π.pc code 475) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 475) (popR64Effect (π.pc code 475) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 475) (ForAllInputs (DataPopPre (π.pc code 475))) (popR64Effect (π.pc code 475) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)))

theorem instr_b151_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 151)) (place_decfloat.pc code 475)
      [0x58] (o_b151_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 476) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 475) (ForAllInputs (DataPopPre (place_decfloat.pc code 475))) (popR64Effect (place_decfloat.pc code 475) 1 0)
      [.gpr 4] [] [.reg 0, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 475) 1 0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x58]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_decfloat.pc code 475) 0x58 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_decfloat.pc code 475) 0x58 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 476) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b151_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 476) (popR64Effect (π.pc code 476) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 476) (popR64Effect (π.pc code 476) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 476) (ForAllInputs (DataPopPre (π.pc code 476))) (popR64Effect (π.pc code 476) 1 2) (Reg.operands [.gpr 4] [])) #v[56]
    (.nil)))

theorem instr_b151_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 476)
      [0x5A] (o_b151_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 477) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 476) (ForAllInputs (DataPopPre (place_decfloat.pc code 476))) (popR64Effect (place_decfloat.pc code 476) 1 2)
      [.gpr 4] [] [.reg 2, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 476) 1 2).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5A]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_decfloat.pc code 476) 0x5a (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_decfloat.pc code 476) 0x5a (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 477) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b151 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 75, RegMap.args [(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)

theorem last_b151 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 477)
      [0xE9, 0x5C, 0xFB, 0xFF, 0xFF] (t_b151 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x5C, 0xFB, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 477) 0xfffffb5c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 477) 0xfffffb5c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 75) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b152_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 478) (movR32R32Effect (π.pc code 478) 3 13 15) (EffectPart.reads (.reg (.gpr 13)) [.gpr 15] []) (.reg (.gpr 13))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 478) (fun s => s.RIP = (π.pc code 478)) (movR32R32Effect (π.pc code 478) 3 13 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b152_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 152)) (place_decfloat.pc code 478)
      [0x45, 0x89, 0xFD] (o_b152_0 place_decfloat)
      rmap%[(4, 4), (12, 12), (13, 55), (15, 15)] (place_decfloat.pc code 479) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 478) (fun s => s.RIP = (place_decfloat.pc code 478)) (movR32R32Effect (place_decfloat.pc code 478) 3 13 15)
      [.gpr 15] [] [.reg 13, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 478) 3 13 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xFD]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 478) 0x45 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 478) 0x45 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (12, 12), (13, 55), (15, 15)]) (p' := place_decfloat.pc code 479) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b152_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 479) (andR32Imm32Effect (π.pc code 479) 7 13 0x7ff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 479) (fun s => s.RIP = (π.pc code 479)) (andR32Imm32Effect (π.pc code 479) 7 13 0x7ff) (Reg.operands [.gpr 13] [])) #v[55]
    (.nil))

theorem instr_b152_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (12, 12), (13, 55), (15, 15)] (place_decfloat.pc code 479)
      [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00] (o_b152_1 place_decfloat)
      rmap%[(4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 480) := by
  have f1 := (spec_4181E5FF070000 (place_decfloat.pc code 479)).facts
  have r1 := (spec_4181E5FF070000 (place_decfloat.pc code 479)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (12, 12), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 480) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.decfloat
