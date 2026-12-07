/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.printf_core
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.printf_core

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_44899DF8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 11 (.base 5 (.d32 0xfffffef8)))
      [.gpr 11, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 11 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_488B8550FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x85, 0x50, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 0 (.base 5 (.d32 0xffffff50)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x85, 0x50, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 5 (.d32 0xffffff50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B9DF8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 11 (.base 5 (.d32 0xfffffef8)))
      [.gpr 5] [] [.reg 11, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 11 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B85F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 8 (.base 5 (.d32 0xfffffef0)))
      [.gpr 5] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_F60020 (p : BitVec 64) :
    EngineSpec p [0xF6, 0x00, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect p 3 (.base 0 .none) 0x20)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x00, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data p (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data p (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testM8Imm8Effect_footprint p 3 (.base 0 .none) 0x20).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B9550FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 2 (.base 5 (.d32 0xffffff50)))
      [.gpr 5] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 2 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 2 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 2 (.base 5 (.d32 0xffffff50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488BBDE8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0xBD, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 7 (.base 5 (.d32 0xfffffee8)))
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xBD, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C89FE (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xFE] (fun s => s.RIP = p) (movR64R64Effect p 6 15)
      [.gpr 15] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 6 15).facts pre_rip)

private theorem spec_448985F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xfffffef0)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4489E8 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xE8] (fun s => s.RIP = p) (movR32R32Effect p 3 0 13)
      [.gpr 13] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xE8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 0 13).facts pre_rip)

private theorem spec_4539DE (p : BitVec 64) :
    EngineSpec p [0x45, 0x39, 0xDE] (fun s => s.RIP = p) (cmpR32R32Effect p 3 14 11)
      [.gpr 14, .gpr 11] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xDE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x45 0xde (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x45 0xde (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 14 11).facts pre_rip)

private theorem spec_410F9DC7 (p : BitVec 64) :
    EngineSpec p [0x41, 0x0F, 0x9D, 0xC7] (fun s => s.RIP = p) (atFlags (condHolds 13) (setccR8Effect p 4 15))
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF] [.reg 15, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x9D, 0xC7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step p 13 0x41 (by kernel_decide) 0xc7 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact p 13 0x41 (by kernel_decide) 0xc7 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((setccR8Effect_footprint p 4 15 13).facts pre_rip)

private theorem spec_3500000100 (p : BitVec 64) :
    EngineSpec p [0x35, 0x00, 0x00, 0x01, 0x00] (fun s => s.RIP = p) (xorEaxImm32Effect p 0x10000)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x35, 0x00, 0x00, 0x01, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_eax_imm32_effect_step p 0x10000) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_eax_imm32_effect_exact p 0x10000) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorEaxImm32Effect_footprint p 0x10000).facts pre_rip)

private theorem spec_A900200100 (p : BitVec 64) :
    EngineSpec p [0xA9, 0x00, 0x20, 0x01, 0x00] (fun s => s.RIP = p) (testEaxImm32Effect p 0x12000)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xA9, 0x00, 0x20, 0x01, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_eax_imm32_effect_step p 0x12000) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_eax_imm32_effect_exact p 0x12000) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testEaxImm32Effect_footprint p 0x12000).facts pre_rip)

private theorem spec_4584FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x84, 0xFF] (fun s => s.RIP = p) (testR8R8Effect p 3 15 15)
      [.gpr 15, .gpr 15] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x84, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR8R8Effect_footprint p 3 15 15).facts pre_rip)

private theorem spec_488BBD50FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 7 (.base 5 (.d32 0xffffff50)))
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.base 5 (.d32 0xffffff50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4489DA (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xDA] (fun s => s.RIP = p) (movR32R32Effect p 3 2 11)
      [.gpr 11] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xDA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 2 11).facts pre_rip)

private theorem spec_4489F1 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xF1] (fun s => s.RIP = p) (movR32R32Effect p 3 1 14)
      [.gpr 14] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xF1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 1 14).facts pre_rip)

private theorem spec_4531FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xFF] (fun s => s.RIP = p) (xorR32R32Effect p 3 15 15)
      [] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 15).facts pre_rip)

private theorem spec_BE30000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x30, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x30)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x30, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x30) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x30) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x30).facts pre_rip)

private theorem spec_F60220 (p : BitVec 64) :
    EngineSpec p [0xF6, 0x02, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 2 .none) s (p + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect p 3 (.base 2 .none) 0x20)
      [.gpr 2] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x02, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data p (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data p (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testM8Imm8Effect_footprint p 3 (.base 2 .none) 0x20).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C89E7 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xE7] (fun s => s.RIP = p) (movR64R64Effect p 7 12)
      [.gpr 12] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xE7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 12).facts pre_rip)

private theorem spec_8B9548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 2 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 2 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 2 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 2 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B8540FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xffffff40)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_29C2 (p : BitVec 64) :
    EngineSpec p [0x29, 0xC2] (fun s => s.RIP = p) (subR32R32Effect p 2 2 0)
      [.gpr 2, .gpr 0] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step p 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact p 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR32R32Effect_footprint p 2 2 0).facts pre_rip)

private theorem spec_85D2 (p : BitVec 64) :
    EngineSpec p [0x85, 0xD2] (fun s => s.RIP = p) (testR32R32Effect p 2 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 2 2).facts pre_rip)

private theorem spec_48C785D0FEFFFF10000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0xC7, 0x85, 0xD0, 0xFE, 0xFF, 0xFF, 0x10, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s (p + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect p (.base 5 (.d32 0xfffffed0)) 0x10)
      [.gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x85, 0xD0, 0xFE, 0xFF, 0xFF, 0x10, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data p 0x48 (by kernel_decide) (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x10)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data p 0x48 (by kernel_decide) (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x10)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64Imm32Effect_footprint p (.base 5 (.d32 0xfffffed0)) 0x10).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_48C785D8FEFFFF04000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0xC7, 0x85, 0xD8, 0xFE, 0xFF, 0xFF, 0x04, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s (p + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect p (.base 5 (.d32 0xfffffed8)) 0x4)
      [.gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x85, 0xD8, 0xFE, 0xFF, 0xFF, 0x04, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data p 0x48 (by kernel_decide) (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x4)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data p 0x48 (by kernel_decide) (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x4)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64Imm32Effect_footprint p (.base 5 (.d32 0xfffffed8)) 0x4).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_C685C8FEFFFF01 (p : BitVec 64) :
    EngineSpec p [0xC6, 0x85, 0xC8, 0xFE, 0xFF, 0xFF, 0x01] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec8)) s (p + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect p (.base 5 (.d32 0xfffffec8)) 0x1)
      [.gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x85, 0xC8, 0xFE, 0xFF, 0xFF, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data p (.base 5 (.d32 0xfffffec8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data p (.base 5 (.d32 0xfffffec8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM8Imm8Effect_footprint p (.base 5 (.d32 0xfffffec8)) 0x1).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_C78548FFFFFF06000000 (p : BitVec 64) :
    EngineSpec p [0xC7, 0x85, 0x48, 0xFF, 0xFF, 0xFF, 0x06, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect p 10 (.base 5 (.d32 0xffffff48)) 0x6)
      [.gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x85, 0x48, 0xFF, 0xFF, 0xFF, 0x06, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data p (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x6)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data p (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x6)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32Imm32Effect_footprint p 10 (.base 5 (.d32 0xffffff48)) 0x6).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

noncomputable def o_b283_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 1040) (ForAllInputs (DataStorePre (π.pc code 1040) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1040) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1040) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b283_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1040)
      [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b283_5 place_printf_core)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1041) := by
  have f5 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1040)).facts
  have r5 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1040)).run cm blockCode
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1041) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b283 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 1041) (callEffect (fun _ => (π.sym "pad.part.0")) (π.pc code 1042)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1041) (ForAllInputs (DataPushPre (π.pc code 1041))) (callEffect (fun _ => (π.sym "pad.part.0")) (π.pc code 1042)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 1042⟩) #v[]
    (.terminate (.call ⟨.fn "pad.part.0", RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 65), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 284, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))

theorem last_b283 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1041)
      [0xE8, 0x5A, 0xE9, 0xFF, 0xFF] (t_b283 place_printf_core) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1041) (ForAllInputs (DataPushPre (place_printf_core.pc code 1041))) (callEffect (fun _ => (place_printf_core.sym "pad.part.0")) (place_printf_core.pc code 1042))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1041) (place_printf_core.sym "pad.part.0") (place_printf_core.pc code 1042)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x5A, 0xE9, 0xFF, 0xFF]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1041) 0xffffe95a (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1041) 0xffffe95a (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 65), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "pad.part.0") f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 67) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b284_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1042) (movR64M64Effect (π.pc code 1042) 0 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1042) (ForAllInputs (DataLoadPre (π.pc code 1042) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1042) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1042) 0 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b284_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 284)) (place_printf_core.pc code 1042)
      [0x48, 0x8B, 0x85, 0x50, 0xFF, 0xFF, 0xFF] (o_b284_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1043) := by
  have f0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1042)).facts
  have r0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1042)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1043) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b284_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1043) (movR32M32Effect (π.pc code 1043) 11 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1043) (ForAllInputs (DataLoadPre (π.pc code 1043) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1043) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1043) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b284_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1043)
      [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b284_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1044) := by
  have f1 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1043)).facts
  have r1 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1043)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1044) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b284_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1044) (movR32M32Effect (π.pc code 1044) 8 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 1044) (ForAllInputs (DataLoadPre (π.pc code 1044) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1044) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1044) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b284_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1044)
      [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b284_2 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1045) := by
  have f2 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1044)).facts
  have r2 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1044)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1045) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b284_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1045) (testM8Imm8Effect (π.pc code 1045) 3 (.base 0 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1045) (ForAllInputs (DataLoadPre (π.pc code 1045) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 1045) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 1045) 3 (.base 0 .none) 0x20) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b284_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1045)
      [0xF6, 0x00, 0x20] (o_b284_3 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1046) := by
  have f3 := (spec_F60020 (place_printf_core.pc code 1045)).facts
  have r3 := (spec_F60020 (place_printf_core.pc code 1045)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1046) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b284 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 271, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 285, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b284 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1046)
      [0x0F, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (t_b284 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0xD8, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1046) 5 0xfffffed8))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1046) 5 0xfffffed8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 271) (fall := place_printf_core.blockAddr code 285) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b285_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1047) (movR64M64Effect (π.pc code 1047) 2 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1047) (ForAllInputs (DataLoadPre (π.pc code 1047) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1047) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1047) 2 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b285_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 285)) (place_printf_core.pc code 1047)
      [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF] (o_b285_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1048) := by
  have f0 := (spec_488B9550FFFFFF (place_printf_core.pc code 1047)).facts
  have r0 := (spec_488B9550FFFFFF (place_printf_core.pc code 1047)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1048) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b285_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1048) (movR64M64Effect (π.pc code 1048) 7 (.base 5 (.d32 0xfffffee8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1048) (ForAllInputs (DataLoadPre (π.pc code 1048) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 1048) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1048) 7 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b285_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1048)
      [0x48, 0x8B, 0xBD, 0xE8, 0xFE, 0xFF, 0xFF] (o_b285_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1049) := by
  have f1 := (spec_488BBDE8FEFFFF (place_printf_core.pc code 1048)).facts
  have r1 := (spec_488BBDE8FEFFFF (place_printf_core.pc code 1048)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1049) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b285_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1049) (movR64R64Effect (π.pc code 1049) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 1049) (fun s => s.RIP = (π.pc code 1049)) (movR64R64Effect (π.pc code 1049) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b285_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1049)
      [0x4C, 0x89, 0xFE] (o_b285_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1050) := by
  have f2 := (spec_4C89FE (place_printf_core.pc code 1049)).facts
  have r2 := (spec_4C89FE (place_printf_core.pc code 1049)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1050) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b285_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 1050) (ForAllInputs (DataStorePre (π.pc code 1050) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1050) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1050) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b285_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1050)
      [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b285_3 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1051) := by
  have f3 := (spec_448985F0FEFFFF (place_printf_core.pc code 1050)).facts
  have r3 := (spec_448985F0FEFFFF (place_printf_core.pc code 1050)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1051) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b285_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 1051) (ForAllInputs (DataStorePre (π.pc code 1051) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1051) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1051) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b285_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1051)
      [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b285_4 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1052) := by
  have f4 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1051)).facts
  have r4 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1051)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1052) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b285 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 1052) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1053)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1052) (ForAllInputs (DataPushPre (π.pc code 1052))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1053)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 1053⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 286, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b285 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1052)
      [0xE8, 0x58, 0xE3, 0xFF, 0xFF] (t_b285 place_printf_core) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1052) (ForAllInputs (DataPushPre (place_printf_core.pc code 1052))) (callEffect (fun _ => (place_printf_core.sym "__fwritex")) (place_printf_core.pc code 1053))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1052) (place_printf_core.sym "__fwritex") (place_printf_core.pc code 1053)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x58, 0xE3, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1052) 0xffffe358 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1052) 0xffffe358 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "__fwritex") f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b286_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1053) (movR32M32Effect (π.pc code 1053) 11 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1053) (ForAllInputs (DataLoadPre (π.pc code 1053) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1053) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1053) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b286_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 286)) (place_printf_core.pc code 1053)
      [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b286_0 place_printf_core)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1054) := by
  have f0 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1053)).facts
  have r0 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1053)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1054) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1054) (movR32R32Effect (π.pc code 1054) 3 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 1054) (fun s => s.RIP = (π.pc code 1054)) (movR32R32Effect (π.pc code 1054) 3 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b286_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1054)
      [0x44, 0x89, 0xE8] (o_b286_1 place_printf_core)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1055) := by
  have f1 := (spec_4489E8 (place_printf_core.pc code 1054)).facts
  have r1 := (spec_4489E8 (place_printf_core.pc code 1054)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1055) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1055) (movR32M32Effect (π.pc code 1055) 8 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 1055) (ForAllInputs (DataLoadPre (π.pc code 1055) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1055) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1055) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b286_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1055)
      [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b286_2 place_printf_core)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1056) := by
  have f2 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1055)).facts
  have r2 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1055)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1056) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 1056) (cmpR32R32Effect (π.pc code 1056) 3 14 11) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 11] []) (.flag .SF)) #v[14, 55]
    (.letOp (n := 62) (.out (π.pc code 1056) (cmpR32R32Effect (π.pc code 1056) 3 14 11) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 11] []) (.flag .OF)) #v[14, 55]
    (.letOp (n := 63) (.exec (π.pc code 1056) (fun s => s.RIP = (π.pc code 1056)) (cmpR32R32Effect (π.pc code 1056) 3 14 11) (Reg.operands [.gpr 14, .gpr 11] [])) #v[14, 55]
    (.nil)))

theorem instr_b286_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1056)
      [0x45, 0x39, 0xDE] (o_b286_3 place_printf_core)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1057) := by
  have f3 := (spec_4539DE (place_printf_core.pc code 1056)).facts
  have r3 := (spec_4539DE (place_printf_core.pc code 1056)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1057) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 1057) (atFlags (condHolds 13) (setccR8Effect (π.pc code 1057) 4 15)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 15))) #v[15, 61, 62]
    (.letOp (n := 65) (.exec (π.pc code 1057) (fun s => s.RIP = (π.pc code 1057)) (atFlags (condHolds 13) (setccR8Effect (π.pc code 1057) 4 15)) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[15, 61, 62]
    (.nil))

theorem instr_b286_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1057)
      [0x41, 0x0F, 0x9D, 0xC7] (o_b286_4 place_printf_core)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1058) := by
  have f4 := (spec_410F9DC7 (place_printf_core.pc code 1057)).facts
  have r4 := (spec_410F9DC7 (place_printf_core.pc code 1057)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1058) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 1058) (xorEaxImm32Effect (π.pc code 1058) 0x10000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 67) (.exec (π.pc code 1058) (fun s => s.RIP = (π.pc code 1058)) (xorEaxImm32Effect (π.pc code 1058) 0x10000) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))

theorem instr_b286_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1058)
      [0x35, 0x00, 0x00, 0x01, 0x00] (o_b286_5 place_printf_core)
      rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1059) := by
  have f5 := (spec_3500000100 (place_printf_core.pc code 1058)).facts
  have r5 := (spec_3500000100 (place_printf_core.pc code 1058)).run cm blockCode
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1059) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b286_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 1059) (testEaxImm32Effect (π.pc code 1059) 0x12000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 1059) (fun s => s.RIP = (π.pc code 1059)) (testEaxImm32Effect (π.pc code 1059) 0x12000) (Reg.operands [.gpr 0] [])) #v[66]
    (.nil))

theorem instr_b286_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1059)
      [0xA9, 0x00, 0x20, 0x01, 0x00] (o_b286_6 place_printf_core)
      rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1060) := by
  have f6 := (spec_A900200100 (place_printf_core.pc code 1059)).facts
  have r6 := (spec_A900200100 (place_printf_core.pc code 1059)).run cm blockCode
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1060) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b286 (_π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 290, RegMap.args [(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 287, RegMap.args [(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩))

theorem last_b286 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 66), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 64), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1060)
      [0x75, 0x3B] (t_b286 place_printf_core) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x3B])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1060) 5 0x3b))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1060) 5 0x3b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 70) r7 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 290) (fall := place_printf_core.blockAddr code 287) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b287_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1061) (testR8R8Effect (π.pc code 1061) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 1061) (fun s => s.RIP = (π.pc code 1061)) (testR8R8Effect (π.pc code 1061) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.nil))

theorem instr_b287_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 287)) (place_printf_core.pc code 1061)
      [0x45, 0x84, 0xFF] (o_b287_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1062) := by
  have f0 := (spec_4584FF (place_printf_core.pc code 1061)).facts
  have r0 := (spec_4584FF (place_printf_core.pc code 1061)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1062) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b287 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 290, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 288, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b287 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1062)
      [0x75, 0x36] (t_b287 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x36])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1062) 5 0x36))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1062) 5 0x36))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 290) (fall := place_printf_core.blockAddr code 288) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b288_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1063) (movR64M64Effect (π.pc code 1063) 7 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1063) (ForAllInputs (DataLoadPre (π.pc code 1063) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1063) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1063) 7 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b288_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 288)) (place_printf_core.pc code 1063)
      [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF] (o_b288_0 place_printf_core)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1064) := by
  have f0 := (spec_488BBD50FFFFFF (place_printf_core.pc code 1063)).facts
  have r0 := (spec_488BBD50FFFFFF (place_printf_core.pc code 1063)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1064) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b288_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1064) (movR32R32Effect (π.pc code 1064) 3 2 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 11] []) (.reg (.gpr 2))) #v[11]
    (.letOp (n := 58) (.exec (π.pc code 1064) (fun s => s.RIP = (π.pc code 1064)) (movR32R32Effect (π.pc code 1064) 3 2 11) (Reg.operands [.gpr 11] [])) #v[11]
    (.nil))

theorem instr_b288_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1064)
      [0x44, 0x89, 0xDA] (o_b288_1 place_printf_core)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1065) := by
  have f1 := (spec_4489DA (place_printf_core.pc code 1064)).facts
  have r1 := (spec_4489DA (place_printf_core.pc code 1064)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1065) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b288_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1065) (movR32R32Effect (π.pc code 1065) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 1065) (fun s => s.RIP = (π.pc code 1065)) (movR32R32Effect (π.pc code 1065) 3 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b288_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1065)
      [0x44, 0x89, 0xF1] (o_b288_2 place_printf_core)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1066) := by
  have f2 := (spec_4489F1 (place_printf_core.pc code 1065)).facts
  have r2 := (spec_4489F1 (place_printf_core.pc code 1065)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1066) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b288_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1066) (xorR32R32Effect (π.pc code 1066) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 1066) (fun s => s.RIP = (π.pc code 1066)) (xorR32R32Effect (π.pc code 1066) 3 15 15) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b288_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1066)
      [0x45, 0x31, 0xFF] (o_b288_3 place_printf_core)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1067) := by
  have f3 := (spec_4531FF (place_printf_core.pc code 1066)).facts
  have r3 := (spec_4531FF (place_printf_core.pc code 1066)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1067) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b288_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1067) (movR32Imm32Effect (π.pc code 1067) 5 6 0x30) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 1067) (fun s => s.RIP = (π.pc code 1067)) (movR32Imm32Effect (π.pc code 1067) 5 6 0x30) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b288_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1067)
      [0xBE, 0x30, 0x00, 0x00, 0x00] (o_b288_4 place_printf_core)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1068) := by
  have f4 := (spec_BE30000000 (place_printf_core.pc code 1067)).facts
  have r4 := (spec_BE30000000 (place_printf_core.pc code 1067)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1068) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b288_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 1068) (ForAllInputs (DataStorePre (π.pc code 1068) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1068) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1068) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b288_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1068)
      [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b288_5 place_printf_core)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1069) := by
  have f5 := (spec_448985F0FEFFFF (place_printf_core.pc code 1068)).facts
  have r5 := (spec_448985F0FEFFFF (place_printf_core.pc code 1068)).run cm blockCode
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1069) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b288_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 1069) (ForAllInputs (DataStorePre (π.pc code 1069) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1069) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1069) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b288_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1069)
      [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b288_6 place_printf_core)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1070) := by
  have f6 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1069)).facts
  have r6 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1069)).run cm blockCode
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1070) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b288 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 1070) (callEffect (fun _ => (π.sym "pad.part.0")) (π.pc code 1071)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 1070) (ForAllInputs (DataPushPre (π.pc code 1070))) (callEffect (fun _ => (π.sym "pad.part.0")) (π.pc code 1071)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 1071⟩) #v[]
    (.terminate (.call ⟨.fn "pad.part.0", RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 67), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 289, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))

theorem last_b288 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1070)
      [0xE8, 0xC7, 0xE8, 0xFF, 0xFF] (t_b288 place_printf_core) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1070) (ForAllInputs (DataPushPre (place_printf_core.pc code 1070))) (callEffect (fun _ => (place_printf_core.sym "pad.part.0")) (place_printf_core.pc code 1071))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1070) (place_printf_core.sym "pad.part.0") (place_printf_core.pc code 1071)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xC7, 0xE8, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1070) 0xffffe8c7 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1070) 0xffffe8c7 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 67), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "pad.part.0") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 69) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b289_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1071) (movR32M32Effect (π.pc code 1071) 8 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1071) (ForAllInputs (DataLoadPre (π.pc code 1071) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1071) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1071) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b289_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 289)) (place_printf_core.pc code 1071)
      [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b289_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1072) := by
  have f0 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1071)).facts
  have r0 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1071)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1072) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b289 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 1072) (movR32M32Effect (π.pc code 1072) 11 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1072) (ForAllInputs (DataLoadPre (π.pc code 1072) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1072) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1072) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 290, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b289 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1072)
      [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (t_b289 place_printf_core) := by
  have f1 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1072)).facts
  have r1 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1072)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_printf_core.pc code 1073)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b290_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1073) (movR64M64Effect (π.pc code 1073) 2 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1073) (ForAllInputs (DataLoadPre (π.pc code 1073) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1073) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1073) 2 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b290_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 290)) (place_printf_core.pc code 1073)
      [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF] (o_b290_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1074) := by
  have f0 := (spec_488B9550FFFFFF (place_printf_core.pc code 1073)).facts
  have r0 := (spec_488B9550FFFFFF (place_printf_core.pc code 1073)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1074) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b290_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1074) (testM8Imm8Effect (π.pc code 1074) 3 (.base 2 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1074) (ForAllInputs (DataLoadPre (π.pc code 1074) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 1074) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 1074) 3 (.base 2 .none) 0x20) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b290_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1074)
      [0xF6, 0x02, 0x20] (o_b290_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1075) := by
  have f1 := (spec_F60220 (place_printf_core.pc code 1074)).facts
  have r1 := (spec_F60220 (place_printf_core.pc code 1074)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1075) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b290 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 297, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 291, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b290 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1075)
      [0x75, 0x75] (t_b290 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x75])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1075) 5 0x75))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1075) 5 0x75))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 297) (fall := place_printf_core.blockAddr code 291) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b291_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1076) (movR64M64Effect (π.pc code 1076) 6 (.base 5 (.d32 0xffffff00))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1076) (ForAllInputs (DataLoadPre (π.pc code 1076) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 1076) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1076) 6 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b291_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 291)) (place_printf_core.pc code 1076)
      [0x48, 0x8B, 0xB5, 0x00, 0xFF, 0xFF, 0xFF] (o_b291_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1077) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1076) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1076) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((place_printf_core.pc code 1076) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_printf_core.pc code 1076) 6 (.base 5 (.d32 0xffffff00)))
      [.gpr 5] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_printf_core.pc code 1076) 6 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xB5, 0x00, 0xFF, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_printf_core.pc code 1076) 0x48 (by kernel_decide) 6 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_printf_core.pc code 1076) 0x48 (by kernel_decide) 6 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1077) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b291_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1077) (movR64R64Effect (π.pc code 1077) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 1077) (fun s => s.RIP = (π.pc code 1077)) (movR64R64Effect (π.pc code 1077) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b291_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1077)
      [0x4C, 0x89, 0xE7] (o_b291_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1078) := by
  have f1 := (spec_4C89E7 (place_printf_core.pc code 1077)).facts
  have r1 := (spec_4C89E7 (place_printf_core.pc code 1077)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1078) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b291_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 1078) (ForAllInputs (DataStorePre (π.pc code 1078) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1078) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1078) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b291_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1078)
      [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b291_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1079) := by
  have f2 := (spec_448985F0FEFFFF (place_printf_core.pc code 1078)).facts
  have r2 := (spec_448985F0FEFFFF (place_printf_core.pc code 1078)).run cm blockCode
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1079) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b291_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 1079) (ForAllInputs (DataStorePre (π.pc code 1079) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1079) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1079) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b291_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1079)
      [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b291_3 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1080) := by
  have f3 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1079)).facts
  have r3 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1079)).run cm blockCode
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1080) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b291 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 1080) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1081)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 1080) (ForAllInputs (DataPushPre (π.pc code 1080))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1081)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 1081⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 292, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b291 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1080)
      [0xE8, 0xD0, 0xE2, 0xFF, 0xFF] (t_b291 place_printf_core) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1080) (ForAllInputs (DataPushPre (place_printf_core.pc code 1080))) (callEffect (fun _ => (place_printf_core.sym "__fwritex")) (place_printf_core.pc code 1081))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1080) (place_printf_core.sym "__fwritex") (place_printf_core.pc code 1081)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xD0, 0xE2, 0xFF, 0xFF]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1080) 0xffffe2d0 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1080) 0xffffe2d0 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "__fwritex") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b292_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1081) (movR32M32LowEffect (π.pc code 1081) 2 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1081) (ForAllInputs (DataLoadPre (π.pc code 1081) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1081) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1081) 2 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b292_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 292)) (place_printf_core.pc code 1081)
      [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF] (o_b292_0 place_printf_core)
      rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1082) := by
  have f0 := (spec_8B9548FFFFFF (place_printf_core.pc code 1081)).facts
  have r0 := (spec_8B9548FFFFFF (place_printf_core.pc code 1081)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1082) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b292_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1082) (movR32M32LowEffect (π.pc code 1082) 0 (.base 5 (.d32 0xffffff40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1082) (ForAllInputs (DataLoadPre (π.pc code 1082) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1082) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1082) 0 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b292_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1082)
      [0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b292_1 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1083) := by
  have f1 := (spec_8B8540FFFFFF (place_printf_core.pc code 1082)).facts
  have r1 := (spec_8B8540FFFFFF (place_printf_core.pc code 1082)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1083) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b292_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1083) (movR32M32Effect (π.pc code 1083) 11 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 1083) (ForAllInputs (DataLoadPre (π.pc code 1083) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1083) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1083) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b292_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1083)
      [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b292_2 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1084) := by
  have f2 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1083)).facts
  have r2 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1083)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1084) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b292_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1084) (movR32M32Effect (π.pc code 1084) 8 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 1084) (ForAllInputs (DataLoadPre (π.pc code 1084) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1084) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1084) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b292_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1084)
      [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b292_3 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1085) := by
  have f3 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1084)).facts
  have r3 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1084)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1085) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b292_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1085) (subR32R32Effect (π.pc code 1085) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 57]
    (.letOp (n := 64) (.exec (π.pc code 1085) (fun s => s.RIP = (π.pc code 1085)) (subR32R32Effect (π.pc code 1085) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 57]
    (.nil))

theorem instr_b292_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1085)
      [0x29, 0xC2] (o_b292_4 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1086) := by
  have f4 := (spec_29C2 (place_printf_core.pc code 1085)).facts
  have r4 := (spec_29C2 (place_printf_core.pc code 1085)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1086) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b292_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 69 :=
  .letOp (n := 65) (.out (π.pc code 1086) (testR32R32Effect (π.pc code 1086) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[63, 63]
    (.letOp (n := 66) (.out (π.pc code 1086) (testR32R32Effect (π.pc code 1086) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[63, 63]
    (.letOp (n := 67) (.out (π.pc code 1086) (testR32R32Effect (π.pc code 1086) 2 2 2) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 2] []) (.flag .OF)) #v[63, 63]
    (.letOp (n := 68) (.exec (π.pc code 1086) (fun s => s.RIP = (π.pc code 1086)) (testR32R32Effect (π.pc code 1086) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[63, 63]
    (.nil))))

theorem instr_b292_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1086)
      [0x85, 0xD2] (o_b292_5 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1087) := by
  have f5 := (spec_85D2 (place_printf_core.pc code 1086)).facts
  have r5 := (spec_85D2 (place_printf_core.pc code 1086)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 67) f5 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1087) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b292 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 275, RegMap.args [(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 293, RegMap.args [(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))

theorem last_b292 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 57), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1087)
      [0x0F, 0x8E, 0x54, 0xFE, 0xFF, 0xFF] (t_b292 place_printf_core) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x54, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1087) 14 0xfffffe54))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1087) 14 0xfffffe54))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 69) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 275) (fall := place_printf_core.blockAddr code 293) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b293 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 273, RegMap.args (entryMap (live 293)) 55⟩)

theorem last_b293 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 293)) (place_printf_core.pc code 1088)
      [0xE9, 0x20, 0xFE, 0xFF, 0xFF] (t_b293 place_printf_core) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x20, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1088) 0xfffffe20 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1088) 0xfffffe20 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 273) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b294_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1089) (movR64M64Effect (π.pc code 1089) 0 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1089) (ForAllInputs (DataLoadPre (π.pc code 1089) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1089) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1089) 0 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b294_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 294)) (place_printf_core.pc code 1089)
      [0x48, 0x8B, 0x85, 0x50, 0xFF, 0xFF, 0xFF] (o_b294_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1090) := by
  have f0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1089)).facts
  have r0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1089)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1090) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b294_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1090) (testM8Imm8Effect (π.pc code 1090) 3 (.base 0 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1090) (ForAllInputs (DataLoadPre (π.pc code 1090) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 1090) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 1090) 3 (.base 0 .none) 0x20) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b294_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1090)
      [0xF6, 0x00, 0x20] (o_b294_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1091) := by
  have f1 := (spec_F60020 (place_printf_core.pc code 1090)).facts
  have r1 := (spec_F60020 (place_printf_core.pc code 1090)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1091) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b294 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 285, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 295, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b294 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1091)
      [0x0F, 0x84, 0x1B, 0xFF, 0xFF, 0xFF] (t_b294 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x1B, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1091) 4 0xffffff1b))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1091) 4 0xffffff1b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 285) (fall := place_printf_core.blockAddr code 295) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b295_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 1092) (cmpR32R32Effect (π.pc code 1092) 3 14 11) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 11] []) (.flag .SF)) #v[14, 11]
    (.letOp (n := 56) (.out (π.pc code 1092) (cmpR32R32Effect (π.pc code 1092) 3 14 11) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 11] []) (.flag .OF)) #v[14, 11]
    (.letOp (n := 57) (.exec (π.pc code 1092) (fun s => s.RIP = (π.pc code 1092)) (cmpR32R32Effect (π.pc code 1092) 3 14 11) (Reg.operands [.gpr 14, .gpr 11] [])) #v[14, 11]
    (.nil)))

theorem instr_b295_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 295)) (place_printf_core.pc code 1092)
      [0x45, 0x39, 0xDE] (o_b295_0 place_printf_core)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1093) := by
  have f0 := (spec_4539DE (place_printf_core.pc code 1092)).facts
  have r0 := (spec_4539DE (place_printf_core.pc code 1092)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1093) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b295_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 1093) (movR32R32Effect (π.pc code 1093) 3 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 59) (.exec (π.pc code 1093) (fun s => s.RIP = (π.pc code 1093)) (movR32R32Effect (π.pc code 1093) 3 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b295_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1093)
      [0x44, 0x89, 0xE8] (o_b295_1 place_printf_core)
      rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1094) := by
  have f1 := (spec_4489E8 (place_printf_core.pc code 1093)).facts
  have r1 := (spec_4489E8 (place_printf_core.pc code 1093)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1094) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b295_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 1094) (atFlags (condHolds 13) (setccR8Effect (π.pc code 1094) 4 15)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 15))) #v[15, 55, 56]
    (.letOp (n := 61) (.exec (π.pc code 1094) (fun s => s.RIP = (π.pc code 1094)) (atFlags (condHolds 13) (setccR8Effect (π.pc code 1094) 4 15)) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[15, 55, 56]
    (.nil))

theorem instr_b295_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1094)
      [0x41, 0x0F, 0x9D, 0xC7] (o_b295_2 place_printf_core)
      rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1095) := by
  have f2 := (spec_410F9DC7 (place_printf_core.pc code 1094)).facts
  have r2 := (spec_410F9DC7 (place_printf_core.pc code 1094)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1095) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b295_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 1095) (xorEaxImm32Effect (π.pc code 1095) 0x10000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[58]
    (.letOp (n := 63) (.exec (π.pc code 1095) (fun s => s.RIP = (π.pc code 1095)) (xorEaxImm32Effect (π.pc code 1095) 0x10000) (Reg.operands [.gpr 0] [])) #v[58]
    (.nil))

theorem instr_b295_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1095)
      [0x35, 0x00, 0x00, 0x01, 0x00] (o_b295_3 place_printf_core)
      rmap%[(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1096) := by
  have f3 := (spec_3500000100 (place_printf_core.pc code 1095)).facts
  have r3 := (spec_3500000100 (place_printf_core.pc code 1095)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1096) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b295_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 1096) (testEaxImm32Effect (π.pc code 1096) 0x12000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 1096) (fun s => s.RIP = (π.pc code 1096)) (testEaxImm32Effect (π.pc code 1096) 0x12000) (Reg.operands [.gpr 0] [])) #v[62]
    (.nil))

theorem instr_b295_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1096)
      [0xA9, 0x00, 0x20, 0x01, 0x00] (o_b295_4 place_printf_core)
      rmap%[(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1097) := by
  have f4 := (spec_A900200100 (place_printf_core.pc code 1096)).facts
  have r4 := (spec_A900200100 (place_printf_core.pc code 1096)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1097) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b295 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 297, RegMap.args [(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 296, RegMap.args [(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩))

theorem last_b295 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 62), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1097)
      [0x75, 0x09] (t_b295 place_printf_core) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x09])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1097) 5 0x9))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1097) 5 0x9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 66) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 297) (fall := place_printf_core.blockAddr code 296) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b296_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1098) (testR8R8Effect (π.pc code 1098) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 1098) (fun s => s.RIP = (π.pc code 1098)) (testR8R8Effect (π.pc code 1098) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.nil))

theorem instr_b296_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 296)) (place_printf_core.pc code 1098)
      [0x45, 0x84, 0xFF] (o_b296_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1099) := by
  have f0 := (spec_4584FF (place_printf_core.pc code 1098)).facts
  have r0 := (spec_4584FF (place_printf_core.pc code 1098)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1099) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b296 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 288, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 297, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b296 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1099)
      [0x0F, 0x84, 0x49, 0xFF, 0xFF, 0xFF] (t_b296 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x49, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1099) 4 0xffffff49))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1099) 4 0xffffff49))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 288) (fall := place_printf_core.blockAddr code 297) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b297_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1100) (movR32M32LowEffect (π.pc code 1100) 2 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1100) (ForAllInputs (DataLoadPre (π.pc code 1100) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1100) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1100) 2 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b297_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 297)) (place_printf_core.pc code 1100)
      [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF] (o_b297_0 place_printf_core)
      rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1101) := by
  have f0 := (spec_8B9548FFFFFF (place_printf_core.pc code 1100)).facts
  have r0 := (spec_8B9548FFFFFF (place_printf_core.pc code 1100)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1101) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b297_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1101) (movR32M32LowEffect (π.pc code 1101) 0 (.base 5 (.d32 0xffffff40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1101) (ForAllInputs (DataLoadPre (π.pc code 1101) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1101) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1101) 0 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b297_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1101)
      [0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b297_1 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1102) := by
  have f1 := (spec_8B8540FFFFFF (place_printf_core.pc code 1101)).facts
  have r1 := (spec_8B8540FFFFFF (place_printf_core.pc code 1101)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1102) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b297_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1102) (subR32R32Effect (π.pc code 1102) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 1102) (fun s => s.RIP = (π.pc code 1102)) (subR32R32Effect (π.pc code 1102) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 57]
    (.nil))

theorem instr_b297_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1102)
      [0x29, 0xC2] (o_b297_2 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1103) := by
  have f2 := (spec_29C2 (place_printf_core.pc code 1102)).facts
  have r2 := (spec_29C2 (place_printf_core.pc code 1102)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1103) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b297_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 65 :=
  .letOp (n := 61) (.out (π.pc code 1103) (testR32R32Effect (π.pc code 1103) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.out (π.pc code 1103) (testR32R32Effect (π.pc code 1103) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[59, 59]
    (.letOp (n := 63) (.out (π.pc code 1103) (testR32R32Effect (π.pc code 1103) 2 2 2) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 2] []) (.flag .OF)) #v[59, 59]
    (.letOp (n := 64) (.exec (π.pc code 1103) (fun s => s.RIP = (π.pc code 1103)) (testR32R32Effect (π.pc code 1103) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[59, 59]
    (.nil))))

theorem instr_b297_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1103)
      [0x85, 0xD2] (o_b297_3 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1104) := by
  have f3 := (spec_85D2 (place_printf_core.pc code 1103)).facts
  have r3 := (spec_85D2 (place_printf_core.pc code 1103)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 63) f3 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1104) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b297 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 14)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 278, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 298, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b297 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1104)
      [0x0F, 0x8E, 0x45, 0xFE, 0xFF, 0xFF] (t_b297 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x45, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1104) 14 0xfffffe45))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1104) 14 0xfffffe45))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 278) (fall := place_printf_core.blockAddr code 298) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b298 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 273, RegMap.args (entryMap (live 298)) 55⟩)

theorem last_b298 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 298)) (place_printf_core.pc code 1105)
      [0xE9, 0xD6, 0xFD, 0xFF, 0xFF] (t_b298 place_printf_core) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xD6, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1105) 0xfffffdd6 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1105) 0xfffffdd6 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 273) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b299_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 1106) (ForAllInputs (DataStorePre (π.pc code 1106) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s ((π.pc code 1106) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 1106) (.base 5 (.d32 0xfffffed0)) 0x10) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b299_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 299)) (place_printf_core.pc code 1106)
      [0x48, 0xC7, 0x85, 0xD0, 0xFE, 0xFF, 0xFF, 0x10, 0x00, 0x00, 0x00] (o_b299_0 place_printf_core)
      rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1107) := by
  have f0 := (spec_48C785D0FEFFFF10000000 (place_printf_core.pc code 1106)).facts
  have r0 := (spec_48C785D0FEFFFF10000000 (place_printf_core.pc code 1106)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (5, 5)]) (p' := place_printf_core.pc code 1107) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b299_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 1107) (ForAllInputs (DataStorePre (π.pc code 1107) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 1107) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 1107) (.base 5 (.d32 0xfffffed8)) 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b299_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1107)
      [0x48, 0xC7, 0x85, 0xD8, 0xFE, 0xFF, 0xFF, 0x04, 0x00, 0x00, 0x00] (o_b299_1 place_printf_core)
      rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1108) := by
  have f1 := (spec_48C785D8FEFFFF04000000 (place_printf_core.pc code 1107)).facts
  have r1 := (spec_48C785D8FEFFFF04000000 (place_printf_core.pc code 1107)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (5, 5)]) (p' := place_printf_core.pc code 1108) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b299_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1108) (ForAllInputs (DataStorePre (π.pc code 1108) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec8)) s ((π.pc code 1108) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 1108) (.base 5 (.d32 0xfffffec8)) 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b299_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1108)
      [0xC6, 0x85, 0xC8, 0xFE, 0xFF, 0xFF, 0x01] (o_b299_2 place_printf_core)
      rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1109) := by
  have f2 := (spec_C685C8FEFFFF01 (place_printf_core.pc code 1108)).facts
  have r2 := (spec_C685C8FEFFFF01 (place_printf_core.pc code 1108)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (5, 5)]) (p' := place_printf_core.pc code 1109) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b299_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 1109) (ForAllInputs (DataStorePre (π.pc code 1109) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1109) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 1109) 10 (.base 5 (.d32 0xffffff48)) 0x6) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b299_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1109)
      [0xC7, 0x85, 0x48, 0xFF, 0xFF, 0xFF, 0x06, 0x00, 0x00, 0x00] (o_b299_3 place_printf_core)
      rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1110) := by
  have f3 := (spec_C78548FFFFFF06000000 (place_printf_core.pc code 1109)).facts
  have r3 := (spec_C78548FFFFFF06000000 (place_printf_core.pc code 1109)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (5, 5)]) (p' := place_printf_core.pc code 1110) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b299 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 232, RegMap.args [(0, 0), (5, 5)] 59⟩)

theorem last_b299 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (5, 5)] (place_printf_core.pc code 1110)
      [0xE9, 0xE7, 0xF9, 0xFF, 0xFF] (t_b299 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xE7, 0xF9, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1110) 0xfffff9e7 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1110) 0xfffff9e7 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 232) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b300_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 1111) (ForAllInputs (DataStorePre (π.pc code 1111) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s ((π.pc code 1111) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 1111) (.base 5 (.d32 0xfffffed0)) 0x10) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b300_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 300)) (place_printf_core.pc code 1111)
      [0x48, 0xC7, 0x85, 0xD0, 0xFE, 0xFF, 0xFF, 0x10, 0x00, 0x00, 0x00] (o_b300_0 place_printf_core)
      rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1112) := by
  have f0 := (spec_48C785D0FEFFFF10000000 (place_printf_core.pc code 1111)).facts
  have r0 := (spec_48C785D0FEFFFF10000000 (place_printf_core.pc code 1111)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5), (14, 14)]) (p' := place_printf_core.pc code 1112) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b300_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 1112) (ForAllInputs (DataStorePre (π.pc code 1112) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 1112) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 1112) (.base 5 (.d32 0xfffffed8)) 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b300_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1112)
      [0x48, 0xC7, 0x85, 0xD8, 0xFE, 0xFF, 0xFF, 0x04, 0x00, 0x00, 0x00] (o_b300_1 place_printf_core)
      rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1113) := by
  have f1 := (spec_48C785D8FEFFFF04000000 (place_printf_core.pc code 1112)).facts
  have r1 := (spec_48C785D8FEFFFF04000000 (place_printf_core.pc code 1112)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (14, 14)]) (p' := place_printf_core.pc code 1113) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b300_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1113) (ForAllInputs (DataStorePre (π.pc code 1113) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec8)) s ((π.pc code 1113) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 1113) (.base 5 (.d32 0xfffffec8)) 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b300_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1113)
      [0xC6, 0x85, 0xC8, 0xFE, 0xFF, 0xFF, 0x01] (o_b300_2 place_printf_core)
      rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1114) := by
  have f2 := (spec_C685C8FEFFFF01 (place_printf_core.pc code 1113)).facts
  have r2 := (spec_C685C8FEFFFF01 (place_printf_core.pc code 1113)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(5, 5), (14, 14)]) (p' := place_printf_core.pc code 1114) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b300_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 1114) (ForAllInputs (DataStorePre (π.pc code 1114) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1114) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 1114) 10 (.base 5 (.d32 0xffffff48)) 0x6) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b300_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1114)
      [0xC7, 0x85, 0x48, 0xFF, 0xFF, 0xFF, 0x06, 0x00, 0x00, 0x00] (o_b300_3 place_printf_core)
      rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1115) := by
  have f3 := (spec_C78548FFFFFF06000000 (place_printf_core.pc code 1114)).facts
  have r3 := (spec_C78548FFFFFF06000000 (place_printf_core.pc code 1114)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(5, 5), (14, 14)]) (p' := place_printf_core.pc code 1115) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b300 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 233, RegMap.args [(5, 5), (14, 14)] 59⟩)

theorem last_b300 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (14, 14)] (place_printf_core.pc code 1115)
      [0xE9, 0xD0, 0xF9, 0xFF, 0xFF] (t_b300 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xD0, 0xF9, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1115) 0xfffff9d0 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1115) 0xfffff9d0 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 233) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b301_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1116) (movR32M32LowEffect (π.pc code 1116) 6 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1116) (ForAllInputs (DataLoadPre (π.pc code 1116) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 1116) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 1116) 6 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b301_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 301)) (place_printf_core.pc code 1116)
      [0x8B, 0x37] (o_b301_0 place_printf_core)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1117) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1116) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1116) (fun s => AddrMode.addr (.base 7 .none) s ((place_printf_core.pc code 1116) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (place_printf_core.pc code 1116) 6 (.base 7 .none))
      [.gpr 7] [] [.reg 6, .rip] :=
    ((movR32M32LowEffect_footprint (place_printf_core.pc code 1116) 6 (.base 7 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x37]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_printf_core.pc code 1116) 6 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_printf_core.pc code 1116) 6 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1117) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b301_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1117) (movR32R32Effect (π.pc code 1117) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1117) (fun s => s.RIP = (π.pc code 1117)) (movR32R32Effect (π.pc code 1117) 2 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b301_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1117)
      [0x89, 0xD2] (o_b301_1 place_printf_core)
      rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1118) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1117) (fun s => s.RIP = (place_printf_core.pc code 1117)) (movR32R32Effect (place_printf_core.pc code 1117) 2 2 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_printf_core.pc code 1117) 2 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_printf_core.pc code 1117) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_printf_core.pc code 1117) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1118) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b301_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1118) (subR64Imm8Effect (π.pc code 1118) 7 0x4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 1118) (fun s => s.RIP = (π.pc code 1118)) (subR64Imm8Effect (π.pc code 1118) 7 0x4) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b301_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1118)
      [0x48, 0x83, 0xEF, 0x04] (o_b301_2 place_printf_core)
      rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1119) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1118) (fun s => s.RIP = (place_printf_core.pc code 1118)) (subR64Imm8Effect (place_printf_core.pc code 1118) 7 0x4)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_printf_core.pc code 1118) 7 0x4).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEF, 0x04]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_printf_core.pc code 1118) 0x48 0xef 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_printf_core.pc code 1118) 0x48 0xef 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1119) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b301_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1119) (shlR64ClEffect (π.pc code 1119) 3 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55, 1]
    (.letOp (n := 62) (.exec (π.pc code 1119) (fun s => s.RIP = (π.pc code 1119)) (shlR64ClEffect (π.pc code 1119) 3 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 1]
    (.nil))

theorem instr_b301_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1119)
      [0x48, 0xD3, 0xE6] (o_b301_3 place_printf_core)
      rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1120) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1119) (fun s => s.RIP = (place_printf_core.pc code 1119)) (shlR64ClEffect (place_printf_core.pc code 1119) 3 6)
      [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] :=
    ((shlR64ClEffect_footprint (place_printf_core.pc code 1119) 3 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xD3, 0xE6]) f3
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_cl_effect_step (place_printf_core.pc code 1119) 0x48 0xe6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_cl_effect_exact (place_printf_core.pc code 1119) 0x48 0xe6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1120) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.printf_core
