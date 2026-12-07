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

private theorem spec_898564FFFFFF (p : BitVec 64) :
    EngineSpec p [0x89, 0x85, 0x64, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s (p + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect p 0 (.base 5 (.d32 0xffffff64)))
      [.gpr 0, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x85, 0x64, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff64))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_488BBDE8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0xBD, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 7 (.base 5 (.d32 0xfffffee8)))
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xBD, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_F68530FFFFFF20 (p : BitVec 64) :
    EngineSpec p [0xF6, 0x85, 0x30, 0xFF, 0xFF, 0xFF, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s (p + BitVec.ofNat 64 7)) 1)) (testM8Imm8Effect p 7 (.base 5 (.d32 0xffffff30)) 0x20)
      [.gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x85, 0x30, 0xFF, 0xFF, 0xFF, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data p (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data p (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testM8Imm8Effect_footprint p 7 (.base 5 (.d32 0xffffff30)) 0x20).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488985E8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movM64R64Effect p 0 (.base 5 (.d32 0xfffffee8)))
      [.gpr 0, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4C8D7D80 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x8D, 0x7D, 0x80] (fun s => s.RIP = p) (leaR64Effect p 15 (.base 5 (.d8 0x80)))
      [.gpr 5] [] [.reg 15, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x7D, 0x80]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x4c (by kernel_decide) 7 (.base 5 (.d8 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x4c (by kernel_decide) 7 (.base 5 (.d8 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 15 (.base 5 (.d8 0x80))).facts pre_rip)

private theorem spec_4C89FE (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xFE] (fun s => s.RIP = p) (movR64R64Effect p 6 15)
      [.gpr 15] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 6 15).facts pre_rip)

private theorem spec_89F9 (p : BitVec 64) :
    EngineSpec p [0x89, 0xF9] (fun s => s.RIP = p) (movR32R32Effect p 2 1 7)
      [.gpr 7] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xf9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xf9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 1 7).facts pre_rip)

private theorem spec_F7D9 (p : BitVec 64) :
    EngineSpec p [0xF7, 0xD9] (fun s => s.RIP = p) (negR32Effect p 2 1)
      [.gpr 1] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xD9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step p 0xd9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact p 0xd9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((negR32Effect_footprint p 2 1).facts pre_rip)

private theorem spec_4863C9 (p : BitVec 64) :
    EngineSpec p [0x48, 0x63, 0xC9] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 1 1)
      [.gpr 1] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x48 (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x48 (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 1 1).facts pre_rip)

private theorem spec_8B8548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448985F8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0xF8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xfffffef8)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0xF8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_488B85E8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 0 (.base 5 (.d32 0xfffffee8)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x85, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B9D20FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x9D, 0x20, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 11 (.base 5 (.d32 0xffffff20)))
      [.gpr 5] [] [.reg 11, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x9D, 0x20, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 11 (.base 5 (.d32 0xffffff20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B85F8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x85, 0xF8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 8 (.base 5 (.d32 0xfffffef8)))
      [.gpr 5] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x85, 0xF8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4889C8 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC8] (fun s => s.RIP = p) (movR64R64Effect p 0 1)
      [.gpr 1] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 0 1).facts pre_rip)

private theorem spec_4883EE01 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xEE, 0x01] (fun s => s.RIP = p) (subR64Imm8Effect p 6 0x1)
      [.gpr 6] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEE, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xee 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xee 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 6 0x1).facts pre_rip)

private theorem spec_49F7E1 (p : BitVec 64) :
    EngineSpec p [0x49, 0xF7, 0xE1] (fun s => s.RIP = p) (mulR64Effect p 9)
      [.gpr 9, .gpr 0] [] [.reg 0, .reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xF7, 0xE1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mul_r64_effect_step p 0x49 0xe1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mul_r64_effect_exact p 0x49 0xe1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulR64Effect_footprint p 9).facts pre_rip)

private theorem spec_48C1EA03 (p : BitVec 64) :
    EngineSpec p [0x48, 0xC1, 0xEA, 0x03] (fun s => s.RIP = p) (shrR64Effect p 4 2 3)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xEA, 0x03]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step p 0x48 0xea 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact p 0x48 0xea 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shrR64Effect_footprint p 4 2 3).facts pre_rip)

private theorem spec_488D0492 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x04, 0x92] (fun s => s.RIP = p) (leaR64Effect p 0 (.sib 2 (some 2) 2 .none))
      [.gpr 2, .gpr 2] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x04, 0x92]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 0 (.sib 2 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 0 (.sib 2 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 0 (.sib 2 (some 2) 2 .none)).facts pre_rip)

private theorem spec_4801C0 (p : BitVec 64) :
    EngineSpec p [0x48, 0x01, 0xC0] (fun s => s.RIP = p) (addR64R64Effect p 0 0)
      [.gpr 0, .gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x48 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x48 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 0 0).facts pre_rip)

private theorem spec_4829C1 (p : BitVec 64) :
    EngineSpec p [0x48, 0x29, 0xC1] (fun s => s.RIP = p) (subR64R64Effect p 1 0)
      [.gpr 1, .gpr 0] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step p 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact p 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64R64Effect_footprint p 1 0).facts pre_rip)

private theorem spec_83C130 (p : BitVec 64) :
    EngineSpec p [0x83, 0xC1, 0x30] (fun s => s.RIP = p) (addR32Imm8Effect p 3 1 0x30)
      [.gpr 1] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC1, 0x30]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step p 0xc1 0x30 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact p 0xc1 0x30 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 3 1 0x30).facts pre_rip)

private theorem spec_880E (p : BitVec 64) :
    EngineSpec p [0x88, 0x0E] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 6 .none) s (p + BitVec.ofNat 64 2)) 1)) (movM8R8Effect p 2 1 (.base 6 .none))
      [.gpr 1, .gpr 6] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x88, 0x0E]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_r8_effect_step_data p 1 (by kernel_decide) (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_r8_effect_exact_data p 1 (by kernel_decide) (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM8R8Effect_footprint p 2 1 (.base 6 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4889D1 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xD1] (fun s => s.RIP = p) (movR64R64Effect p 1 2)
      [.gpr 2] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 1 2).facts pre_rip)

private theorem spec_4883F909 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xF9, 0x09] (fun s => s.RIP = p) (cmpR64Imm8Effect p 1 0x9)
      [.gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF9, 0x09]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step p 0x48 0xf9 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact p 0x48 0xf9 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64Imm8Effect_footprint p 1 0x9).facts pre_rip)

private theorem spec_4885C9 (p : BitVec 64) :
    EngineSpec p [0x48, 0x85, 0xC9] (fun s => s.RIP = p) (testR64R64Effect p 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step p 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact p 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR64R64Effect_footprint p 1 1).facts pre_rip)

private theorem spec_448B8D48FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x8D, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 9 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x8D, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 1 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 1 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 9 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_C640012E (p : BitVec 64) :
    EngineSpec p [0xC6, 0x40, 0x01, 0x2E] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s (p + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect p (.base 0 (.d8 0x1)) 0x2e)
      [.gpr 0] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x40, 0x01, 0x2E]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data p (.base 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2e)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data p (.base 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2e)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM8Imm8Effect_footprint p (.base 0 (.d8 0x1)) 0x2e).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_48638548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x63, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 7)) 4)) (movsxdR64M32Effect p 7 0 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0x85, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64M32Effect_footprint p 7 0 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C29F9 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x29, 0xF9] (fun s => s.RIP = p) (subR64R64Effect p 1 15)
      [.gpr 1, .gpr 15] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x29, 0xF9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step p 0x4c 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact p 0x4c 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64R64Effect_footprint p 1 15).facts pre_rip)

private theorem spec_8BB548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0xB5, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 6 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0xB5, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 6 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 6 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 6 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4889BD00FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xBD, 0x00, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s (p + BitVec.ofNat 64 7)) 8)) (movM64R64Effect p 7 (.base 5 (.d32 0xffffff00)))
      [.gpr 7, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xBD, 0x00, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 7 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_85F6 (p : BitVec 64) :
    EngineSpec p [0x85, 0xF6] (fun s => s.RIP = p) (testR32R32Effect p 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 6 6).facts pre_rip)

noncomputable def o_b239_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 880) (subR32Imm8Effect (π.pc code 880) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 880) (fun s => s.RIP = (π.pc code 880)) (subR32Imm8Effect (π.pc code 880) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b239_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 239)) (place_printf_core.pc code 880)
      [0x83, 0xE8, 0x01] (o_b239_0 place_printf_core)
      rmap%[(0, 55), (5, 5), (8, 8)] (place_printf_core.pc code 881) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 880) (fun s => s.RIP = (place_printf_core.pc code 880)) (subR32Imm8Effect (place_printf_core.pc code 880) 3 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_printf_core.pc code 880) 3 0 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE8, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place_printf_core.pc code 880) 0xe8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place_printf_core.pc code 880) 0xe8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (5, 5), (8, 8)]) (p' := place_printf_core.pc code 881) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b239 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.exec (π.pc code 881) (ForAllInputs (DataStorePre (π.pc code 881) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s ((π.pc code 881) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 881) 0 (.base 5 (.d32 0xffffff64))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.terminate (.br ⟨.local 240, RegMap.args [(0, 55), (5, 5), (8, 8)] 58⟩))

theorem last_b239 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (5, 5), (8, 8)] (place_printf_core.pc code 881)
      [0x89, 0x85, 0x64, 0xFF, 0xFF, 0xFF] (t_b239 place_printf_core) := by
  have f1 := (spec_898564FFFFFF (place_printf_core.pc code 881)).facts
  have r1 := (spec_898564FFFFFF (place_printf_core.pc code 881)).run cm blockCode
  exact InstrLast.ofInside (n := 57) (InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 55), (5, 5), (8, 8)]) (p' := (place_printf_core.pc code 882)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b240_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 882) (movR64M64Effect (π.pc code 882) 7 (.base 5 (.d32 0xfffffee8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 882) (ForAllInputs (DataLoadPre (π.pc code 882) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 882) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 882) 7 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b240_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 240)) (place_printf_core.pc code 882)
      [0x48, 0x8B, 0xBD, 0xE8, 0xFE, 0xFF, 0xFF] (o_b240_0 place_printf_core)
      rmap%[(5, 5), (7, 55), (8, 8)] (place_printf_core.pc code 883) := by
  have f0 := (spec_488BBDE8FEFFFF (place_printf_core.pc code 882)).facts
  have r0 := (spec_488BBDE8FEFFFF (place_printf_core.pc code 882)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (7, 55), (8, 8)]) (p' := place_printf_core.pc code 883) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b240_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 883) (testM8Imm8Effect (π.pc code 883) 7 (.base 5 (.d32 0xffffff30)) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 883) (ForAllInputs (DataLoadPre (π.pc code 883) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((π.pc code 883) + BitVec.ofNat 64 7)) 1)) (testM8Imm8Effect (π.pc code 883) 7 (.base 5 (.d32 0xffffff30)) 0x20) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b240_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (7, 55), (8, 8)] (place_printf_core.pc code 883)
      [0xF6, 0x85, 0x30, 0xFF, 0xFF, 0xFF, 0x20] (o_b240_1 place_printf_core)
      rmap%[(5, 5), (7, 55), (8, 8), (19, 57)] (place_printf_core.pc code 884) := by
  have f1 := (spec_F68530FFFFFF20 (place_printf_core.pc code 883)).facts
  have r1 := (spec_F68530FFFFFF20 (place_printf_core.pc code 883)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(5, 5), (7, 55), (8, 8), (19, 57)]) (p' := place_printf_core.pc code 884) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b240_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 884) (movR32M32Effect (π.pc code 884) 14 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 5] []) (.reg (.gpr 14))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 884) (ForAllInputs (DataLoadPre (π.pc code 884) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 884) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 884) 14 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b240_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(5, 5), (7, 55), (8, 8), (19, 57)] (place_printf_core.pc code 884)
      [0x44, 0x8B, 0xB5, 0xF0, 0xFE, 0xFF, 0xFF] (o_b240_2 place_printf_core)
      rmap%[(5, 5), (7, 55), (8, 8), (14, 59), (19, 57)] (place_printf_core.pc code 885) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 884) (ForAllInputs (DataLoadPre (place_printf_core.pc code 884) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((place_printf_core.pc code 884) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (place_printf_core.pc code 884) 14 (.base 5 (.d32 0xfffffef0)))
      [.gpr 5] [] [.reg 14, .rip] :=
    ((movR32M32Effect_footprint (place_printf_core.pc code 884) 14 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0xB5, 0xF0, 0xFE, 0xFF, 0xFF]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_printf_core.pc code 884) 0x44 (by kernel_decide) 6 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_printf_core.pc code 884) 0x44 (by kernel_decide) 6 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(5, 5), (7, 55), (8, 8), (14, 59), (19, 57)]) (p' := place_printf_core.pc code 885) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b240_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 885) (leaR64Effect (π.pc code 885) 0 (.base 7 (.d8 0x9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 885) (fun s => s.RIP = (π.pc code 885)) (leaR64Effect (π.pc code 885) 0 (.base 7 (.d8 0x9))) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b240_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(5, 5), (7, 55), (8, 8), (14, 59), (19, 57)] (place_printf_core.pc code 885)
      [0x48, 0x8D, 0x47, 0x09] (o_b240_3 place_printf_core)
      rmap%[(0, 61), (5, 5), (7, 55), (8, 8), (14, 59), (19, 57)] (place_printf_core.pc code 886) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 885) (fun s => s.RIP = (place_printf_core.pc code 885)) (leaR64Effect (place_printf_core.pc code 885) 0 (.base 7 (.d8 0x9)))
      [.gpr 7] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 885) 0 (.base 7 (.d8 0x9))).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x47, 0x09]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 885) 0x48 (by kernel_decide) 0 (.base 7 (.d8 0x9)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 885) 0x48 (by kernel_decide) 0 (.base 7 (.d8 0x9)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (5, 5), (7, 55), (8, 8), (14, 59), (19, 57)]) (p' := place_printf_core.pc code 886) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b240_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 886) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 886) 4 0 7)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[61, 55, 57]
    (.letOp (n := 64) (.exec (π.pc code 886) (fun s => s.RIP = (π.pc code 886)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 886) 4 0 7)) (Reg.operands [.gpr 0, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[61, 55, 57]
    (.nil))

theorem instr_b240_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (5, 5), (7, 55), (8, 8), (14, 59), (19, 57)] (place_printf_core.pc code 886)
      [0x48, 0x0F, 0x44, 0xC7] (o_b240_4 place_printf_core)
      rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (14, 59), (19, 57)] (place_printf_core.pc code 887) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 886) (fun s => s.RIP = (place_printf_core.pc code 886)) (atFlags (condHolds 4) (cmovR64R64Effect (place_printf_core.pc code 886) 4 0 7))
      [.gpr 0, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 0, .rip] :=
    ((cmovR64R64Effect_footprint (place_printf_core.pc code 886) 4 0 7 4).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x0F, 0x44, 0xC7]) f4
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place_printf_core.pc code 886) 4 0x48 (by kernel_decide) 0xc7 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place_printf_core.pc code 886) 4 0x48 (by kernel_decide) 0xc7 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (14, 59), (19, 57)]) (p' := place_printf_core.pc code 887) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b240_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 887) (fun s => s.RIP = (π.pc code 887)) (addR32Imm8Effect (π.pc code 887) 4 14 0x2) (Reg.operands [.gpr 14] [])) #v[59]
    (.nil)

theorem instr_b240_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (14, 59), (19, 57)] (place_printf_core.pc code 887)
      [0x41, 0x83, 0xC6, 0x02] (o_b240_5 place_printf_core)
      rmap%[(0, 63), (5, 5), (7, 55), (8, 8)] (place_printf_core.pc code 888) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 887) (fun s => s.RIP = (place_printf_core.pc code 887)) (addR32Imm8Effect (place_printf_core.pc code 887) 4 14 0x2)
      [.gpr 14] [] [.reg 14, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_printf_core.pc code 887) 4 14 0x2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC6, 0x02]) f5
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step (place_printf_core.pc code 887) 0x41 0xc6 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact (place_printf_core.pc code 887) 0x41 0xc6 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 63), (5, 5), (7, 55), (8, 8)]) (p' := place_printf_core.pc code 888) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b240_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 888) (cmpMImm8Effect (π.pc code 888) 7 32 (.base 5 (.d32 0xffffff48)) 0xf) (EffectPart.reads (.flag .CF) [.gpr 5] []) (.flag .CF)) #v[5]
    (.letOp (n := 67) (.out (π.pc code 888) (cmpMImm8Effect (π.pc code 888) 7 32 (.base 5 (.d32 0xffffff48)) 0xf) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 68) (.exec (π.pc code 888) (ForAllInputs (DataLoadPre (π.pc code 888) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 888) + BitVec.ofNat 64 7)) 4)) (cmpMImm8Effect (π.pc code 888) 7 32 (.base 5 (.d32 0xffffff48)) 0xf) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)))

theorem instr_b240_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 63), (5, 5), (7, 55), (8, 8)] (place_printf_core.pc code 888)
      [0x83, 0xBD, 0x48, 0xFF, 0xFF, 0xFF, 0x0F] (o_b240_6 place_printf_core)
      rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)] (place_printf_core.pc code 889) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 888) (ForAllInputs (DataLoadPre (place_printf_core.pc code 888) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((place_printf_core.pc code 888) + BitVec.ofNat 64 7)) 4)) (cmpMImm8Effect (place_printf_core.pc code 888) 7 32 (.base 5 (.d32 0xffffff48)) 0xf)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpMImm8Effect32_footprint (place_printf_core.pc code 888) 7 (.base 5 (.d32 0xffffff48)) 0xf).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xBD, 0x48, 0xFF, 0xFF, 0xFF, 0x0F]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data (place_printf_core.pc code 888) (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xf)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data (place_printf_core.pc code 888) (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xf)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f6 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f6 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)]) (p' := place_printf_core.pc code 889) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b240_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 889) (ForAllInputs (DataStorePre (π.pc code 889) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 889) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 889) 0 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[63, 5]
    (.nil)

theorem instr_b240_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)] (place_printf_core.pc code 889)
      [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b240_7 place_printf_core)
      rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)] (place_printf_core.pc code 890) := by
  have f7 := (spec_488985E8FEFFFF (place_printf_core.pc code 889)).facts
  have r7 := (spec_488985E8FEFFFF (place_printf_core.pc code 889)).run cm blockCode
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)]) (p' := place_printf_core.pc code 890) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b240 (_π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.pure (condOp 6)) #v[66, 67]
    (.terminate (.condBr (Fin.last 70) ⟨.local 242, RegMap.args [(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)] 71⟩ ⟨.local 241, RegMap.args [(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)] 71⟩))

theorem last_b240 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 63), (5, 5), (7, 55), (8, 8), (16, 66), (19, 67)] (place_printf_core.pc code 890)
      [0x76, 0x26] (t_b240 place_printf_core) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x26])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 890) 6 0x26))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 890) 6 0x26))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 70) r8 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 242) (fall := place_printf_core.blockAddr code 241) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b241_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 891) (movR32M32LowEffect (π.pc code 891) 7 (.base 5 (.d32 0xffffff64))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 891) (ForAllInputs (DataLoadPre (π.pc code 891) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s ((π.pc code 891) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 891) 7 (.base 5 (.d32 0xffffff64))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b241_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 241)) (place_printf_core.pc code 891)
      [0x8B, 0xBD, 0x64, 0xFF, 0xFF, 0xFF] (o_b241_0 place_printf_core)
      rmap%[(5, 5), (7, 55)] (place_printf_core.pc code 892) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 891) (ForAllInputs (DataLoadPre (place_printf_core.pc code 891) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s ((place_printf_core.pc code 891) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (place_printf_core.pc code 891) 7 (.base 5 (.d32 0xffffff64)))
      [.gpr 5] [] [.reg 7, .rip] :=
    ((movR32M32LowEffect_footprint (place_printf_core.pc code 891) 7 (.base 5 (.d32 0xffffff64))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0xBD, 0x64, 0xFF, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_printf_core.pc code 891) 7 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_printf_core.pc code 891) 7 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (7, 55)]) (p' := place_printf_core.pc code 892) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 892) (leaR64Effect (π.pc code 892) 15 (.base 5 (.d8 0x80))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 5] []) (.reg (.gpr 15))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 892) (fun s => s.RIP = (π.pc code 892)) (leaR64Effect (π.pc code 892) 15 (.base 5 (.d8 0x80))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b241_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (7, 55)] (place_printf_core.pc code 892)
      [0x4C, 0x8D, 0x7D, 0x80] (o_b241_1 place_printf_core)
      rmap%[(5, 5), (7, 55), (15, 57)] (place_printf_core.pc code 893) := by
  have f1 := (spec_4C8D7D80 (place_printf_core.pc code 892)).facts
  have r1 := (spec_4C8D7D80 (place_printf_core.pc code 892)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(5, 5), (7, 55), (15, 57)]) (p' := place_printf_core.pc code 893) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 893) (movR64Imm64Effect (π.pc code 893) 9 0xcccccccccccccccd) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 893) (fun s => s.RIP = (π.pc code 893)) (movR64Imm64Effect (π.pc code 893) 9 0xcccccccccccccccd) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b241_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(5, 5), (7, 55), (15, 57)] (place_printf_core.pc code 893)
      [0x49, 0xB9, 0xCD, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC] (o_b241_2 place_printf_core)
      rmap%[(5, 5), (7, 55), (9, 59), (15, 57)] (place_printf_core.pc code 894) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 893) (fun s => s.RIP = (place_printf_core.pc code 893)) (movR64Imm64Effect (place_printf_core.pc code 893) 9 0xcccccccccccccccd)
      [] [] [.reg 9, .rip] :=
    ((movR64Imm64Effect_footprint (place_printf_core.pc code 893) 9 0xcccccccccccccccd).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xB9, 0xCD, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step (place_printf_core.pc code 893) 0x49 0xb9 (by kernel_decide) (by kernel_decide) 0xcccccccccccccccd) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact (place_printf_core.pc code 893) 0x49 0xb9 (by kernel_decide) (by kernel_decide) 0xcccccccccccccccd) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(5, 5), (7, 55), (9, 59), (15, 57)]) (p' := place_printf_core.pc code 894) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 894) (movR64R64Effect (π.pc code 894) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 894) (fun s => s.RIP = (π.pc code 894)) (movR64R64Effect (π.pc code 894) 6 15) (Reg.operands [.gpr 15] [])) #v[57]
    (.nil))

theorem instr_b241_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(5, 5), (7, 55), (9, 59), (15, 57)] (place_printf_core.pc code 894)
      [0x4C, 0x89, 0xFE] (o_b241_3 place_printf_core)
      rmap%[(5, 5), (6, 61), (7, 55), (9, 59), (15, 57)] (place_printf_core.pc code 895) := by
  have f3 := (spec_4C89FE (place_printf_core.pc code 894)).facts
  have r3 := (spec_4C89FE (place_printf_core.pc code 894)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(5, 5), (6, 61), (7, 55), (9, 59), (15, 57)]) (p' := place_printf_core.pc code 895) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 895) (movR32R32Effect (π.pc code 895) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 895) (fun s => s.RIP = (π.pc code 895)) (movR32R32Effect (π.pc code 895) 2 1 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b241_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(5, 5), (6, 61), (7, 55), (9, 59), (15, 57)] (place_printf_core.pc code 895)
      [0x89, 0xF9] (o_b241_4 place_printf_core)
      rmap%[(1, 63), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57)] (place_printf_core.pc code 896) := by
  have f4 := (spec_89F9 (place_printf_core.pc code 895)).facts
  have r4 := (spec_89F9 (place_printf_core.pc code 895)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 63), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57)]) (p' := place_printf_core.pc code 896) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 896) (negR32Effect (π.pc code 896) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 896) (negR32Effect (π.pc code 896) 2 1) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 896) (fun s => s.RIP = (π.pc code 896)) (negR32Effect (π.pc code 896) 2 1) (Reg.operands [.gpr 1] [])) #v[63]
    (.nil)))

theorem instr_b241_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(1, 63), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57)] (place_printf_core.pc code 896)
      [0xF7, 0xD9] (o_b241_5 place_printf_core)
      rmap%[(1, 65), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] (place_printf_core.pc code 897) := by
  have f5 := (spec_F7D9 (place_printf_core.pc code 896)).facts
  have r5 := (spec_F7D9 (place_printf_core.pc code 896)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(1, 65), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)]) (p' := place_printf_core.pc code 897) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 897) (atFlags (condHolds 8) (cmovR32R32Effect (π.pc code 897) 3 1 7)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 1))) #v[65, 55, 66]
    (.letOp (n := 69) (.exec (π.pc code 897) (fun s => s.RIP = (π.pc code 897)) (atFlags (condHolds 8) (cmovR32R32Effect (π.pc code 897) 3 1 7)) (Reg.operands [.gpr 1, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[65, 55, 66]
    (.nil))

theorem instr_b241_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(1, 65), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] (place_printf_core.pc code 897)
      [0x0F, 0x48, 0xCF] (o_b241_6 place_printf_core)
      rmap%[(1, 68), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] (place_printf_core.pc code 898) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 897) (fun s => s.RIP = (place_printf_core.pc code 897)) (atFlags (condHolds 8) (cmovR32R32Effect (place_printf_core.pc code 897) 3 1 7))
      [.gpr 1, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF] [.reg 1, .rip] :=
    ((cmovR32R32Effect_footprint (place_printf_core.pc code 897) 3 1 7 8).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x48, 0xCF]) f6
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step (place_printf_core.pc code 897) 8 0xcf (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact (place_printf_core.pc code 897) 8 0xcf (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(1, 68), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)]) (p' := place_printf_core.pc code 898) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b241_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 898) (movsxdR64R32Effect (π.pc code 898) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[68]
    (.letOp (n := 71) (.exec (π.pc code 898) (fun s => s.RIP = (π.pc code 898)) (movsxdR64R32Effect (π.pc code 898) 3 1 1) (Reg.operands [.gpr 1] [])) #v[68]
    (.nil))

theorem instr_b241_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(1, 68), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] (place_printf_core.pc code 898)
      [0x48, 0x63, 0xC9] (o_b241_7 place_printf_core)
      rmap%[(1, 70), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] (place_printf_core.pc code 899) := by
  have f7 := (spec_4863C9 (place_printf_core.pc code 898)).facts
  have r7 := (spec_4863C9 (place_printf_core.pc code 898)).run cm blockCode
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(1, 70), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)]) (p' := place_printf_core.pc code 899) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b241 (_π : Placement) : Body LinuxUser.KernelData 72 :=
  .terminate (.br ⟨.local 247, RegMap.args [(1, 70), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] 72⟩)

theorem last_b241 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 70), (5, 5), (6, 61), (7, 55), (9, 59), (15, 57), (20, 66)] (place_printf_core.pc code 899)
      [0xE9, 0xA5, 0x00, 0x00, 0x00] (t_b241 place_printf_core) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xA5, 0x00, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 899) 0xa5 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 899) 0xa5 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 72) r8 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 247) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b242_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 900) (ForAllInputs (DataLoadPre (π.pc code 900) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 900) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 900) 0 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b242_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 242)) (place_printf_core.pc code 900)
      [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (o_b242_0 place_printf_core)
      rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 901) := by
  have f0 := (spec_8B8548FFFFFF (place_printf_core.pc code 900)).facts
  have r0 := (spec_8B8548FFFFFF (place_printf_core.pc code 900)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5), (8, 8)]) (p' := place_printf_core.pc code 901) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b242_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 901) (ForAllInputs (DataLoadPre (π.pc code 901) (fun s => AddrMode.addr (.rip (π.rel32 code 32)) s ((π.pc code 901) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 901) 8 0 (.rip (π.rel32 code 32))) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b242_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 901)
      [0xF2, 0x0F, 0x10, 0x05, 0xAF, 0x92, 0x00, 0x00] (o_b242_1 place_printf_core)
      rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 902) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 901) (ForAllInputs (DataLoadPre (place_printf_core.pc code 901) (fun s => AddrMode.addr (.rip (place_printf_core.rel32 code 32)) s ((place_printf_core.pc code 901) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place_printf_core.pc code 901) 8 0 (.rip (place_printf_core.rel32 code 32)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place_printf_core.pc code 901) 8 0 (.rip (place_printf_core.rel32 code 32))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0xAF, 0x92, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place_printf_core.pc code 901) 0 (.rip (place_printf_core.rel32 code 32)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place_printf_core.pc code 901) 0 (.rip (place_printf_core.rel32 code 32)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (8, 8)]) (p' := place_printf_core.pc code 902) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b242_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 902) (fun s => s.RIP = (π.pc code 902)) (movR32Imm32Effect (π.pc code 902) 5 7 0x3f) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b242_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 902)
      [0xBF, 0x3F, 0x00, 0x00, 0x00] (o_b242_2 place_printf_core)
      rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 903) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 902) (fun s => s.RIP = (place_printf_core.pc code 902)) (movR32Imm32Effect (place_printf_core.pc code 902) 5 7 0x3f)
      [] [] [.reg 7, .rip] :=
    ((movR32Imm32Effect_footprint (place_printf_core.pc code 902) 5 7 0x3f).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x3F, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_printf_core.pc code 902) 0xbf (by kernel_decide) 0x3f) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_printf_core.pc code 902) 0xbf (by kernel_decide) 0x3f) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(5, 5), (8, 8)]) (p' := place_printf_core.pc code 903) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b242_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 903) (ForAllInputs (DataStorePre (π.pc code 903) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 903) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 903) 8 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b242_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 903)
      [0x44, 0x89, 0x85, 0xF8, 0xFE, 0xFF, 0xFF] (o_b242_3 place_printf_core)
      rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 904) := by
  have f3 := (spec_448985F8FEFFFF (place_printf_core.pc code 903)).facts
  have r3 := (spec_448985F8FEFFFF (place_printf_core.pc code 903)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(5, 5), (8, 8)]) (p' := place_printf_core.pc code 904) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b242 (π : Placement) : Body LinuxUser.KernelData 59 :=
  cutBlock (π.pc code 904)

theorem last_b242 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (8, 8)] (place_printf_core.pc code 904)
      [0xDB, 0xBD, 0x00, 0xFF, 0xFF, 0xFF] (t_b242 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b243_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 905) (ForAllInputs (DataLoadPre (π.pc code 905) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 905) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 905) 0 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b243_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 243)) (place_printf_core.pc code 905)
      [0x48, 0x8B, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b243_0 place_printf_core)
      rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 906) := by
  have f0 := (spec_488B85E8FEFFFF (place_printf_core.pc code 905)).facts
  have r0 := (spec_488B85E8FEFFFF (place_printf_core.pc code 905)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)]) (p' := place_printf_core.pc code 906) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b243_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 906) (ForAllInputs (DataLoadPre (π.pc code 906) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((π.pc code 906) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 906) 11 (.base 5 (.d32 0xffffff20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b243_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 906)
      [0x44, 0x8B, 0x9D, 0x20, 0xFF, 0xFF, 0xFF] (o_b243_1 place_printf_core)
      rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 907) := by
  have f1 := (spec_448B9D20FFFFFF (place_printf_core.pc code 906)).facts
  have r1 := (spec_448B9D20FFFFFF (place_printf_core.pc code 906)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)]) (p' := place_printf_core.pc code 907) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b243_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 907) (ForAllInputs (DataStorePre (π.pc code 907) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 907) + BitVec.ofNat 64 8)) 8)) (movsdM64XmmEffect (π.pc code 907) 8 0 (.base 5 (.d32 0xffffff40))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[23, 5]
    (.nil)

theorem instr_b243_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 907)
      [0xF2, 0x0F, 0x11, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b243_2 place_printf_core)
      rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 908) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 907) (ForAllInputs (DataStorePre (place_printf_core.pc code 907) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((place_printf_core.pc code 907) + BitVec.ofNat 64 8)) 8)) (movsdM64XmmEffect (place_printf_core.pc code 907) 8 0 (.base 5 (.d32 0xffffff40)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place_printf_core.pc code 907) 8 0 (.base 5 (.d32 0xffffff40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x85, 0x40, 0xFF, 0xFF, 0xFF]) f2
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data (place_printf_core.pc code 907) 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data (place_printf_core.pc code 907) 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)]) (p' := place_printf_core.pc code 908) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b243_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 908) (ForAllInputs (DataLoadPre (π.pc code 908) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 908) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 908) 8 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b243_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 908)
      [0x44, 0x8B, 0x85, 0xF8, 0xFE, 0xFF, 0xFF] (o_b243_3 place_printf_core)
      rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 909) := by
  have f3 := (spec_448B85F8FEFFFF (place_printf_core.pc code 908)).facts
  have r3 := (spec_448B85F8FEFFFF (place_printf_core.pc code 908)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)]) (p' := place_printf_core.pc code 909) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b243_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 909) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 909) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 909) + BitVec.ofNat 64 6)) 8))) (fld64Effect (π.pc code 909) 6 (.base 5 (.d32 0xffffff40))) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 5] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 5]
    (.nil)

theorem instr_b243_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(5, 5), (23, 23), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51)] (place_printf_core.pc code 909)
      [0xDD, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b243_4 place_printf_core)
      rmap%[(5, 5), (23, 23), (51, 51)] (place_printf_core.pc code 910) := by
  have x4 : EngineSpec (place_printf_core.pc code 909) [0xDD, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (X87Guard false (ForAllInputs (DataLoadPre (place_printf_core.pc code 909) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((place_printf_core.pc code 909) + BitVec.ofNat 64 6)) 8))) (fld64Effect (place_printf_core.pc code 909) 6 (.base 5 (.d32 0xffffff40)))
      [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 5] [] [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .ftw, .fsw, .fcc, .fpuPtr, .rip] :=
    (fld64EngineSpec (place_printf_core.pc code 909) [] (.base 5 (.d32 0xffffff40)) (by decide) (X87Prefixes.legacy (.base 5 (.d32 0xffffff40)) rfl rfl) rfl (by decide) (by decide) (by decide))
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(5, 5), (23, 23), (51, 51)]) (p' := place_printf_core.pc code 910) x4.facts (x4.run cm blockCode) (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b243 (π : Placement) : Body LinuxUser.KernelData 60 :=
  cutBlock (π.pc code 910)

theorem last_b243 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (23, 23), (51, 51)] (place_printf_core.pc code 910)
      [0xDB, 0xAD, 0x00, 0xFF, 0xFF, 0xFF] (t_b243 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b244 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 911)

theorem last_b244 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 244)) (place_printf_core.pc code 911)
      [0xD8, 0xC1] (t_b244 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b245 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 912)

theorem last_b245 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 245)) (place_printf_core.pc code 912)
      [0xD9, 0xE0] (t_b245 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b246_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 913) (movR64R64Effect (π.pc code 913) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 913) (fun s => s.RIP = (π.pc code 913)) (movR64R64Effect (π.pc code 913) 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b246_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 246)) (place_printf_core.pc code 913)
      [0x48, 0x89, 0xC8] (o_b246_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 914) := by
  have f0 := (spec_4889C8 (place_printf_core.pc code 913)).facts
  have r0 := (spec_4889C8 (place_printf_core.pc code 913)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 914) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 914) (subR64Imm8Effect (π.pc code 914) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 914) (fun s => s.RIP = (π.pc code 914)) (subR64Imm8Effect (π.pc code 914) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b246_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 914)
      [0x48, 0x83, 0xEE, 0x01] (o_b246_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 915) := by
  have f1 := (spec_4883EE01 (place_printf_core.pc code 914)).facts
  have r1 := (spec_4883EE01 (place_printf_core.pc code 914)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 915) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 915) (mulR64Effect (π.pc code 915) 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9, .gpr 0] []) (.reg (.gpr 2))) #v[9, 55]
    (.letOp (n := 60) (.exec (π.pc code 915) (fun s => s.RIP = (π.pc code 915)) (mulR64Effect (π.pc code 915) 9) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 55]
    (.nil))

theorem instr_b246_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 915)
      [0x49, 0xF7, 0xE1] (o_b246_2 place_printf_core)
      rmap%[(1, 1), (2, 59), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 916) := by
  have f2 := (spec_49F7E1 (place_printf_core.pc code 915)).facts
  have r2 := (spec_49F7E1 (place_printf_core.pc code 915)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 59), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 916) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 916) (shrR64Effect (π.pc code 916) 4 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 916) (fun s => s.RIP = (π.pc code 916)) (shrR64Effect (π.pc code 916) 4 2 3) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.nil))

theorem instr_b246_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 59), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 916)
      [0x48, 0xC1, 0xEA, 0x03] (o_b246_3 place_printf_core)
      rmap%[(1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 917) := by
  have f3 := (spec_48C1EA03 (place_printf_core.pc code 916)).facts
  have r3 := (spec_48C1EA03 (place_printf_core.pc code 916)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 917) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 917) (leaR64Effect (π.pc code 917) 0 (.sib 2 (some 2) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 2] []) (.reg (.gpr 0))) #v[61, 61]
    (.letOp (n := 64) (.exec (π.pc code 917) (fun s => s.RIP = (π.pc code 917)) (leaR64Effect (π.pc code 917) 0 (.sib 2 (some 2) 2 .none)) (Reg.operands [.gpr 2, .gpr 2] [])) #v[61, 61]
    (.nil))

theorem instr_b246_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 917)
      [0x48, 0x8D, 0x04, 0x92] (o_b246_4 place_printf_core)
      rmap%[(0, 63), (1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 918) := by
  have f4 := (spec_488D0492 (place_printf_core.pc code 917)).facts
  have r4 := (spec_488D0492 (place_printf_core.pc code 917)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 918) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 918) (addR64R64Effect (π.pc code 918) 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[63, 63]
    (.letOp (n := 66) (.exec (π.pc code 918) (fun s => s.RIP = (π.pc code 918)) (addR64R64Effect (π.pc code 918) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[63, 63]
    (.nil))

theorem instr_b246_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 918)
      [0x48, 0x01, 0xC0] (o_b246_5 place_printf_core)
      rmap%[(0, 65), (1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 919) := by
  have f5 := (spec_4801C0 (place_printf_core.pc code 918)).facts
  have r5 := (spec_4801C0 (place_printf_core.pc code 918)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 919) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 919) (subR64R64Effect (π.pc code 919) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[1, 65]
    (.letOp (n := 68) (.exec (π.pc code 919) (fun s => s.RIP = (π.pc code 919)) (subR64R64Effect (π.pc code 919) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 65]
    (.nil))

theorem instr_b246_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 65), (1, 1), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 919)
      [0x48, 0x29, 0xC1] (o_b246_6 place_printf_core)
      rmap%[(0, 65), (1, 67), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 920) := by
  have f6 := (spec_4829C1 (place_printf_core.pc code 919)).facts
  have r6 := (spec_4829C1 (place_printf_core.pc code 919)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 65), (1, 67), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 920) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 920) (addR32Imm8Effect (π.pc code 920) 3 1 0x30) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 920) (fun s => s.RIP = (π.pc code 920)) (addR32Imm8Effect (π.pc code 920) 3 1 0x30) (Reg.operands [.gpr 1] [])) #v[67]
    (.nil))

theorem instr_b246_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 65), (1, 67), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 920)
      [0x83, 0xC1, 0x30] (o_b246_7 place_printf_core)
      rmap%[(0, 65), (1, 69), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 921) := by
  have f7 := (spec_83C130 (place_printf_core.pc code 920)).facts
  have r7 := (spec_83C130 (place_printf_core.pc code 920)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 65), (1, 69), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 921) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b246_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 921) (ForAllInputs (DataStorePre (π.pc code 921) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 921) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 921) 2 1 (.base 6 .none)) (Reg.operands [.gpr 1, .gpr 6] [])) #v[69, 57]
    (.nil)

theorem instr_b246_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 65), (1, 69), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 921)
      [0x88, 0x0E] (o_b246_8 place_printf_core)
      rmap%[(0, 65), (1, 69), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 922) := by
  have f8 := (spec_880E (place_printf_core.pc code 921)).facts
  have r8 := (spec_880E (place_printf_core.pc code 921)).run cm blockCode
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 65), (1, 69), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := place_printf_core.pc code 922) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b246 (π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.out (π.pc code 922) (movR64R64Effect (π.pc code 922) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 73) (.exec (π.pc code 922) (fun s => s.RIP = (π.pc code 922)) (movR64R64Effect (π.pc code 922) 1 2) (Reg.operands [.gpr 2] [])) #v[61]
    (.terminate (.br ⟨.local 247, RegMap.args [(0, 65), (1, 72), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] 74⟩)))

theorem last_b246 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 65), (1, 69), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)] (place_printf_core.pc code 922)
      [0x48, 0x89, 0xD1] (t_b246 place_printf_core) := by
  have f9 := (spec_4889D1 (place_printf_core.pc code 922)).facts
  have r9 := (spec_4889D1 (place_printf_core.pc code 922)).run cm blockCode
  refine InstrLast.ofInside (n := 72) (InstrLastInside.out (n := 72) f9 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 73) (ρ' := rmap%[(0, 65), (1, 72), (2, 61), (5, 5), (6, 57), (7, 7), (9, 9), (15, 15)]) (p' := (place_printf_core.pc code 923)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 74) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b247_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 923) (cmpR64Imm8Effect (π.pc code 923) 1 0x9) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 923) (cmpR64Imm8Effect (π.pc code 923) 1 0x9) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 923) (fun s => s.RIP = (π.pc code 923)) (cmpR64Imm8Effect (π.pc code 923) 1 0x9) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil)))

theorem instr_b247_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 247)) (place_printf_core.pc code 923)
      [0x48, 0x83, 0xF9, 0x09] (o_b247_0 place_printf_core)
      rmap%[(1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15), (16, 55), (19, 56)] (place_printf_core.pc code 924) := by
  have f0 := (spec_4883F909 (place_printf_core.pc code 923)).facts
  have r0 := (spec_4883F909 (place_printf_core.pc code 923)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15), (16, 55), (19, 56)]) (p' := place_printf_core.pc code 924) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b247 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 246, RegMap.args [(1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15), (16, 55), (19, 56)] 59⟩ ⟨.local 248, RegMap.args [(1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15), (16, 55), (19, 56)] 59⟩))

theorem last_b247 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (5, 5), (6, 6), (7, 7), (9, 9), (15, 15), (16, 55), (19, 56)] (place_printf_core.pc code 924)
      [0x77, 0xDA] (t_b247 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0xDA])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 924) 7 0xda))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 924) 7 0xda))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 246) (fall := place_printf_core.blockAddr code 248) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b248_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 925) (testR64R64Effect (π.pc code 925) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 925) (fun s => s.RIP = (π.pc code 925)) (testR64R64Effect (π.pc code 925) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.nil))

theorem instr_b248_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 248)) (place_printf_core.pc code 925)
      [0x48, 0x85, 0xC9] (o_b248_0 place_printf_core)
      rmap%[(1, 1), (5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] (place_printf_core.pc code 926) := by
  have f0 := (spec_4885C9 (place_printf_core.pc code 925)).facts
  have r0 := (spec_4885C9 (place_printf_core.pc code 925)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (5, 5), (6, 6), (7, 7), (15, 15), (19, 55)]) (p' := place_printf_core.pc code 926) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b248 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 250, RegMap.args [(1, 1), (5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] 58⟩ ⟨.local 249, RegMap.args [(1, 1), (5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] 58⟩))

theorem last_b248 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] (place_printf_core.pc code 926)
      [0x74, 0x09] (t_b248 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x09])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 926) 4 0x9))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 926) 4 0x9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 250) (fall := place_printf_core.blockAddr code 249) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b249_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 927) (addR32Imm8Effect (π.pc code 927) 3 1 0x30) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 927) (fun s => s.RIP = (π.pc code 927)) (addR32Imm8Effect (π.pc code 927) 3 1 0x30) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b249_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 249)) (place_printf_core.pc code 927)
      [0x83, 0xC1, 0x30] (o_b249_0 place_printf_core)
      rmap%[(1, 55), (5, 5), (6, 6), (7, 7), (15, 15)] (place_printf_core.pc code 928) := by
  have f0 := (spec_83C130 (place_printf_core.pc code 927)).facts
  have r0 := (spec_83C130 (place_printf_core.pc code 927)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (5, 5), (6, 6), (7, 7), (15, 15)]) (p' := place_printf_core.pc code 928) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b249_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 928) (subR64Imm8Effect (π.pc code 928) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 928) (fun s => s.RIP = (π.pc code 928)) (subR64Imm8Effect (π.pc code 928) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b249_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 55), (5, 5), (6, 6), (7, 7), (15, 15)] (place_printf_core.pc code 928)
      [0x48, 0x83, 0xEE, 0x01] (o_b249_1 place_printf_core)
      rmap%[(1, 55), (5, 5), (6, 57), (7, 7), (15, 15)] (place_printf_core.pc code 929) := by
  have f1 := (spec_4883EE01 (place_printf_core.pc code 928)).facts
  have r1 := (spec_4883EE01 (place_printf_core.pc code 928)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 55), (5, 5), (6, 57), (7, 7), (15, 15)]) (p' := place_printf_core.pc code 929) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b249 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.exec (π.pc code 929) (ForAllInputs (DataStorePre (π.pc code 929) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 929) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 929) 2 1 (.base 6 .none)) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 57]
    (.terminate (.br ⟨.local 250, RegMap.args [(1, 55), (5, 5), (6, 57), (7, 7), (15, 15)] 60⟩))

theorem last_b249 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 55), (5, 5), (6, 57), (7, 7), (15, 15)] (place_printf_core.pc code 929)
      [0x88, 0x0E] (t_b249 place_printf_core) := by
  have f2 := (spec_880E (place_printf_core.pc code 929)).facts
  have r2 := (spec_880E (place_printf_core.pc code 929)).run cm blockCode
  exact InstrLast.ofInside (n := 59) (InstrLastInside.exec (n := 59) (ρ' := rmap%[(1, 55), (5, 5), (6, 57), (7, 7), (15, 15)]) (p' := (place_printf_core.pc code 930)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b250_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 930) (cmpR64R64Effect (π.pc code 930) 6 15) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 15] []) (.flag .ZF)) #v[6, 15]
    (.letOp (n := 56) (.exec (π.pc code 930) (fun s => s.RIP = (π.pc code 930)) (cmpR64R64Effect (π.pc code 930) 6 15) (Reg.operands [.gpr 6, .gpr 15] [])) #v[6, 15]
    (.nil))

theorem instr_b250_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 250)) (place_printf_core.pc code 930)
      [0x4C, 0x39, 0xFE] (o_b250_0 place_printf_core)
      rmap%[(5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] (place_printf_core.pc code 931) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 930) (fun s => s.RIP = (place_printf_core.pc code 930)) (cmpR64R64Effect (place_printf_core.pc code 930) 6 15)
      [.gpr 6, .gpr 15] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_printf_core.pc code 930) 6 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xFE]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_printf_core.pc code 930) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_printf_core.pc code 930) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (6, 6), (7, 7), (15, 15), (19, 55)]) (p' := place_printf_core.pc code 931) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b250 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 252, RegMap.args [(5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] 58⟩ ⟨.local 251, RegMap.args [(5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] 58⟩))

theorem last_b250 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (6, 6), (7, 7), (15, 15), (19, 55)] (place_printf_core.pc code 931)
      [0x74, 0x6B] (t_b250 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x6B])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 931) 4 0x6b))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 931) 4 0x6b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 252) (fall := place_printf_core.blockAddr code 251) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b251_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 932) (fun s => s.RIP = (π.pc code 932)) (sarR32Effect (π.pc code 932) 3 7 31) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.nil)

theorem instr_b251_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 251)) (place_printf_core.pc code 932)
      [0xC1, 0xFF, 0x1F] (o_b251_0 place_printf_core)
      rmap%[(5, 5)] (place_printf_core.pc code 933) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 932) (fun s => s.RIP = (place_printf_core.pc code 932)) (sarR32Effect (place_printf_core.pc code 932) 3 7 31)
      [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    ((sarR32Effect_footprint (place_printf_core.pc code 932) 3 7 31).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xFF, 0x1F]) f0
    (fun tsc pf => (StepEffectAt.of_model (sar_r32_imm8_effect_step (place_printf_core.pc code 932) 0xff 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r32_imm8_effect_exact (place_printf_core.pc code 932) 0xff 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5)]) (p' := place_printf_core.pc code 933) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b251_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 933) (ForAllInputs (DataLoadPre (π.pc code 933) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 933) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 933) 9 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b251_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5)] (place_printf_core.pc code 933)
      [0x44, 0x8B, 0x8D, 0x48, 0xFF, 0xFF, 0xFF] (o_b251_1 place_printf_core)
      rmap%[(5, 5)] (place_printf_core.pc code 934) := by
  have f1 := (spec_448B8D48FFFFFF (place_printf_core.pc code 933)).facts
  have r1 := (spec_448B8D48FFFFFF (place_printf_core.pc code 933)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5)]) (p' := place_printf_core.pc code 934) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b251 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 934)

theorem last_b251 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5)] (place_printf_core.pc code 934)
      [0xD9, 0xEE] (t_b251 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b252_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 935) (ForAllInputs (DataStorePre (π.pc code 935) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff7f)) s ((π.pc code 935) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 935) (.base 5 (.d32 0xffffff7f)) 0x30) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b252_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 252)) (place_printf_core.pc code 935)
      [0xC6, 0x85, 0x7F, 0xFF, 0xFF, 0xFF, 0x30] (o_b252_0 place_printf_core)
      rmap%[(5, 5), (7, 7)] (place_printf_core.pc code 936) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 935) (ForAllInputs (DataStorePre (place_printf_core.pc code 935) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff7f)) s ((place_printf_core.pc code 935) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (place_printf_core.pc code 935) (.base 5 (.d32 0xffffff7f)) 0x30)
      [.gpr 5] [] [.rip] :=
    ((movM8Imm8Effect_footprint (place_printf_core.pc code 935) (.base 5 (.d32 0xffffff7f)) 0x30).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x85, 0x7F, 0xFF, 0xFF, 0xFF, 0x30]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place_printf_core.pc code 935) (.base 5 (.d32 0xffffff7f)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x30)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place_printf_core.pc code 935) (.base 5 (.d32 0xffffff7f)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x30)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5), (7, 7)]) (p' := place_printf_core.pc code 936) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b252_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 936) (fun s => s.RIP = (π.pc code 936)) (leaR64Effect (π.pc code 936) 6 (.base 5 (.d32 0xffffff7f))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b252_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5), (7, 7)] (place_printf_core.pc code 936)
      [0x48, 0x8D, 0xB5, 0x7F, 0xFF, 0xFF, 0xFF] (o_b252_1 place_printf_core)
      rmap%[(5, 5), (7, 7)] (place_printf_core.pc code 937) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 936) (fun s => s.RIP = (place_printf_core.pc code 936)) (leaR64Effect (place_printf_core.pc code 936) 6 (.base 5 (.d32 0xffffff7f)))
      [.gpr 5] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 936) 6 (.base 5 (.d32 0xffffff7f))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0xB5, 0x7F, 0xFF, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 936) 0x48 (by kernel_decide) 6 (.base 5 (.d32 0xffffff7f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 936) 0x48 (by kernel_decide) 6 (.base 5 (.d32 0xffffff7f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (7, 7)]) (p' := place_printf_core.pc code 937) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b252 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 251, RegMap.args [(5, 5), (7, 7)] 57⟩)

theorem last_b252 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (7, 7)] (place_printf_core.pc code 937)
      [0xEB, 0x85] (t_b252 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x85])
    (fun hl => (jmp_rel8_effect_step_data (place_printf_core.pc code 937) 0x85 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_printf_core.pc code 937) 0x85 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 251) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b253 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 938)

theorem last_b253 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 253)) (place_printf_core.pc code 938)
      [0xD9, 0xC1] (t_b253 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b254_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 939) (testR8R8Effect (π.pc code 939) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 939) (fun s => s.RIP = (π.pc code 939)) (testR8R8Effect (π.pc code 939) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.nil))

theorem instr_b254_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 254)) (place_printf_core.pc code 939)
      [0x45, 0x84, 0xD2] (o_b254_0 place_printf_core)
      rmap%[(0, 0), (10, 10), (19, 55)] (place_printf_core.pc code 940) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 939) (fun s => s.RIP = (place_printf_core.pc code 939)) (testR8R8Effect (place_printf_core.pc code 939) 3 10 10)
      [.gpr 10, .gpr 10] [] [.flags, .rip] :=
    ((testR8R8Effect_footprint (place_printf_core.pc code 939) 3 10 10).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x84, 0xD2]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_rex_effect_step (place_printf_core.pc code 939) 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_rex_effect_exact (place_printf_core.pc code 939) 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (10, 10), (19, 55)]) (p' := place_printf_core.pc code 940) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b254 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 261, RegMap.args [(0, 0), (10, 10), (19, 55)] 58⟩ ⟨.local 255, RegMap.args [(0, 0), (10, 10), (19, 55)] 58⟩))

theorem last_b254 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (10, 10), (19, 55)] (place_printf_core.pc code 940)
      [0x0F, 0x85, 0x80, 0x00, 0x00, 0x00] (t_b254 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x80, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 940) 5 0x80))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 940) 5 0x80))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 261) (fall := place_printf_core.blockAddr code 255) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b255 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 941)

theorem last_b255 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 255)) (place_printf_core.pc code 941)
      [0xDD, 0xD8] (t_b255 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b256_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 942) (ForAllInputs (DataStorePre (π.pc code 942) (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s ((π.pc code 942) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 942) (.base 0 (.d8 0x1)) 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil)

theorem instr_b256_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 256)) (place_printf_core.pc code 942)
      [0xC6, 0x40, 0x01, 0x2E] (o_b256_0 place_printf_core)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 943) := by
  have f0 := (spec_C640012E (place_printf_core.pc code 942)).facts
  have r0 := (spec_C640012E (place_printf_core.pc code 942)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 943) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b256 (π : Placement) : Body LinuxUser.KernelData 56 :=
  .letOp (n := 56) (.out (π.pc code 943) (leaR64Effect (π.pc code 943) 2 (.base 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 943) (fun s => s.RIP = (π.pc code 943)) (leaR64Effect (π.pc code 943) 2 (.base 0 (.d8 0x2))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 257, RegMap.args [(0, 0), (2, 56), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)))

theorem last_b256 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 943)
      [0x48, 0x8D, 0x50, 0x02] (t_b256 place_printf_core) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 943) (fun s => s.RIP = (place_printf_core.pc code 943)) (leaR64Effect (place_printf_core.pc code 943) 2 (.base 0 (.d8 0x2)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 943) 2 (.base 0 (.d8 0x2))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x50, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 943) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 943) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 56) (InstrLastInside.out (n := 56) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 0), (2, 56), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_printf_core.pc code 944)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b257_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 944) (movR64M64Effect (π.pc code 944) 6 (.base 5 (.d32 0xffffff20))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 944) (ForAllInputs (DataLoadPre (π.pc code 944) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((π.pc code 944) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 944) 6 (.base 5 (.d32 0xffffff20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b257_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 257)) (place_printf_core.pc code 944)
      [0x48, 0x8B, 0xB5, 0x20, 0xFF, 0xFF, 0xFF] (o_b257_0 place_printf_core)
      rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 945) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 944) (ForAllInputs (DataLoadPre (place_printf_core.pc code 944) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((place_printf_core.pc code 944) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_printf_core.pc code 944) 6 (.base 5 (.d32 0xffffff20)))
      [.gpr 5] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_printf_core.pc code 944) 6 (.base 5 (.d32 0xffffff20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xB5, 0x20, 0xFF, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_printf_core.pc code 944) 0x48 (by kernel_decide) 6 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_printf_core.pc code 944) 0x48 (by kernel_decide) 6 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 945) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 945) (movR32Imm32Effect (π.pc code 945) 5 1 0x7ffffffd) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 945) (fun s => s.RIP = (π.pc code 945)) (movR32Imm32Effect (π.pc code 945) 5 1 0x7ffffffd) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b257_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 945)
      [0xB9, 0xFD, 0xFF, 0xFF, 0x7F] (o_b257_1 place_printf_core)
      rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 946) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 945) (fun s => s.RIP = (place_printf_core.pc code 945)) (movR32Imm32Effect (place_printf_core.pc code 945) 5 1 0x7ffffffd)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place_printf_core.pc code 945) 5 1 0x7ffffffd).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0xFD, 0xFF, 0xFF, 0x7F]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_printf_core.pc code 945) 0xb9 (by kernel_decide) 0x7ffffffd) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_printf_core.pc code 945) 0xb9 (by kernel_decide) 0x7ffffffd) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 946) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 946) (movsxdR64M32Effect (π.pc code 946) 7 0 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 946) (ForAllInputs (DataLoadPre (π.pc code 946) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 946) + BitVec.ofNat 64 7)) 4)) (movsxdR64M32Effect (π.pc code 946) 7 0 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b257_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 946)
      [0x48, 0x63, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (o_b257_2 place_printf_core)
      rmap%[(0, 59), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 947) := by
  have f2 := (spec_48638548FFFFFF (place_printf_core.pc code 946)).facts
  have r2 := (spec_48638548FFFFFF (place_printf_core.pc code 946)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 947) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 947) (subR64R64Effect (π.pc code 947) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 6] []) (.reg (.gpr 15))) #v[15, 55]
    (.letOp (n := 62) (.exec (π.pc code 947) (fun s => s.RIP = (π.pc code 947)) (subR64R64Effect (π.pc code 947) 15 6) (Reg.operands [.gpr 15, .gpr 6] [])) #v[15, 55]
    (.nil))

theorem instr_b257_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 947)
      [0x49, 0x29, 0xF7] (o_b257_3 place_printf_core)
      rmap%[(0, 59), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 948) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 947) (fun s => s.RIP = (place_printf_core.pc code 947)) (subR64R64Effect (place_printf_core.pc code 947) 15 6)
      [.gpr 15, .gpr 6] [] [.reg 15, .flags, .rip] :=
    ((subR64R64Effect_footprint (place_printf_core.pc code 947) 15 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x29, 0xF7]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place_printf_core.pc code 947) 0x49 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place_printf_core.pc code 947) 0x49 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 948) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 948) (subR64R64Effect (π.pc code 948) 1 15) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 15] []) (.reg (.gpr 1))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 948) (fun s => s.RIP = (π.pc code 948)) (subR64R64Effect (π.pc code 948) 1 15) (Reg.operands [.gpr 1, .gpr 15] [])) #v[57, 61]
    (.nil))

theorem instr_b257_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 948)
      [0x4C, 0x29, 0xF9] (o_b257_4 place_printf_core)
      rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 949) := by
  have f4 := (spec_4C29F9 (place_printf_core.pc code 948)).facts
  have r4 := (spec_4C29F9 (place_printf_core.pc code 948)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 949) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 949) (ForAllInputs (DataStorePre (π.pc code 949) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((π.pc code 949) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 949) 15 (.base 5 (.d32 0xffffff30))) (Reg.operands [.gpr 15, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b257_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 949)
      [0x4C, 0x89, 0xBD, 0x30, 0xFF, 0xFF, 0xFF] (o_b257_5 place_printf_core)
      rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 950) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 949) (ForAllInputs (DataStorePre (place_printf_core.pc code 949) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((place_printf_core.pc code 949) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 949) 15 (.base 5 (.d32 0xffffff30)))
      [.gpr 15, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 949) 15 (.base 5 (.d32 0xffffff30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xBD, 0x30, 0xFF, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 949) 0x4c (by kernel_decide) 7 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 949) 0x4c (by kernel_decide) 7 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 950) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b257_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 950) (movsxdR64R32Effect (π.pc code 950) 3 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 14] []) (.reg (.gpr 15))) #v[14]
    (.letOp (n := 67) (.exec (π.pc code 950) (fun s => s.RIP = (π.pc code 950)) (movsxdR64R32Effect (π.pc code 950) 3 15 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b257_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 950)
      [0x4D, 0x63, 0xFE] (o_b257_6 place_printf_core)
      rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 951) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 950) (fun s => s.RIP = (place_printf_core.pc code 950)) (movsxdR64R32Effect (place_printf_core.pc code 950) 3 15 14)
      [.gpr 14] [] [.reg 15, .rip] :=
    ((movsxdR64R32Effect_footprint (place_printf_core.pc code 950) 3 15 14).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xFE]) f6
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_printf_core.pc code 950) 0x4d (by kernel_decide) 0xfe (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_printf_core.pc code 950) 0x4d (by kernel_decide) 0xfe (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f6 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 951) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 951) (subR64R64Effect (π.pc code 951) 1 15) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 15] []) (.reg (.gpr 1))) #v[63, 66]
    (.letOp (n := 69) (.exec (π.pc code 951) (fun s => s.RIP = (π.pc code 951)) (subR64R64Effect (π.pc code 951) 1 15) (Reg.operands [.gpr 1, .gpr 15] [])) #v[63, 66]
    (.nil))

theorem instr_b257_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 951)
      [0x4C, 0x29, 0xF9] (o_b257_7 place_printf_core)
      rmap%[(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 952) := by
  have f7 := (spec_4C29F9 (place_printf_core.pc code 951)).facts
  have r7 := (spec_4C29F9 (place_printf_core.pc code 951)).run cm blockCode
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 952) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b257_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 74 :=
  .letOp (n := 70) (.out (π.pc code 952) (cmpR64R64Effect (π.pc code 952) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[59, 68]
    (.letOp (n := 71) (.out (π.pc code 952) (cmpR64R64Effect (π.pc code 952) 0 1) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 1] []) (.flag .SF)) #v[59, 68]
    (.letOp (n := 72) (.out (π.pc code 952) (cmpR64R64Effect (π.pc code 952) 0 1) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 1] []) (.flag .OF)) #v[59, 68]
    (.letOp (n := 73) (.exec (π.pc code 952) (fun s => s.RIP = (π.pc code 952)) (cmpR64R64Effect (π.pc code 952) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[59, 68]
    (.nil))))

theorem instr_b257_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 952)
      [0x48, 0x39, 0xC8] (o_b257_8 place_printf_core)
      rmap%[(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (19, 70), (20, 71), (21, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 953) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 952) (fun s => s.RIP = (place_printf_core.pc code 952)) (cmpR64R64Effect (place_printf_core.pc code 952) 0 1)
      [.gpr 0, .gpr 1] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_printf_core.pc code 952) 0 1).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC8]) f8
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_printf_core.pc code 952) 0x48 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_printf_core.pc code 952) 0x48 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f8 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 71) f8 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 72) f8 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (19, 70), (20, 71), (21, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 953) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b257 (_π : Placement) : Body LinuxUser.KernelData 74 :=
  .letOp (n := 74) (.pure (condOp 15)) #v[70, 71, 72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 389, RegMap.args [(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (19, 70), (20, 71), (21, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ ⟨.local 258, RegMap.args [(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (19, 70), (20, 71), (21, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩))

theorem last_b257 (cm blockCode : CodeMap) :
    InstrLast (n := 74) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 59), (1, 68), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 66), (19, 70), (20, 71), (21, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 953)
      [0x0F, 0x8F, 0x14, 0x08, 0x00, 0x00] (t_b257 place_printf_core) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0x14, 0x08, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 953) 15 0x814))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 953) 15 0x814))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 74) r9 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 389) (fall := place_printf_core.blockAddr code 258) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b258_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 954) (movR64R64Effect (π.pc code 954) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 954) (fun s => s.RIP = (π.pc code 954)) (movR64R64Effect (π.pc code 954) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b258_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 258)) (place_printf_core.pc code 954)
      [0x48, 0x89, 0xD7] (o_b258_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 955) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 954) (fun s => s.RIP = (place_printf_core.pc code 954)) (movR64R64Effect (place_printf_core.pc code 954) 7 2)
      [.gpr 2] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_printf_core.pc code 954) 7 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD7]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_printf_core.pc code 954) 0x48 0xd7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_printf_core.pc code 954) 0x48 0xd7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 955) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b258_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 955) (movR32M32LowEffect (π.pc code 955) 6 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 955) (ForAllInputs (DataLoadPre (π.pc code 955) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 955) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 955) 6 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b258_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 955)
      [0x8B, 0xB5, 0x48, 0xFF, 0xFF, 0xFF] (o_b258_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 956) := by
  have f1 := (spec_8BB548FFFFFF (place_printf_core.pc code 955)).facts
  have r1 := (spec_8BB548FFFFFF (place_printf_core.pc code 955)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 956) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b258_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 956) (subR64R64Effect (π.pc code 956) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 12] []) (.reg (.gpr 7))) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 956) (fun s => s.RIP = (π.pc code 956)) (subR64R64Effect (π.pc code 956) 7 12) (Reg.operands [.gpr 7, .gpr 12] [])) #v[55, 12]
    (.nil))

theorem instr_b258_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 956)
      [0x4C, 0x29, 0xE7] (o_b258_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 957) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 956) (fun s => s.RIP = (place_printf_core.pc code 956)) (subR64R64Effect (place_printf_core.pc code 956) 7 12)
      [.gpr 7, .gpr 12] [] [.reg 7, .flags, .rip] :=
    ((subR64R64Effect_footprint (place_printf_core.pc code 956) 7 12).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x29, 0xE7]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place_printf_core.pc code 956) 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place_printf_core.pc code 956) 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 957) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b258_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 957) (ForAllInputs (DataStorePre (π.pc code 957) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 957) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 957) 7 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 7, .gpr 5] [])) #v[59, 5]
    (.nil)

theorem instr_b258_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 957)
      [0x48, 0x89, 0xBD, 0x00, 0xFF, 0xFF, 0xFF] (o_b258_3 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 958) := by
  have f3 := (spec_4889BD00FFFFFF (place_printf_core.pc code 957)).facts
  have r3 := (spec_4889BD00FFFFFF (place_printf_core.pc code 957)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 958) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b258_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 958) (testR32R32Effect (π.pc code 958) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 63) (.exec (π.pc code 958) (fun s => s.RIP = (π.pc code 958)) (testR32R32Effect (π.pc code 958) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[57, 57]
    (.nil))

theorem instr_b258_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 958)
      [0x85, 0xF6] (o_b258_4 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 959) := by
  have f4 := (spec_85F6 (place_printf_core.pc code 958)).facts
  have r4 := (spec_85F6 (place_printf_core.pc code 958)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 959) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b258 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 267, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 259, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b258 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 959)
      [0x0F, 0x84, 0x87, 0x00, 0x00, 0x00] (t_b258 place_printf_core) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x87, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 959) 4 0x87))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 959) 4 0x87))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 267) (fall := place_printf_core.blockAddr code 259) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.printf_core
