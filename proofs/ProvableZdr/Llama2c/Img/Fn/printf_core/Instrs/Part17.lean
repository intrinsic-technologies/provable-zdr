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

private theorem spec_4939D6 (p : BitVec 64) :
    EngineSpec p [0x49, 0x39, 0xD6] (fun s => s.RIP = p) (cmpR64R64Effect p 14 2)
      [.gpr 14, .gpr 2] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x39, 0xD6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x49 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x49 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 14 2).facts pre_rip)

private theorem spec_A801 (p : BitVec 64) :
    EngineSpec p [0xA8, 0x01] (fun s => s.RIP = p) (testAlImm8Effect p 0x1)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xA8, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_al_imm8_effect_step p 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_al_imm8_effect_exact p 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testAlImm8Effect_footprint p 0x1).facts pre_rip)

private theorem spec_4939CA (p : BitVec 64) :
    EngineSpec p [0x49, 0x39, 0xCA] (fun s => s.RIP = p) (cmpR64R64Effect p 10 1)
      [.gpr 10, .gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x39, 0xCA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x49 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x49 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 10 1).facts pre_rip)

private theorem spec_81FF00CA9A3B (p : BitVec 64) :
    EngineSpec p [0x81, 0xFF, 0x00, 0xCA, 0x9A, 0x3B] (fun s => s.RIP = p) (cmpR32Imm32Effect p 6 7 0x3b9aca00)
      [.gpr 7] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xFF, 0x00, 0xCA, 0x9A, 0x3B]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step p 0xff 0x3b9aca00 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact p 0xff 0x3b9aca00 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm32Effect_footprint p 6 7 0x3b9aca00).facts pre_rip)

private theorem spec_F641FC01 (p : BitVec 64) :
    EngineSpec p [0xF6, 0x41, 0xFC, 0x01] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 1 (.d8 0xfc)) s (p + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect p 4 (.base 1 (.d8 0xfc)) 0x1)
      [.gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x41, 0xFC, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data p (.base 1 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data p (.base 1 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testM8Imm8Effect_footprint p 4 (.base 1 (.d8 0xfc)) 0x1).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B85F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xfffffef0)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_488B85E8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 0 (.base 5 (.d32 0xfffffee8)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x85, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8901 (p : BitVec 64) :
    EngineSpec p [0x89, 0x01] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 1 .none) s (p + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect p 0 (.base 1 .none))
      [.gpr 0, .gpr 1] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.base 1 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_488D5104 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x51, 0x04] (fun s => s.RIP = p) (leaR64Effect p 2 (.base 1 (.d8 0x4)))
      [.gpr 1] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x51, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 2 (.base 1 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 2 (.base 1 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 2 (.base 1 (.d8 0x4))).facts pre_rip)

private theorem spec_01F8 (p : BitVec 64) :
    EngineSpec p [0x01, 0xF8] (fun s => s.RIP = p) (addR32R32Effect p 2 0 7)
      [.gpr 0, .gpr 7] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xF8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step p 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact p 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32R32Effect_footprint p 2 0 7).facts pre_rip)

private theorem spec_4983EA04 (p : BitVec 64) :
    EngineSpec p [0x49, 0x83, 0xEA, 0x04] (fun s => s.RIP = p) (subR64Imm8Effect p 10 0x4)
      [.gpr 10] [] [.reg 10, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEA, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x49 0xea 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x49 0xea 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 10 0x4).facts pre_rip)

private theorem spec_488B85F8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x85, 0xF8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 0 (.base 5 (.d32 0xfffffef8)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x85, 0xF8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_418B12 (p : BitVec 64) :
    EngineSpec p [0x41, 0x8B, 0x12] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 10 .none) s (p + BitVec.ofNat 64 3)) 4)) (movR32M32Effect p 2 (.base 10 .none))
      [.gpr 10] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8B, 0x12]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x41 (by kernel_decide) 2 (.base 10 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x41 (by kernel_decide) 2 (.base 10 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 2 (.base 10 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C29D0 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x29, 0xD0] (fun s => s.RIP = p) (subR64R64Effect p 0 10)
      [.gpr 0, .gpr 10] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x29, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step p 0x4c 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact p 0x4c 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64R64Effect_footprint p 0 10).facts pre_rip)

private theorem spec_48C1F802 (p : BitVec 64) :
    EngineSpec p [0x48, 0xC1, 0xF8, 0x02] (fun s => s.RIP = p) (sarR64Effect p 4 0 2)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xF8, 0x02]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sar_r64_imm8_effect_step p 0x48 0xf8 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r64_imm8_effect_exact p 0x48 0xf8 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((sarR64Effect_footprint p 4 0 2).facts pre_rip)

private theorem spec_8D34C0 (p : BitVec 64) :
    EngineSpec p [0x8D, 0x34, 0xC0] (fun s => s.RIP = p) (leaR32Effect p 3 6 (.sib 0 (some 0) 3 .none))
      [.gpr 0, .gpr 0] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x34, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step p 6 (.sib 0 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact p 6 (.sib 0 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 3 6 (.sib 0 (some 0) 3 .none)).facts pre_rip)

private theorem spec_B80A000000 (p : BitVec 64) :
    EngineSpec p [0xB8, 0x0A, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 0 0xa)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x0A, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xb8 (by kernel_decide) 0xa) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xb8 (by kernel_decide) 0xa) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 0 0xa).facts pre_rip)

private theorem spec_8D0480 (p : BitVec 64) :
    EngineSpec p [0x8D, 0x04, 0x80] (fun s => s.RIP = p) (leaR32Effect p 3 0 (.sib 0 (some 0) 2 .none))
      [.gpr 0, .gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x04, 0x80]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step p 0 (.sib 0 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact p 0 (.sib 0 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 3 0 (.sib 0 (some 0) 2 .none)).facts pre_rip)

private theorem spec_83C601 (p : BitVec 64) :
    EngineSpec p [0x83, 0xC6, 0x01] (fun s => s.RIP = p) (addR32Imm8Effect p 3 6 0x1)
      [.gpr 6] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC6, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step p 0xc6 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact p 0xc6 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 3 6 0x1).facts pre_rip)

private theorem spec_01C0 (p : BitVec 64) :
    EngineSpec p [0x01, 0xC0] (fun s => s.RIP = p) (addR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_39C2 (p : BitVec 64) :
    EngineSpec p [0x39, 0xC2] (fun s => s.RIP = p) (cmpR32R32Effect p 2 2 0)
      [.gpr 2, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step p 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact p 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 2 2 0).facts pre_rip)

private theorem spec_4983EE04 (p : BitVec 64) :
    EngineSpec p [0x49, 0x83, 0xEE, 0x04] (fun s => s.RIP = p) (subR64Imm8Effect p 14 0x4)
      [.gpr 14] [] [.reg 14, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEE, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x49 0xee 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x49 0xee 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 14 0x4).facts pre_rip)

private theorem spec_4D39F2 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x39, 0xF2] (fun s => s.RIP = p) (cmpR64R64Effect p 10 14)
      [.gpr 10, .gpr 14] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x39, 0xF2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x4d 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x4d 0xf2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 10 14).facts pre_rip)

private theorem spec_4585FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xFF] (fun s => s.RIP = p) (testR32R32Effect p 3 15 15)
      [.gpr 15, .gpr 15] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 15 15).facts pre_rip)

noncomputable def o_b338_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1280) (cmpR64R64Effect (π.pc code 1280) 14 2) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 2] []) (.flag .ZF)) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 1280) (fun s => s.RIP = (π.pc code 1280)) (cmpR64R64Effect (π.pc code 1280) 14 2) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 55]
    (.nil))

theorem instr_b338_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1280)
      [0x49, 0x39, 0xD6] (o_b338_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1281) := by
  have f1 := (spec_4939D6 (place_printf_core.pc code 1280)).facts
  have r1 := (spec_4939D6 (place_printf_core.pc code 1280)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1281) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b338 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 357, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 339, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b338 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1281)
      [0x0F, 0x84, 0x89, 0x00, 0x00, 0x00] (t_b338 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x89, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1281) 4 0x89))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1281) 4 0x89))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 357) (fall := place_printf_core.blockAddr code 339) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b339_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1282) (testAlImm8Effect (π.pc code 1282) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1282) (fun s => s.RIP = (π.pc code 1282)) (testAlImm8Effect (π.pc code 1282) 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b339_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 339)) (place_printf_core.pc code 1282)
      [0xA8, 0x01] (o_b339_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] (place_printf_core.pc code 1283) := by
  have f0 := (spec_A801 (place_printf_core.pc code 1282)).facts
  have r0 := (spec_A801 (place_printf_core.pc code 1282)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)]) (p' := place_printf_core.pc code 1283) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b339 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 361, RegMap.args [(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] 58⟩ ⟨.local 340, RegMap.args [(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] 58⟩))

theorem last_b339 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] (place_printf_core.pc code 1283)
      [0x0F, 0x85, 0xA2, 0x00, 0x00, 0x00] (t_b339 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0xA2, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1283) 5 0xa2))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1283) 5 0xa2))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 361) (fall := place_printf_core.blockAddr code 340) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b340_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1284) (cmpR64R64Effect (π.pc code 1284) 10 1) (EffectPart.reads (.flag .CF) [.gpr 10, .gpr 1] []) (.flag .CF)) #v[10, 1]
    (.letOp (n := 56) (.exec (π.pc code 1284) (fun s => s.RIP = (π.pc code 1284)) (cmpR64R64Effect (π.pc code 1284) 10 1) (Reg.operands [.gpr 10, .gpr 1] [])) #v[10, 1]
    (.nil))

theorem instr_b340_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 340)) (place_printf_core.pc code 1284)
      [0x49, 0x39, 0xCA] (o_b340_0 place_printf_core)
      rmap%[(1, 1), (7, 7), (10, 10), (16, 55)] (place_printf_core.pc code 1285) := by
  have f0 := (spec_4939CA (place_printf_core.pc code 1284)).facts
  have r0 := (spec_4939CA (place_printf_core.pc code 1284)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (7, 7), (10, 10), (16, 55)]) (p' := place_printf_core.pc code 1285) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b340 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 343, RegMap.args [(1, 1), (7, 7), (10, 10), (16, 55)] 58⟩ ⟨.local 341, RegMap.args [(1, 1), (7, 7), (10, 10), (16, 55)] 58⟩))

theorem last_b340 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (7, 7), (10, 10), (16, 55)] (place_printf_core.pc code 1285)
      [0x73, 0x12] (t_b340 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0x12])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1285) 3 0x12))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1285) 3 0x12))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 343) (fall := place_printf_core.blockAddr code 341) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b341_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1286) (cmpR32Imm32Effect (π.pc code 1286) 6 7 0x3b9aca00) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1286) (fun s => s.RIP = (π.pc code 1286)) (cmpR32Imm32Effect (π.pc code 1286) 6 7 0x3b9aca00) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b341_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 341)) (place_printf_core.pc code 1286)
      [0x81, 0xFF, 0x00, 0xCA, 0x9A, 0x3B] (o_b341_0 place_printf_core)
      rmap%[(1, 1), (7, 7), (19, 55)] (place_printf_core.pc code 1287) := by
  have f0 := (spec_81FF00CA9A3B (place_printf_core.pc code 1286)).facts
  have r0 := (spec_81FF00CA9A3B (place_printf_core.pc code 1286)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (7, 7), (19, 55)]) (p' := place_printf_core.pc code 1287) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b341 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 343, RegMap.args [(1, 1), (7, 7), (19, 55)] 58⟩ ⟨.local 342, RegMap.args [(1, 1), (7, 7), (19, 55)] 58⟩))

theorem last_b341 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (7, 7), (19, 55)] (place_printf_core.pc code 1287)
      [0x75, 0x0A] (t_b341 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x0A])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1287) 5 0xa))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1287) 5 0xa))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 343) (fall := place_printf_core.blockAddr code 342) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b342_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1288) (testM8Imm8Effect (π.pc code 1288) 4 (.base 1 (.d8 0xfc)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 1288) (ForAllInputs (DataLoadPre (π.pc code 1288) (fun s => AddrMode.addr (.base 1 (.d8 0xfc)) s ((π.pc code 1288) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 1288) 4 (.base 1 (.d8 0xfc)) 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b342_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 342)) (place_printf_core.pc code 1288)
      [0xF6, 0x41, 0xFC, 0x01] (o_b342_0 place_printf_core)
      rmap%[(1, 1), (19, 55)] (place_printf_core.pc code 1289) := by
  have f0 := (spec_F641FC01 (place_printf_core.pc code 1288)).facts
  have r0 := (spec_F641FC01 (place_printf_core.pc code 1288)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (19, 55)]) (p' := place_printf_core.pc code 1289) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b342 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 361, RegMap.args [(1, 1), (19, 55)] 58⟩ ⟨.local 343, RegMap.args [(1, 1), (19, 55)] 58⟩))

theorem last_b342 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (19, 55)] (place_printf_core.pc code 1289)
      [0x0F, 0x85, 0x8B, 0x00, 0x00, 0x00] (t_b342 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x8B, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1289) 5 0x8b))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1289) 5 0x8b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 361) (fall := place_printf_core.blockAddr code 343) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b343 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1290)

theorem last_b343 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 343)) (place_printf_core.pc code 1290)
      [0xD9, 0x05, 0x97, 0x8A, 0x00, 0x00] (t_b343 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b344_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1291) (testAlImm8Effect (π.pc code 1291) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1291) (fun s => s.RIP = (π.pc code 1291)) (testAlImm8Effect (π.pc code 1291) 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b344_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 344)) (place_printf_core.pc code 1291)
      [0xA8, 0x01] (o_b344_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] (place_printf_core.pc code 1292) := by
  have f0 := (spec_A801 (place_printf_core.pc code 1291)).facts
  have r0 := (spec_A801 (place_printf_core.pc code 1291)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)]) (p' := place_printf_core.pc code 1292) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b344 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 348, RegMap.args [(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] 58⟩ ⟨.local 345, RegMap.args [(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] 58⟩))

theorem last_b344 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (7, 7), (10, 10), (19, 55)] (place_printf_core.pc code 1292)
      [0x75, 0x13] (t_b344 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x13])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1292) 5 0x13))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1292) 5 0x13))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 348) (fall := place_printf_core.blockAddr code 345) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b345_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1293) (cmpR32Imm32Effect (π.pc code 1293) 6 7 0x3b9aca00) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1293) (fun s => s.RIP = (π.pc code 1293)) (cmpR32Imm32Effect (π.pc code 1293) 6 7 0x3b9aca00) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b345_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 345)) (place_printf_core.pc code 1293)
      [0x81, 0xFF, 0x00, 0xCA, 0x9A, 0x3B] (o_b345_0 place_printf_core)
      rmap%[(1, 1), (7, 7), (10, 10), (19, 55)] (place_printf_core.pc code 1294) := by
  have f0 := (spec_81FF00CA9A3B (place_printf_core.pc code 1293)).facts
  have r0 := (spec_81FF00CA9A3B (place_printf_core.pc code 1293)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (7, 7), (10, 10), (19, 55)]) (p' := place_printf_core.pc code 1294) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b345 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 358, RegMap.args [(1, 1), (7, 7), (10, 10), (19, 55)] 58⟩ ⟨.local 346, RegMap.args [(1, 1), (7, 7), (10, 10), (19, 55)] 58⟩))

theorem last_b345 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (7, 7), (10, 10), (19, 55)] (place_printf_core.pc code 1294)
      [0x75, 0x5C] (t_b345 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x5C])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1294) 5 0x5c))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1294) 5 0x5c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 358) (fall := place_printf_core.blockAddr code 346) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b346_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1295) (cmpR64R64Effect (π.pc code 1295) 10 1) (EffectPart.reads (.flag .CF) [.gpr 10, .gpr 1] []) (.flag .CF)) #v[10, 1]
    (.letOp (n := 56) (.exec (π.pc code 1295) (fun s => s.RIP = (π.pc code 1295)) (cmpR64R64Effect (π.pc code 1295) 10 1) (Reg.operands [.gpr 10, .gpr 1] [])) #v[10, 1]
    (.nil))

theorem instr_b346_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 346)) (place_printf_core.pc code 1295)
      [0x49, 0x39, 0xCA] (o_b346_0 place_printf_core)
      rmap%[(1, 1), (10, 10), (16, 55)] (place_printf_core.pc code 1296) := by
  have f0 := (spec_4939CA (place_printf_core.pc code 1295)).facts
  have r0 := (spec_4939CA (place_printf_core.pc code 1295)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (10, 10), (16, 55)]) (p' := place_printf_core.pc code 1296) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b346 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 358, RegMap.args [(1, 1), (10, 10), (16, 55)] 58⟩ ⟨.local 347, RegMap.args [(1, 1), (10, 10), (16, 55)] 58⟩))

theorem last_b346 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (10, 10), (16, 55)] (place_printf_core.pc code 1296)
      [0x73, 0x57] (t_b346 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0x57])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1296) 3 0x57))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1296) 3 0x57))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 358) (fall := place_printf_core.blockAddr code 347) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b347_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1297) (testM8Imm8Effect (π.pc code 1297) 4 (.base 1 (.d8 0xfc)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 1297) (ForAllInputs (DataLoadPre (π.pc code 1297) (fun s => AddrMode.addr (.base 1 (.d8 0xfc)) s ((π.pc code 1297) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 1297) 4 (.base 1 (.d8 0xfc)) 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b347_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 347)) (place_printf_core.pc code 1297)
      [0xF6, 0x41, 0xFC, 0x01] (o_b347_0 place_printf_core)
      rmap%[(1, 1), (19, 55)] (place_printf_core.pc code 1298) := by
  have f0 := (spec_F641FC01 (place_printf_core.pc code 1297)).facts
  have r0 := (spec_F641FC01 (place_printf_core.pc code 1297)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (19, 55)]) (p' := place_printf_core.pc code 1298) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b347 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 358, RegMap.args [(1, 1), (19, 55)] 58⟩ ⟨.local 348, RegMap.args [(1, 1), (19, 55)] 58⟩))

theorem last_b347 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (19, 55)] (place_printf_core.pc code 1298)
      [0x74, 0x51] (t_b347 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x51])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1298) 4 0x51))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1298) 4 0x51))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 358) (fall := place_printf_core.blockAddr code 348) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b348 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1299)

theorem last_b348 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 348)) (place_printf_core.pc code 1299)
      [0xDB, 0x2D, 0xDE, 0x89, 0x00, 0x00] (t_b348 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b349_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1300) (movR32R32Effect (π.pc code 1300) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1300) (fun s => s.RIP = (π.pc code 1300)) (movR32R32Effect (π.pc code 1300) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b349_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 349)) (place_printf_core.pc code 1300)
      [0x89, 0xF8] (o_b349_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (7, 7), (9, 9), (14, 14)] (place_printf_core.pc code 1301) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1300) (fun s => s.RIP = (place_printf_core.pc code 1300)) (movR32R32Effect (place_printf_core.pc code 1300) 2 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_printf_core.pc code 1300) 2 0 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_printf_core.pc code 1300) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_printf_core.pc code 1300) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (7, 7), (9, 9), (14, 14)]) (p' := place_printf_core.pc code 1301) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b349_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1301) (sarR32Effect (π.pc code 1301) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1301) (fun s => s.RIP = (π.pc code 1301)) (sarR32Effect (π.pc code 1301) 2 0 1) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b349_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (7, 7), (9, 9), (14, 14)] (place_printf_core.pc code 1301)
      [0xD1, 0xF8] (o_b349_1 place_printf_core)
      rmap%[(0, 57), (1, 1), (7, 7), (9, 9), (14, 14)] (place_printf_core.pc code 1302) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1301) (fun s => s.RIP = (place_printf_core.pc code 1301)) (sarR32Effect (place_printf_core.pc code 1301) 2 0 1)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((sarR32Effect_footprint (place_printf_core.pc code 1301) 2 0 1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xD1, 0xF8]) f1
    (fun tsc pf => (StepEffectAt.of_model (sar_r32_one_effect_step (place_printf_core.pc code 1301) 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r32_one_effect_exact (place_printf_core.pc code 1301) 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (7, 7), (9, 9), (14, 14)]) (p' := place_printf_core.pc code 1302) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b349_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 1302) (cmpR32R32Effect (π.pc code 1302) 3 9 0) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 0] []) (.flag .CF)) #v[9, 57]
    (.letOp (n := 60) (.out (π.pc code 1302) (cmpR32R32Effect (π.pc code 1302) 3 9 0) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 0] []) (.flag .ZF)) #v[9, 57]
    (.letOp (n := 61) (.exec (π.pc code 1302) (fun s => s.RIP = (π.pc code 1302)) (cmpR32R32Effect (π.pc code 1302) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 57]
    (.nil)))

theorem instr_b349_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (7, 7), (9, 9), (14, 14)] (place_printf_core.pc code 1302)
      [0x41, 0x39, 0xC1] (o_b349_2 place_printf_core)
      rmap%[(0, 57), (1, 1), (7, 7), (9, 9), (14, 14), (16, 59), (19, 60)] (place_printf_core.pc code 1303) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1302) (fun s => s.RIP = (place_printf_core.pc code 1302)) (cmpR32R32Effect (place_printf_core.pc code 1302) 3 9 0)
      [.gpr 9, .gpr 0] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_printf_core.pc code 1302) 3 9 0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x39, 0xC1]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_printf_core.pc code 1302) 0x41 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_printf_core.pc code 1302) 0x41 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 57), (1, 1), (7, 7), (9, 9), (14, 14), (16, 59), (19, 60)]) (p' := place_printf_core.pc code 1303) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b349 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 2)) #v[59]
    (.terminate (.condBr (Fin.last 62) ⟨.local 362, RegMap.args [(0, 57), (1, 1), (7, 7), (9, 9), (14, 14), (16, 59), (19, 60)] 63⟩ ⟨.local 350, RegMap.args [(0, 57), (1, 1), (7, 7), (9, 9), (14, 14), (16, 59), (19, 60)] 63⟩))

theorem last_b349 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 57), (1, 1), (7, 7), (9, 9), (14, 14), (16, 59), (19, 60)] (place_printf_core.pc code 1303)
      [0x72, 0x5D] (t_b349 place_printf_core) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x72, 0x5D])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1303) 2 0x5d))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1303) 2 0x5d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 362) (fall := place_printf_core.blockAddr code 350) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b350 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 359, RegMap.args (entryMap (live 350)) 56⟩ ⟨.local 351, RegMap.args (entryMap (live 350)) 56⟩))

theorem last_b350 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 350)) (place_printf_core.pc code 1304)
      [0x74, 0x48] (t_b350 place_printf_core) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x48])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1304) 4 0x48))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1304) 4 0x48))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 359) (fall := place_printf_core.blockAddr code 351) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b351 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1305)

theorem last_b351 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 351)) (place_printf_core.pc code 1305)
      [0xD9, 0x05, 0x65, 0x8A, 0x00, 0x00] (t_b351 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b352_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1306) (movR32M32LowEffect (π.pc code 1306) 0 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1306) (ForAllInputs (DataLoadPre (π.pc code 1306) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1306) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1306) 0 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b352_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 352)) (place_printf_core.pc code 1306)
      [0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b352_0 place_printf_core)
      rmap%[(0, 55), (5, 5)] (place_printf_core.pc code 1307) := by
  have f0 := (spec_8B85F0FEFFFF (place_printf_core.pc code 1306)).facts
  have r0 := (spec_8B85F0FEFFFF (place_printf_core.pc code 1306)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (5, 5)]) (p' := place_printf_core.pc code 1307) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b352_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1307) (testR32R32Effect (π.pc code 1307) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 1307) (fun s => s.RIP = (π.pc code 1307)) (testR32R32Effect (π.pc code 1307) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.nil))

theorem instr_b352_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (5, 5)] (place_printf_core.pc code 1307)
      [0x85, 0xC0] (o_b352_1 place_printf_core)
      rmap%[(0, 55), (5, 5), (19, 57)] (place_printf_core.pc code 1308) := by
  have f1 := (spec_85C0 (place_printf_core.pc code 1307)).facts
  have r1 := (spec_85C0 (place_printf_core.pc code 1307)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (5, 5), (19, 57)]) (p' := place_printf_core.pc code 1308) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b352 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 354, RegMap.args [(0, 55), (5, 5), (19, 57)] 60⟩ ⟨.local 353, RegMap.args [(0, 55), (5, 5), (19, 57)] 60⟩))

theorem last_b352 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (5, 5), (19, 57)] (place_printf_core.pc code 1308)
      [0x74, 0x0C] (t_b352 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x0C])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1308) 4 0xc))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1308) 4 0xc))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 354) (fall := place_printf_core.blockAddr code 353) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b353_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1309) (movR64M64Effect (π.pc code 1309) 0 (.base 5 (.d32 0xfffffee8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1309) (ForAllInputs (DataLoadPre (π.pc code 1309) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 1309) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1309) 0 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b353_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 353)) (place_printf_core.pc code 1309)
      [0x48, 0x8B, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b353_0 place_printf_core)
      rmap%[(0, 55), (5, 5)] (place_printf_core.pc code 1310) := by
  have f0 := (spec_488B85E8FEFFFF (place_printf_core.pc code 1309)).facts
  have r0 := (spec_488B85E8FEFFFF (place_printf_core.pc code 1309)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (5, 5)]) (p' := place_printf_core.pc code 1310) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b353_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1310) (cmpM8Imm8Effect (π.pc code 1310) 3 (.base 0 .none) 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1310) (ForAllInputs (DataLoadPre (π.pc code 1310) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 1310) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 1310) 3 (.base 0 .none) 0x2d) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b353_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (5, 5)] (place_printf_core.pc code 1310)
      [0x80, 0x38, 0x2D] (o_b353_1 place_printf_core)
      rmap%[(0, 55), (5, 5), (19, 57)] (place_printf_core.pc code 1311) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1310) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1310) (fun s => AddrMode.addr (.base 0 .none) s ((place_printf_core.pc code 1310) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (place_printf_core.pc code 1310) 3 (.base 0 .none) 0x2d)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpM8Imm8Effect_footprint (place_printf_core.pc code 1310) 3 (.base 0 .none) 0x2d).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x80, 0x38, 0x2D]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data (place_printf_core.pc code 1310) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2d)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data (place_printf_core.pc code 1310) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2d)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (5, 5), (19, 57)]) (p' := place_printf_core.pc code 1311) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b353 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 363, RegMap.args [(0, 55), (5, 5), (19, 57)] 60⟩ ⟨.local 354, RegMap.args [(0, 55), (5, 5), (19, 57)] 60⟩))

theorem last_b353 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (5, 5), (19, 57)] (place_printf_core.pc code 1311)
      [0x74, 0x47] (t_b353 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x47])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1311) 4 0x47))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1311) 4 0x47))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 363) (fall := place_printf_core.blockAddr code 354) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b354 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1312)

theorem last_b354 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 354)) (place_printf_core.pc code 1312)
      [0xD8, 0xC1] (t_b354 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b355 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 364, RegMap.args (entryMap (live 355)) 56⟩ ⟨.local 356, RegMap.args (entryMap (live 355)) 56⟩))

theorem last_b355 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 355)) (place_printf_core.pc code 1313)
      [0x75, 0x3F] (t_b355 place_printf_core) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x3F])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1313) 5 0x3f))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1313) 5 0x3f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 364) (fall := place_printf_core.blockAddr code 356) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b356_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 1314) (ForAllInputs (DataStorePre (π.pc code 1314) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 1314) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 1314) 0 (.base 1 .none)) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.nil)

theorem instr_b356_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 356)) (place_printf_core.pc code 1314)
      [0x89, 0x01] (o_b356_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1315) := by
  have f0 := (spec_8901 (place_printf_core.pc code 1314)).facts
  have r0 := (spec_8901 (place_printf_core.pc code 1314)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1315) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b356 (π : Placement) : Body LinuxUser.KernelData 56 :=
  .letOp (n := 56) (.out (π.pc code 1315) (leaR64Effect (π.pc code 1315) 2 (.base 1 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 1315) (fun s => s.RIP = (π.pc code 1315)) (leaR64Effect (π.pc code 1315) 2 (.base 1 (.d8 0x4))) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 357, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)))

theorem last_b356 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1315)
      [0x48, 0x8D, 0x51, 0x04] (t_b356 place_printf_core) := by
  have f1 := (spec_488D5104 (place_printf_core.pc code 1315)).facts
  have r1 := (spec_488D5104 (place_printf_core.pc code 1315)).run cm blockCode
  refine InstrLast.ofInside (n := 56) (InstrLastInside.out (n := 56) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_printf_core.pc code 1316)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b357_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 1316) (cmpR64R64Effect (π.pc code 1316) 14 2) (EffectPart.reads (.flag .CF) [.gpr 14, .gpr 2] []) (.flag .CF)) #v[14, 2]
    (.letOp (n := 56) (.out (π.pc code 1316) (cmpR64R64Effect (π.pc code 1316) 14 2) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 2] []) (.flag .ZF)) #v[14, 2]
    (.letOp (n := 57) (.exec (π.pc code 1316) (fun s => s.RIP = (π.pc code 1316)) (cmpR64R64Effect (π.pc code 1316) 14 2) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.nil)))

theorem instr_b357_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 357)) (place_printf_core.pc code 1316)
      [0x49, 0x39, 0xD6] (o_b357_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1317) := by
  have f0 := (spec_4939D6 (place_printf_core.pc code 1316)).facts
  have r0 := (spec_4939D6 (place_printf_core.pc code 1316)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1317) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b357_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 1317) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 1317) 4 14 2)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 14))) #v[14, 2, 55, 56]
    (.letOp (n := 59) (.exec (π.pc code 1317) (fun s => s.RIP = (π.pc code 1317)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 1317) 4 14 2)) (Reg.operands [.gpr 14, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[14, 2, 55, 56]
    (.nil))

theorem instr_b357_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1317)
      [0x4C, 0x0F, 0x47, 0xF2] (o_b357_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1318) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1317) (fun s => s.RIP = (place_printf_core.pc code 1317)) (atFlags (condHolds 7) (cmovR64R64Effect (place_printf_core.pc code 1317) 4 14 2))
      [.gpr 14, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF] [.reg 14, .rip] :=
    ((cmovR64R64Effect_footprint (place_printf_core.pc code 1317) 4 14 2 7).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x0F, 0x47, 0xF2]) f1
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place_printf_core.pc code 1317) 7 0x4c (by kernel_decide) 0xf2 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place_printf_core.pc code 1317) 7 0x4c (by kernel_decide) 0xf2 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1318) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b357 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 374, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)

theorem last_b357 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1318)
      [0xE9, 0x97, 0x00, 0x00, 0x00] (t_b357 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x97, 0x00, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1318) 0x97 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1318) 0x97 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 374) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b358 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1319)

theorem last_b358 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 358)) (place_printf_core.pc code 1319)
      [0xD9, 0x05, 0x21, 0x8A, 0x00, 0x00] (t_b358 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b359_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1320) (leaR64Effect (π.pc code 1320) 0 (.base 1 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 1320) (fun s => s.RIP = (π.pc code 1320)) (leaR64Effect (π.pc code 1320) 0 (.base 1 (.d8 0x4))) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b359_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 359)) (place_printf_core.pc code 1320)
      [0x48, 0x8D, 0x41, 0x04] (o_b359_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (14, 14)] (place_printf_core.pc code 1321) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1320) (fun s => s.RIP = (place_printf_core.pc code 1320)) (leaR64Effect (place_printf_core.pc code 1320) 0 (.base 1 (.d8 0x4)))
      [.gpr 1] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 1320) 0 (.base 1 (.d8 0x4))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x41, 0x04]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 1320) 0x48 (by kernel_decide) 0 (.base 1 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 1320) 0x48 (by kernel_decide) 0 (.base 1 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (14, 14)]) (p' := place_printf_core.pc code 1321) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b359_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1321) (cmpR64R64Effect (π.pc code 1321) 14 0) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 0] []) (.flag .ZF)) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 1321) (fun s => s.RIP = (π.pc code 1321)) (cmpR64R64Effect (π.pc code 1321) 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.nil))

theorem instr_b359_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (14, 14)] (place_printf_core.pc code 1321)
      [0x49, 0x39, 0xC6] (o_b359_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (14, 14), (19, 57)] (place_printf_core.pc code 1322) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1321) (fun s => s.RIP = (place_printf_core.pc code 1321)) (cmpR64R64Effect (place_printf_core.pc code 1321) 14 0)
      [.gpr 14, .gpr 0] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_printf_core.pc code 1321) 14 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x39, 0xC6]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_printf_core.pc code 1321) 0x49 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_printf_core.pc code 1321) 0x49 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (14, 14), (19, 57)]) (p' := place_printf_core.pc code 1322) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b359 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 351, RegMap.args [(0, 55), (1, 1), (14, 14), (19, 57)] 60⟩ ⟨.local 360, RegMap.args [(0, 55), (1, 1), (14, 14), (19, 57)] 60⟩))

theorem last_b359 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (14, 14), (19, 57)] (place_printf_core.pc code 1322)
      [0x75, 0xAF] (t_b359 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xAF])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1322) 5 0xaf))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1322) 5 0xaf))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 351) (fall := place_printf_core.blockAddr code 360) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b360 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1323)

theorem last_b360 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 360)) (place_printf_core.pc code 1323)
      [0xD9, 0xE8] (t_b360 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b361 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1324)

theorem last_b361 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 361)) (place_printf_core.pc code 1324)
      [0xDB, 0x2D, 0x78, 0x89, 0x00, 0x00] (t_b361 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b362 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1325)

theorem last_b362 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 362)) (place_printf_core.pc code 1325)
      [0xD9, 0x05, 0xF6, 0x89, 0x00, 0x00] (t_b362 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b363 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 1326)

theorem last_b363 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 363)) (place_printf_core.pc code 1326)
      [0xD9, 0xC9] (t_b363 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b364_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1327) (addR32R32Effect (π.pc code 1327) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 1327) (fun s => s.RIP = (π.pc code 1327)) (addR32R32Effect (π.pc code 1327) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.nil))

theorem instr_b364_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 364)) (place_printf_core.pc code 1327)
      [0x01, 0xF8] (o_b364_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1328) := by
  have f0 := (spec_01F8 (place_printf_core.pc code 1327)).facts
  have r0 := (spec_01F8 (place_printf_core.pc code 1327)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1328) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b364_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1328) (ForAllInputs (DataStorePre (π.pc code 1328) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 1328) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 1328) 0 (.base 1 .none)) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 1]
    (.nil)

theorem instr_b364_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1328)
      [0x89, 0x01] (o_b364_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1329) := by
  have f1 := (spec_8901 (place_printf_core.pc code 1328)).facts
  have r1 := (spec_8901 (place_printf_core.pc code 1328)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1329) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b364 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 366, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b364 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1329)
      [0xEB, 0x03] (t_b364 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x03])
    (fun hl => (jmp_rel8_effect_step_data (place_printf_core.pc code 1329) 0x3 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_printf_core.pc code 1329) 0x3 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 366) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b365 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 1330) (ForAllInputs (DataRmwPre (π.pc code 1330) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 1330) + BitVec.ofNat 64 3)) 4)) (addMImm8Effect (π.pc code 1330) 3 32 (.base 1 .none) 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 366, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

theorem last_b365 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 365)) (place_printf_core.pc code 1330)
      [0x83, 0x01, 0x01] (t_b365 place_printf_core) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1330) (ForAllInputs (DataRmwPre (place_printf_core.pc code 1330) (fun s => AddrMode.addr (.base 1 .none) s ((place_printf_core.pc code 1330) + BitVec.ofNat 64 3)) 4)) (addMImm8Effect (place_printf_core.pc code 1330) 3 32 (.base 1 .none) 0x1)
      [.gpr 1] [] [.flags, .rip] :=
    ((addMImm8Effect32_footprint (place_printf_core.pc code 1330) 3 (.base 1 .none) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x01, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_m32_imm8_effect_step_data (place_printf_core.pc code 1330) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_m32_imm8_effect_exact_data (place_printf_core.pc code 1330) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_printf_core.pc code 1331)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b366_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 1331) (cmpMImm32Effect (π.pc code 1331) 6 32 (.base 1 .none) 0x3b9ac9ff) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 1331) (cmpMImm32Effect (π.pc code 1331) 6 32 (.base 1 .none) 0x3b9ac9ff) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 1331) (ForAllInputs (DataLoadPre (π.pc code 1331) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 1331) + BitVec.ofNat 64 6)) 4)) (cmpMImm32Effect (π.pc code 1331) 6 32 (.base 1 .none) 0x3b9ac9ff) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil)))

theorem instr_b366_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 366)) (place_printf_core.pc code 1331)
      [0x81, 0x39, 0xFF, 0xC9, 0x9A, 0x3B] (o_b366_0 place_printf_core)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1332) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1331) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1331) (fun s => AddrMode.addr (.base 1 .none) s ((place_printf_core.pc code 1331) + BitVec.ofNat 64 6)) 4)) (cmpMImm32Effect (place_printf_core.pc code 1331) 6 32 (.base 1 .none) 0x3b9ac9ff)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpMImm32Effect32_footprint (place_printf_core.pc code 1331) 6 (.base 1 .none) 0x3b9ac9ff).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0x39, 0xFF, 0xC9, 0x9A, 0x3B]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data (place_printf_core.pc code 1331) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x3b9ac9ff)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data (place_printf_core.pc code 1331) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x3b9ac9ff)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1332) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b366 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 369, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 367, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b366 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1332)
      [0x76, 0x1E] (t_b366 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x1E])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1332) 6 0x1e))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1332) 6 0x1e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 369) (fall := place_printf_core.blockAddr code 367) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b367_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1333) (subR64Imm8Effect (π.pc code 1333) 1 0x4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 1333) (fun s => s.RIP = (π.pc code 1333)) (subR64Imm8Effect (π.pc code 1333) 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b367_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 367)) (place_printf_core.pc code 1333)
      [0x48, 0x83, 0xE9, 0x04] (o_b367_0 place_printf_core)
      rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1334) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1333) (fun s => s.RIP = (place_printf_core.pc code 1333)) (subR64Imm8Effect (place_printf_core.pc code 1333) 1 0x4)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_printf_core.pc code 1333) 1 0x4).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE9, 0x04]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_printf_core.pc code 1333) 0x48 0xe9 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_printf_core.pc code 1333) 0x48 0xe9 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1334) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b367_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1334) (ForAllInputs (DataStorePre (π.pc code 1334) (fun s => AddrMode.addr (.base 1 (.d8 0x4)) s ((π.pc code 1334) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 1334) 7 (.base 1 (.d8 0x4)) 0x0) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil)

theorem instr_b367_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1334)
      [0xC7, 0x41, 0x04, 0x00, 0x00, 0x00, 0x00] (o_b367_1 place_printf_core)
      rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1335) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1334) (ForAllInputs (DataStorePre (place_printf_core.pc code 1334) (fun s => AddrMode.addr (.base 1 (.d8 0x4)) s ((place_printf_core.pc code 1334) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (place_printf_core.pc code 1334) 7 (.base 1 (.d8 0x4)) 0x0)
      [.gpr 1] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_printf_core.pc code 1334) 7 (.base 1 (.d8 0x4)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x41, 0x04, 0x00, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_printf_core.pc code 1334) (.base 1 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_printf_core.pc code 1334) (.base 1 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1335) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b367_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 1335) (cmpR64R64Effect (π.pc code 1335) 1 10) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 10] []) (.flag .CF)) #v[55, 10]
    (.letOp (n := 59) (.exec (π.pc code 1335) (fun s => s.RIP = (π.pc code 1335)) (cmpR64R64Effect (π.pc code 1335) 1 10) (Reg.operands [.gpr 1, .gpr 10] [])) #v[55, 10]
    (.nil))

theorem instr_b367_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1335)
      [0x4C, 0x39, 0xD1] (o_b367_2 place_printf_core)
      rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1336) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1335) (fun s => s.RIP = (place_printf_core.pc code 1335)) (cmpR64R64Effect (place_printf_core.pc code 1335) 1 10)
      [.gpr 1, .gpr 10] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_printf_core.pc code 1335) 1 10).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xD1]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_printf_core.pc code 1335) 0x4c 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_printf_core.pc code 1335) 0x4c 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1336) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b367 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 3)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 365, RegMap.args [(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 368, RegMap.args [(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩))

theorem last_b367 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1336)
      [0x73, 0xE5] (t_b367 place_printf_core) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0xE5])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1336) 3 0xe5))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1336) 3 0xe5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 365) (fall := place_printf_core.blockAddr code 368) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b368_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 1337) (ForAllInputs (DataStorePre (π.pc code 1337) (fun s => AddrMode.addr (.base 10 (.d8 0xfc)) s ((π.pc code 1337) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 1337) 8 (.base 10 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil)

theorem instr_b368_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 368)) (place_printf_core.pc code 1337)
      [0x41, 0xC7, 0x42, 0xFC, 0x00, 0x00, 0x00, 0x00] (o_b368_0 place_printf_core)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1338) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1337) (ForAllInputs (DataStorePre (place_printf_core.pc code 1337) (fun s => AddrMode.addr (.base 10 (.d8 0xfc)) s ((place_printf_core.pc code 1337) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (place_printf_core.pc code 1337) 8 (.base 10 (.d8 0xfc)) 0x0)
      [.gpr 10] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_printf_core.pc code 1337) 8 (.base 10 (.d8 0xfc)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC7, 0x42, 0xFC, 0x00, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_rex_effect_step_data (place_printf_core.pc code 1337) 0x41 (by kernel_decide) (.base 10 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_rex_effect_exact_data (place_printf_core.pc code 1337) 0x41 (by kernel_decide) (.base 10 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1338) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b368_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 1338) (subR64Imm8Effect (π.pc code 1338) 10 0x4) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 57) (.exec (π.pc code 1338) (fun s => s.RIP = (π.pc code 1338)) (subR64Imm8Effect (π.pc code 1338) 10 0x4) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b368_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1338)
      [0x49, 0x83, 0xEA, 0x04] (o_b368_1 place_printf_core)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1339) := by
  have f1 := (spec_4983EA04 (place_printf_core.pc code 1338)).facts
  have r1 := (spec_4983EA04 (place_printf_core.pc code 1338)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1339) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b368 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 365, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b368 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1339)
      [0xEB, 0xD7] (t_b368 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xD7])
    (fun hl => (jmp_rel8_effect_step_data (place_printf_core.pc code 1339) 0xd7 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_printf_core.pc code 1339) 0xd7 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 365) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b369_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1340) (movR64M64Effect (π.pc code 1340) 0 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1340) (ForAllInputs (DataLoadPre (π.pc code 1340) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1340) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1340) 0 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b369_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 369)) (place_printf_core.pc code 1340)
      [0x48, 0x8B, 0x85, 0xF8, 0xFE, 0xFF, 0xFF] (o_b369_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1341) := by
  have f0 := (spec_488B85F8FEFFFF (place_printf_core.pc code 1340)).facts
  have r0 := (spec_488B85F8FEFFFF (place_printf_core.pc code 1340)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1341) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b369_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1341) (movR32M32Effect (π.pc code 1341) 2 (.base 10 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 1341) (ForAllInputs (DataLoadPre (π.pc code 1341) (fun s => AddrMode.addr (.base 10 .none) s ((π.pc code 1341) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 1341) 2 (.base 10 .none)) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b369_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1341)
      [0x41, 0x8B, 0x12] (o_b369_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1342) := by
  have f1 := (spec_418B12 (place_printf_core.pc code 1341)).facts
  have r1 := (spec_418B12 (place_printf_core.pc code 1341)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1342) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b369_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1342) (subR64R64Effect (π.pc code 1342) 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 10] []) (.reg (.gpr 0))) #v[55, 10]
    (.letOp (n := 60) (.exec (π.pc code 1342) (fun s => s.RIP = (π.pc code 1342)) (subR64R64Effect (π.pc code 1342) 0 10) (Reg.operands [.gpr 0, .gpr 10] [])) #v[55, 10]
    (.nil))

theorem instr_b369_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1342)
      [0x4C, 0x29, 0xD0] (o_b369_2 place_printf_core)
      rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1343) := by
  have f2 := (spec_4C29D0 (place_printf_core.pc code 1342)).facts
  have r2 := (spec_4C29D0 (place_printf_core.pc code 1342)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1343) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b369_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1343) (sarR64Effect (π.pc code 1343) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 1343) (fun s => s.RIP = (π.pc code 1343)) (sarR64Effect (π.pc code 1343) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.nil))

theorem instr_b369_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1343)
      [0x48, 0xC1, 0xF8, 0x02] (o_b369_3 place_printf_core)
      rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1344) := by
  have f3 := (spec_48C1F802 (place_printf_core.pc code 1343)).facts
  have r3 := (spec_48C1F802 (place_printf_core.pc code 1343)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1344) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b369_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1344) (leaR32Effect (π.pc code 1344) 3 6 (.sib 0 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0, .gpr 0] []) (.reg (.gpr 6))) #v[61, 61]
    (.letOp (n := 64) (.exec (π.pc code 1344) (fun s => s.RIP = (π.pc code 1344)) (leaR32Effect (π.pc code 1344) 3 6 (.sib 0 (some 0) 3 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[61, 61]
    (.nil))

theorem instr_b369_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1344)
      [0x8D, 0x34, 0xC0] (o_b369_4 place_printf_core)
      rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1345) := by
  have f4 := (spec_8D34C0 (place_printf_core.pc code 1344)).facts
  have r4 := (spec_8D34C0 (place_printf_core.pc code 1344)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1345) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b369_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 1345) (movR32Imm32Effect (π.pc code 1345) 5 0 0xa) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 1345) (fun s => s.RIP = (π.pc code 1345)) (movR32Imm32Effect (π.pc code 1345) 5 0 0xa) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b369_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1345)
      [0xB8, 0x0A, 0x00, 0x00, 0x00] (o_b369_5 place_printf_core)
      rmap%[(0, 65), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1346) := by
  have f5 := (spec_B80A000000 (place_printf_core.pc code 1345)).facts
  have r5 := (spec_B80A000000 (place_printf_core.pc code 1345)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1346) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b369 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .terminate (.br ⟨.local 371, RegMap.args [(0, 65), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)

theorem last_b369 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 65), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1346)
      [0xEB, 0x08] (t_b369 place_printf_core) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x08])
    (fun hl => (jmp_rel8_effect_step_data (place_printf_core.pc code 1346) 0x8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_printf_core.pc code 1346) 0x8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 67) r6 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 371) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b370_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1347) (leaR32Effect (π.pc code 1347) 3 0 (.sib 0 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 1347) (fun s => s.RIP = (π.pc code 1347)) (leaR32Effect (π.pc code 1347) 3 0 (.sib 0 (some 0) 2 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b370_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 370)) (place_printf_core.pc code 1347)
      [0x8D, 0x04, 0x80] (o_b370_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1348) := by
  have f0 := (spec_8D0480 (place_printf_core.pc code 1347)).facts
  have r0 := (spec_8D0480 (place_printf_core.pc code 1347)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1348) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b370_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1348) (addR32Imm8Effect (π.pc code 1348) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1348) (fun s => s.RIP = (π.pc code 1348)) (addR32Imm8Effect (π.pc code 1348) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b370_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1348)
      [0x83, 0xC6, 0x01] (o_b370_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1349) := by
  have f1 := (spec_83C601 (place_printf_core.pc code 1348)).facts
  have r1 := (spec_83C601 (place_printf_core.pc code 1348)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1349) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b370 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 1349) (addR32R32Effect (π.pc code 1349) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 1349) (fun s => s.RIP = (π.pc code 1349)) (addR32R32Effect (π.pc code 1349) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.terminate (.br ⟨.local 371, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))

theorem last_b370 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1349)
      [0x01, 0xC0] (t_b370 place_printf_core) := by
  have f2 := (spec_01C0 (place_printf_core.pc code 1349)).facts
  have r2 := (spec_01C0 (place_printf_core.pc code 1349)).run cm blockCode
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_printf_core.pc code 1350)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b371_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1350) (cmpR32R32Effect (π.pc code 1350) 2 2 0) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 0] []) (.flag .CF)) #v[2, 0]
    (.letOp (n := 56) (.exec (π.pc code 1350) (fun s => s.RIP = (π.pc code 1350)) (cmpR32R32Effect (π.pc code 1350) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.nil))

theorem instr_b371_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 371)) (place_printf_core.pc code 1350)
      [0x39, 0xC2] (o_b371_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1351) := by
  have f0 := (spec_39C2 (place_printf_core.pc code 1350)).facts
  have r0 := (spec_39C2 (place_printf_core.pc code 1350)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1351) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b371 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 370, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 372, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b371 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1351)
      [0x73, 0xF4] (t_b371 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0xF4])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1351) 3 0xf4))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1351) 3 0xf4))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 370) (fall := place_printf_core.blockAddr code 372) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b372_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1352) (leaR64Effect (π.pc code 1352) 2 (.base 1 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 1352) (fun s => s.RIP = (π.pc code 1352)) (leaR64Effect (π.pc code 1352) 2 (.base 1 (.d8 0x4))) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b372_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 372)) (place_printf_core.pc code 1352)
      [0x48, 0x8D, 0x51, 0x04] (o_b372_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1353) := by
  have f0 := (spec_488D5104 (place_printf_core.pc code 1352)).facts
  have r0 := (spec_488D5104 (place_printf_core.pc code 1352)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1353) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b372 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 357, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b372 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1353)
      [0xE9, 0x68, 0xFF, 0xFF, 0xFF] (t_b372 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x68, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1353) 0xffffff68 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1353) 0xffffff68 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 357) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b373 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 1354) (subR64Imm8Effect (π.pc code 1354) 14 0x4) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 1354) (fun s => s.RIP = (π.pc code 1354)) (subR64Imm8Effect (π.pc code 1354) 14 0x4) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 374, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b373 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 373)) (place_printf_core.pc code 1354)
      [0x49, 0x83, 0xEE, 0x04] (t_b373 place_printf_core) := by
  have f0 := (spec_4983EE04 (place_printf_core.pc code 1354)).facts
  have r0 := (spec_4983EE04 (place_printf_core.pc code 1354)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_printf_core.pc code 1355)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b374_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1355) (cmpR64R64Effect (π.pc code 1355) 10 14) (EffectPart.reads (.flag .CF) [.gpr 10, .gpr 14] []) (.flag .CF)) #v[10, 14]
    (.letOp (n := 56) (.exec (π.pc code 1355) (fun s => s.RIP = (π.pc code 1355)) (cmpR64R64Effect (π.pc code 1355) 10 14) (Reg.operands [.gpr 10, .gpr 14] [])) #v[10, 14]
    (.nil))

theorem instr_b374_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 374)) (place_printf_core.pc code 1355)
      [0x4D, 0x39, 0xF2] (o_b374_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1356) := by
  have f0 := (spec_4D39F2 (place_printf_core.pc code 1355)).facts
  have r0 := (spec_4D39F2 (place_printf_core.pc code 1355)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1356) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b374 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 376, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 375, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b374 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1356)
      [0x73, 0x09] (t_b374 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0x09])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1356) 3 0x9))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1356) 3 0x9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 376) (fall := place_printf_core.blockAddr code 375) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b375_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1357) (movR32M32Effect (π.pc code 1357) 15 (.base 14 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 14] []) (.reg (.gpr 15))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 1357) (ForAllInputs (DataLoadPre (π.pc code 1357) (fun s => AddrMode.addr (.base 14 (.d8 0xfc)) s ((π.pc code 1357) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 1357) 15 (.base 14 (.d8 0xfc))) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b375_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 375)) (place_printf_core.pc code 1357)
      [0x45, 0x8B, 0x7E, 0xFC] (o_b375_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1358) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1357) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1357) (fun s => AddrMode.addr (.base 14 (.d8 0xfc)) s ((place_printf_core.pc code 1357) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (place_printf_core.pc code 1357) 15 (.base 14 (.d8 0xfc)))
      [.gpr 14] [] [.reg 15, .rip] :=
    ((movR32M32Effect_footprint (place_printf_core.pc code 1357) 15 (.base 14 (.d8 0xfc))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8B, 0x7E, 0xFC]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_printf_core.pc code 1357) 0x45 (by kernel_decide) 7 (.base 14 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_printf_core.pc code 1357) 0x45 (by kernel_decide) 7 (.base 14 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1358) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b375_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1358) (testR32R32Effect (π.pc code 1358) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 1358) (fun s => s.RIP = (π.pc code 1358)) (testR32R32Effect (π.pc code 1358) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[55, 55]
    (.nil))

theorem instr_b375_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1358)
      [0x45, 0x85, 0xFF] (o_b375_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1359) := by
  have f1 := (spec_4585FF (place_printf_core.pc code 1358)).facts
  have r1 := (spec_4585FF (place_printf_core.pc code 1358)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1359) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b375 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 373, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 376, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b375 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1359)
      [0x74, 0xEE] (t_b375 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xEE])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1359) 4 0xee))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1359) 4 0xee))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 373) (fall := place_printf_core.blockAddr code 376) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.printf_core
