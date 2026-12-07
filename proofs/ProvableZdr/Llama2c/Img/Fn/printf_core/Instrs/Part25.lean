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

private theorem spec_BE01000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x1)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x1).facts pre_rip)

private theorem spec_4C898DD0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0x8D, 0xD0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s (p + BitVec.ofNat 64 7)) 8)) (movM64R64Effect p 9 (.base 5 (.d32 0xfffffed0)))
      [.gpr 9, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x8D, 0xD0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 9 (.base 5 (.d32 0xfffffed0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_448985D8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xfffffed8)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xfffffed8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_48898DE8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x8D, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movM64R64Effect p 1 (.base 5 (.d32 0xfffffee8)))
      [.gpr 1, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x8D, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 1 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 1 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 1 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4C8995F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0x95, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 7)) 8)) (movM64R64Effect p 10 (.base 5 (.d32 0xfffffef0)))
      [.gpr 10, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x95, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 10 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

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

private theorem spec_4C8B95F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x8B, 0x95, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 10 (.base 5 (.d32 0xfffffef0)))
      [.gpr 5] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x95, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 10 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B8DE8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x8D, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 1 (.base 5 (.d32 0xfffffee8)))
      [.gpr 5] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x8D, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 1 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 1 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 1 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B00 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect p 0 (.base 0 .none))
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B85D8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 8 (.base 5 (.d32 0xfffffed8)))
      [.gpr 5] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x85, 0xD8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.base 5 (.d32 0xfffffed8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C8B8DD0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x8B, 0x8D, 0xD0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 9 (.base 5 (.d32 0xfffffed0)))
      [.gpr 5] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x8D, 0xD0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 9 (.base 5 (.d32 0xfffffed0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_898500FFFFFF (p : BitVec 64) :
    EngineSpec p [0x89, 0x85, 0x00, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s (p + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect p 0 (.base 5 (.d32 0xffffff00)))
      [.gpr 0, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x85, 0x00, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_83E020 (p : BitVec 64) :
    EngineSpec p [0x83, 0xE0, 0x20] (fun s => s.RIP = p) (andR32Imm8Effect p 3 0 0x20)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE0, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe0 0x20 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe0 0x20 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 0 0x20).facts pre_rip)

private theorem spec_4929C9 (p : BitVec 64) :
    EngineSpec p [0x49, 0x29, 0xC9] (fun s => s.RIP = p) (subR64R64Effect p 9 1)
      [.gpr 9, .gpr 1] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x29, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step p 0x49 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact p 0x49 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64R64Effect_footprint p 9 1).facts pre_rip)

private theorem spec_4531E4 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xE4] (fun s => s.RIP = p) (xorR32R32Effect p 3 12 12)
      [] [] [.reg 12, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xE4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 12).facts pre_rip)

private theorem spec_48638548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x63, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 7)) 4)) (movsxdR64M32Effect p 7 0 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0x85, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64M32Effect_footprint p 7 0 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B9550FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 2 (.base 5 (.d32 0xffffff50)))
      [.gpr 5] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 2 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 2 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 2 (.base 5 (.d32 0xffffff50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448985F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xfffffef0)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_44899D00FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 11 (.base 5 (.d32 0xffffff00)))
      [.gpr 11, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 11 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_448B85F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 8 (.base 5 (.d32 0xfffffef0)))
      [.gpr 5] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B9D00FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 11 (.base 5 (.d32 0xffffff00)))
      [.gpr 5] [] [.reg 11, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x9D, 0x00, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 11 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B9548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 2 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 2 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 2 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 2 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_F60020 (p : BitVec 64) :
    EngineSpec p [0xF6, 0x00, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect p 3 (.base 0 .none) 0x20)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x00, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data p (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data p (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testM8Imm8Effect_footprint p 3 (.base 0 .none) 0x20).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4181F500200000 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xF5, 0x00, 0x20, 0x00, 0x00] (fun s => s.RIP = p) (xorR32Imm32Effect p 7 13 0x2000)
      [.gpr 13] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xF5, 0x00, 0x20, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_imm32_rex_effect_step p 0x41 0xf5 0x2000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_imm32_rex_effect_exact p 0x41 0xf5 0x2000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32Imm32Effect_footprint p 7 13 0x2000).facts pre_rip)

private theorem spec_4181E500200100 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xE5, 0x00, 0x20, 0x01, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 7 13 0x12000)
      [.gpr 13] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE5, 0x00, 0x20, 0x01, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step p 0x41 0xe5 0x12000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact p 0x41 0xe5 0x12000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 7 13 0x12000).facts pre_rip)

private theorem spec_80BD20FFFFFF00 (p : BitVec 64) :
    EngineSpec p [0x80, 0xBD, 0x20, 0xFF, 0xFF, 0xFF, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s (p + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect p 7 (.base 5 (.d32 0xffffff20)) 0x0)
      [.gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x80, 0xBD, 0x20, 0xFF, 0xFF, 0xFF, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data p (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data p (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpM8Imm8Effect_footprint p 7 (.base 5 (.d32 0xffffff20)) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B8530FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0x30, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xffffff30)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0x30, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488BA5E0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0xA5, 0xE0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee0)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 4 (.base 5 (.d32 0xfffffee0)))
      [.gpr 5] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xA5, 0xE0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 4 (.base 5 (.d32 0xfffffee0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 4 (.base 5 (.d32 0xfffffee0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 4 (.base 5 (.d32 0xfffffee0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4439D8 (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xD8] (fun s => s.RIP = p) (cmpR32R32Effect p 3 0 11)
      [.gpr 0, .gpr 11] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xD8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 0 11).facts pre_rip)

private theorem spec_410F4CC3 (p : BitVec 64) :
    EngineSpec p [0x41, 0x0F, 0x4C, 0xC3] (fun s => s.RIP = p) (atFlags (condHolds 12) (cmovR32R32Effect p 4 0 11))
      [.gpr 0, .gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x4C, 0xC3]) ?f
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step p 12 0x41 (by kernel_decide) 0xc3 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact p 12 0x41 (by kernel_decide) 0xc3 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmovR32R32Effect_footprint p 4 0 11 12).facts pre_rip)

private theorem spec_4189C7 (p : BitVec 64) :
    EngineSpec p [0x41, 0x89, 0xC7] (fun s => s.RIP = p) (movR32R32Effect p 3 15 0)
      [.gpr 0] [] [.reg 15, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xC7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x41 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x41 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 15 0).facts pre_rip)

private theorem spec_488BBD50FFFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s (p + BitVec.ofNat 64 7)) 8)) (movR64M64Effect p 7 (.base 5 (.d32 0xffffff50)))
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.base 5 (.d32 0xffffff50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_BE30000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x30, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x30)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x30, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x30) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x30) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x30).facts pre_rip)

private theorem spec_44898540FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xffffff40)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0x40, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xffffff40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_44899D48FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 11 (.base 5 (.d32 0xffffff48)))
      [.gpr 11, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x9D, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 11 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_448B8540FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 8 (.base 5 (.d32 0xffffff40)))
      [.gpr 5] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.base 5 (.d32 0xffffff40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B9D48FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 11 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 11, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 11 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4889C2 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC2] (fun s => s.RIP = p) (movR64R64Effect p 2 0)
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 2 0).facts pre_rip)

private theorem spec_8B8D30FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x8D, 0x30, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 1 (.base 5 (.d32 0xffffff30)))
      [.gpr 5] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x8D, 0x30, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 1 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 1 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 1 (.base 5 (.d32 0xffffff30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4489DA (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xDA] (fun s => s.RIP = p) (movR32R32Effect p 3 2 11)
      [.gpr 11] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xDA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 2 11).facts pre_rip)

private theorem spec_BE20000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x20, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x20)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x20, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x20) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x20) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x20).facts pre_rip)

noncomputable def o_b513_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1920) (movR32Imm32Effect (π.pc code 1920) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1920) (fun s => s.RIP = (π.pc code 1920)) (movR32Imm32Effect (π.pc code 1920) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b513_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1920)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b513_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1921) := by
  have f1 := (spec_BE01000000 (place_printf_core.pc code 1920)).facts
  have r1 := (spec_BE01000000 (place_printf_core.pc code 1920)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1921) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b513_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1921) (leaR64Effect (π.pc code 1921) 7 (.rip (π.rel32 code 55))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1921) (fun s => s.RIP = (π.pc code 1921)) (leaR64Effect (π.pc code 1921) 7 (.rip (π.rel32 code 55))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b513_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1921)
      [0x48, 0x8D, 0x3D, 0x62, 0x79, 0x00, 0x00] (o_b513_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1922) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1921) (fun s => s.RIP = (place_printf_core.pc code 1921)) (leaR64Effect (place_printf_core.pc code 1921) 7 (.rip (place_printf_core.rel32 code 55)))
      [] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 1921) 7 (.rip (place_printf_core.rel32 code 55))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x3D, 0x62, 0x79, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 1921) 0x48 (by kernel_decide) 7 (.rip (place_printf_core.rel32 code 55)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 1921) 0x48 (by kernel_decide) 7 (.rip (place_printf_core.rel32 code 55)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1922) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b513_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 1922) (ForAllInputs (DataStorePre (π.pc code 1922) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s ((π.pc code 1922) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 1922) 9 (.base 5 (.d32 0xfffffed0))) (Reg.operands [.gpr 9, .gpr 5] [])) #v[9, 5]
    (.nil)

theorem instr_b513_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1922)
      [0x4C, 0x89, 0x8D, 0xD0, 0xFE, 0xFF, 0xFF] (o_b513_3 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1923) := by
  have f3 := (spec_4C898DD0FEFFFF (place_printf_core.pc code 1922)).facts
  have r3 := (spec_4C898DD0FEFFFF (place_printf_core.pc code 1922)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1923) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b513_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 1923) (ForAllInputs (DataStorePre (π.pc code 1923) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 1923) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1923) 8 (.base 5 (.d32 0xfffffed8))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b513_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1923)
      [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (o_b513_4 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1924) := by
  have f4 := (spec_448985D8FEFFFF (place_printf_core.pc code 1923)).facts
  have r4 := (spec_448985D8FEFFFF (place_printf_core.pc code 1923)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1924) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b513_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 1924) (ForAllInputs (DataStorePre (π.pc code 1924) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 1924) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 1924) 1 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 1, .gpr 5] [])) #v[1, 5]
    (.nil)

theorem instr_b513_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1924)
      [0x48, 0x89, 0x8D, 0xE8, 0xFE, 0xFF, 0xFF] (o_b513_5 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1925) := by
  have f5 := (spec_48898DE8FEFFFF (place_printf_core.pc code 1924)).facts
  have r5 := (spec_48898DE8FEFFFF (place_printf_core.pc code 1924)).run cm blockCode
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1925) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b513_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 1925) (ForAllInputs (DataStorePre (π.pc code 1925) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1925) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 1925) 10 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 10, .gpr 5] [])) #v[10, 5]
    (.nil)

theorem instr_b513_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1925)
      [0x4C, 0x89, 0x95, 0xF0, 0xFE, 0xFF, 0xFF] (o_b513_6 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1926) := by
  have f6 := (spec_4C8995F0FEFFFF (place_printf_core.pc code 1925)).facts
  have r6 := (spec_4C8995F0FEFFFF (place_printf_core.pc code 1925)).run cm blockCode
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1926) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b513_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 1926) (ForAllInputs (DataStorePre (π.pc code 1926) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1926) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1926) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b513_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1926)
      [0x44, 0x89, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b513_7 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1927) := by
  have f7 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1926)).facts
  have r7 := (spec_44899DF8FEFFFF (place_printf_core.pc code 1926)).run cm blockCode
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1927) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b513 (π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.out (π.pc code 1927) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1928)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 1927) (ForAllInputs (DataPushPre (π.pc code 1927))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1928)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.const ⟨64, π.pc code 1928⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 66), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ { target := .local 514, kept := #v[], arity := rfl, guard := some (Fin.last 68) }))))

theorem last_b513 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1927)
      [0xE8, 0xFD, 0xD3, 0xFF, 0xFF] (t_b513 place_printf_core) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1927) (ForAllInputs (DataPushPre (place_printf_core.pc code 1927))) (callEffect (fun _ => (place_printf_core.sym "__fwritex")) (place_printf_core.pc code 1928))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1927) (place_printf_core.sym "__fwritex") (place_printf_core.pc code 1928)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xFD, 0xD3, 0xFF, 0xFF]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1927) 0xffffd3fd (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1927) 0xffffd3fd (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 66) (InstrLastInside.out (n := 66) f8 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 66), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "__fwritex") f8 r8 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 68) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b514_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1928) (movR64M64Effect (π.pc code 1928) 0 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1928) (ForAllInputs (DataLoadPre (π.pc code 1928) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1928) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1928) 0 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b514_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 514)) (place_printf_core.pc code 1928)
      [0x48, 0x8B, 0x85, 0x50, 0xFF, 0xFF, 0xFF] (o_b514_0 place_printf_core)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1929) := by
  have f0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1928)).facts
  have r0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1928)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1929) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1929) (movR32M32Effect (π.pc code 1929) 11 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1929) (ForAllInputs (DataLoadPre (π.pc code 1929) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1929) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1929) 11 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b514_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1929)
      [0x44, 0x8B, 0x9D, 0xF8, 0xFE, 0xFF, 0xFF] (o_b514_1 place_printf_core)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1930) := by
  have f1 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1929)).facts
  have r1 := (spec_448B9DF8FEFFFF (place_printf_core.pc code 1929)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1930) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1930) (movR64M64Effect (π.pc code 1930) 10 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 5] []) (.reg (.gpr 10))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 1930) (ForAllInputs (DataLoadPre (π.pc code 1930) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1930) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1930) 10 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b514_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1930)
      [0x4C, 0x8B, 0x95, 0xF0, 0xFE, 0xFF, 0xFF] (o_b514_2 place_printf_core)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1931) := by
  have f2 := (spec_4C8B95F0FEFFFF (place_printf_core.pc code 1930)).facts
  have r2 := (spec_4C8B95F0FEFFFF (place_printf_core.pc code 1930)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1931) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1931) (movR64M64Effect (π.pc code 1931) 1 (.base 5 (.d32 0xfffffee8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 1931) (ForAllInputs (DataLoadPre (π.pc code 1931) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 1931) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1931) 1 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b514_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1931)
      [0x48, 0x8B, 0x8D, 0xE8, 0xFE, 0xFF, 0xFF] (o_b514_3 place_printf_core)
      rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1932) := by
  have f3 := (spec_488B8DE8FEFFFF (place_printf_core.pc code 1931)).facts
  have r3 := (spec_488B8DE8FEFFFF (place_printf_core.pc code 1931)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1932) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1932) (movR32M32LowEffect (π.pc code 1932) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 1932) (ForAllInputs (DataLoadPre (π.pc code 1932) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 1932) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 1932) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b514_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1932)
      [0x8B, 0x00] (o_b514_4 place_printf_core)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1933) := by
  have f4 := (spec_8B00 (place_printf_core.pc code 1932)).facts
  have r4 := (spec_8B00 (place_printf_core.pc code 1932)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1933) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 1933) (movR32M32Effect (π.pc code 1933) 8 (.base 5 (.d32 0xfffffed8))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 1933) (ForAllInputs (DataLoadPre (π.pc code 1933) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 1933) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1933) 8 (.base 5 (.d32 0xfffffed8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b514_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1933)
      [0x44, 0x8B, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (o_b514_5 place_printf_core)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1934) := by
  have f5 := (spec_448B85D8FEFFFF (place_printf_core.pc code 1933)).facts
  have r5 := (spec_448B85D8FEFFFF (place_printf_core.pc code 1933)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1934) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 1934) (movR64M64Effect (π.pc code 1934) 9 (.base 5 (.d32 0xfffffed0))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 5] []) (.reg (.gpr 9))) #v[5]
    (.letOp (n := 68) (.exec (π.pc code 1934) (ForAllInputs (DataLoadPre (π.pc code 1934) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s ((π.pc code 1934) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1934) 9 (.base 5 (.d32 0xfffffed0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b514_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1934)
      [0x4C, 0x8B, 0x8D, 0xD0, 0xFE, 0xFF, 0xFF] (o_b514_6 place_printf_core)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1935) := by
  have f6 := (spec_4C8B8DD0FEFFFF (place_printf_core.pc code 1934)).facts
  have r6 := (spec_4C8B8DD0FEFFFF (place_printf_core.pc code 1934)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1935) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b514_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 1935) (ForAllInputs (DataStorePre (π.pc code 1935) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 1935) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 1935) 0 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[63, 5]
    (.nil)

theorem instr_b514_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1935)
      [0x89, 0x85, 0x00, 0xFF, 0xFF, 0xFF] (o_b514_7 place_printf_core)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1936) := by
  have f7 := (spec_898500FFFFFF (place_printf_core.pc code 1935)).facts
  have r7 := (spec_898500FFFFFF (place_printf_core.pc code 1935)).run cm blockCode
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1936) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b514_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 1936) (andR32Imm8Effect (π.pc code 1936) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 71) (.exec (π.pc code 1936) (fun s => s.RIP = (π.pc code 1936)) (andR32Imm8Effect (π.pc code 1936) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[63]
    (.nil))

theorem instr_b514_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1936)
      [0x83, 0xE0, 0x20] (o_b514_8 place_printf_core)
      rmap%[(0, 70), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1937) := by
  have f8 := (spec_83E020 (place_printf_core.pc code 1936)).facts
  have r8 := (spec_83E020 (place_printf_core.pc code 1936)).run cm blockCode
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f8 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 70), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1937) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b514 (_π : Placement) : Body LinuxUser.KernelData 72 :=
  .terminate (.br ⟨.local 502, RegMap.args [(0, 70), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩)

theorem last_b514 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 70), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 65), (9, 67), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1937)
      [0xE9, 0x8E, 0xFE, 0xFF, 0xFF] (t_b514 place_printf_core) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x8E, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1937) 0xfffffe8e (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1937) 0xfffffe8e (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 72) r9 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 502) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b515_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1938) (subR64R64Effect (π.pc code 1938) 9 1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 1] []) (.reg (.gpr 9))) #v[9, 1]
    (.letOp (n := 56) (.exec (π.pc code 1938) (fun s => s.RIP = (π.pc code 1938)) (subR64R64Effect (π.pc code 1938) 9 1) (Reg.operands [.gpr 9, .gpr 1] [])) #v[9, 1]
    (.nil))

theorem instr_b515_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 515)) (place_printf_core.pc code 1938)
      [0x49, 0x29, 0xC9] (o_b515_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1939) := by
  have f0 := (spec_4929C9 (place_printf_core.pc code 1938)).facts
  have r0 := (spec_4929C9 (place_printf_core.pc code 1938)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1939) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b515 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 503, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b515 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1939)
      [0xE9, 0x91, 0xFE, 0xFF, 0xFF] (t_b515 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x91, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1939) 0xfffffe91 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1939) 0xfffffe91 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 503) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b516_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1940) (xorR32R32Effect (π.pc code 1940) 3 12 12) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1940) (fun s => s.RIP = (π.pc code 1940)) (xorR32R32Effect (π.pc code 1940) 3 12 12) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b516_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 516)) (place_printf_core.pc code 1940)
      [0x45, 0x31, 0xE4] (o_b516_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1941) := by
  have f0 := (spec_4531E4 (place_printf_core.pc code 1940)).facts
  have r0 := (spec_4531E4 (place_printf_core.pc code 1940)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1941) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b516 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 502, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b516 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1941)
      [0xE9, 0x7E, 0xFE, 0xFF, 0xFF] (t_b516 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x7E, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1941) 0xfffffe7e (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1941) 0xfffffe7e (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 502) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b517_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1942) (movsxdR64M32Effect (π.pc code 1942) 7 0 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1942) (ForAllInputs (DataLoadPre (π.pc code 1942) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1942) + BitVec.ofNat 64 7)) 4)) (movsxdR64M32Effect (π.pc code 1942) 7 0 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b517_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 517)) (place_printf_core.pc code 1942)
      [0x48, 0x63, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (o_b517_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1943) := by
  have f0 := (spec_48638548FFFFFF (place_printf_core.pc code 1942)).facts
  have r0 := (spec_48638548FFFFFF (place_printf_core.pc code 1942)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1943) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b517_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1943) (movR64M64Effect (π.pc code 1943) 2 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1943) (ForAllInputs (DataLoadPre (π.pc code 1943) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1943) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1943) 2 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b517_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1943)
      [0x48, 0x8B, 0x95, 0x50, 0xFF, 0xFF, 0xFF] (o_b517_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1944) := by
  have f1 := (spec_488B9550FFFFFF (place_printf_core.pc code 1943)).facts
  have r1 := (spec_488B9550FFFFFF (place_printf_core.pc code 1943)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1944) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b517_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1944) (movR64R64Effect (π.pc code 1944) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 1944) (fun s => s.RIP = (π.pc code 1944)) (movR64R64Effect (π.pc code 1944) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b517_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1944)
      [0x48, 0x89, 0xCF] (o_b517_2 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1945) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1944) (fun s => s.RIP = (place_printf_core.pc code 1944)) (movR64R64Effect (place_printf_core.pc code 1944) 7 1)
      [.gpr 1] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_printf_core.pc code 1944) 7 1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xCF]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_printf_core.pc code 1944) 0x48 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_printf_core.pc code 1944) 0x48 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1945) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b517_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 1945) (ForAllInputs (DataStorePre (π.pc code 1945) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1945) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1945) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b517_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1945)
      [0x44, 0x89, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b517_3 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1946) := by
  have f3 := (spec_448985F0FEFFFF (place_printf_core.pc code 1945)).facts
  have r3 := (spec_448985F0FEFFFF (place_printf_core.pc code 1945)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1946) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b517_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 1946) (ForAllInputs (DataStorePre (π.pc code 1946) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1946) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 1946) 10 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 10, .gpr 5] [])) #v[10, 5]
    (.nil)

theorem instr_b517_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1946)
      [0x4C, 0x89, 0x95, 0xF8, 0xFE, 0xFF, 0xFF] (o_b517_4 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1947) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1946) (ForAllInputs (DataStorePre (place_printf_core.pc code 1946) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((place_printf_core.pc code 1946) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 1946) 10 (.base 5 (.d32 0xfffffef8)))
      [.gpr 10, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 1946) 10 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x95, 0xF8, 0xFE, 0xFF, 0xFF]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 1946) 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 1946) 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1947) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b517_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 67 :=
  .letOp (n := 63) (.out (π.pc code 1947) (cmpR64R64Effect (π.pc code 1947) 0 9) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 9] []) (.flag .ZF)) #v[55, 9]
    (.letOp (n := 64) (.out (π.pc code 1947) (cmpR64R64Effect (π.pc code 1947) 0 9) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 9] []) (.flag .SF)) #v[55, 9]
    (.letOp (n := 65) (.out (π.pc code 1947) (cmpR64R64Effect (π.pc code 1947) 0 9) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 9] []) (.flag .OF)) #v[55, 9]
    (.letOp (n := 66) (.exec (π.pc code 1947) (fun s => s.RIP = (π.pc code 1947)) (cmpR64R64Effect (π.pc code 1947) 0 9) (Reg.operands [.gpr 0, .gpr 9] [])) #v[55, 9]
    (.nil))))

theorem instr_b517_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1947)
      [0x4C, 0x39, 0xC8] (o_b517_5 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1948) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1947) (fun s => s.RIP = (place_printf_core.pc code 1947)) (cmpR64R64Effect (place_printf_core.pc code 1947) 0 9)
      [.gpr 0, .gpr 9] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_printf_core.pc code 1947) 0 9).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xC8]) f5
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_printf_core.pc code 1947) 0x4c 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_printf_core.pc code 1947) 0x4c 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f5 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 65) f5 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1948) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b517_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 1948) (ForAllInputs (DataStorePre (π.pc code 1948) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 1948) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1948) 11 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b517_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1948)
      [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (o_b517_6 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1949) := by
  have f6 := (spec_44899D00FFFFFF (place_printf_core.pc code 1948)).facts
  have r6 := (spec_44899D00FFFFFF (place_printf_core.pc code 1948)).run cm blockCode
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1949) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b517_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 1949) (atFlags (condHolds 15) (cmovR64R64Effect (π.pc code 1949) 4 0 9)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 0))) #v[55, 9, 63, 64, 65]
    (.letOp (n := 69) (.exec (π.pc code 1949) (fun s => s.RIP = (π.pc code 1949)) (atFlags (condHolds 15) (cmovR64R64Effect (π.pc code 1949) 4 0 9)) (Reg.operands [.gpr 0, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[55, 9, 63, 64, 65]
    (.nil))

theorem instr_b517_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1949)
      [0x49, 0x0F, 0x4F, 0xC1] (o_b517_7 place_printf_core)
      rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1950) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1949) (fun s => s.RIP = (place_printf_core.pc code 1949)) (atFlags (condHolds 15) (cmovR64R64Effect (place_printf_core.pc code 1949) 4 0 9))
      [.gpr 0, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF] [.reg 0, .rip] :=
    ((cmovR64R64Effect_footprint (place_printf_core.pc code 1949) 4 0 9 15).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x0F, 0x4F, 0xC1]) f7
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place_printf_core.pc code 1949) 15 0x49 (by kernel_decide) 0xc1 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place_printf_core.pc code 1949) 15 0x49 (by kernel_decide) 0xc1 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1950) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b517_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 71 :=
  .letOp (n := 70) (.exec (π.pc code 1950) (ForAllInputs (DataStorePre (π.pc code 1950) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1950) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 1950) 9 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 9, .gpr 5] [])) #v[9, 5]
    (.nil)

theorem instr_b517_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1950)
      [0x4C, 0x89, 0x8D, 0x48, 0xFF, 0xFF, 0xFF] (o_b517_8 place_printf_core)
      rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1951) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1950) (ForAllInputs (DataStorePre (place_printf_core.pc code 1950) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((place_printf_core.pc code 1950) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 1950) 9 (.base 5 (.d32 0xffffff48)))
      [.gpr 9, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 1950) 9 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x8D, 0x48, 0xFF, 0xFF, 0xFF]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 1950) 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 1950) 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 70) (InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1951) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b517_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 1951) (movR64R64Effect (π.pc code 1951) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 1951) (fun s => s.RIP = (π.pc code 1951)) (movR64R64Effect (π.pc code 1951) 6 0) (Reg.operands [.gpr 0] [])) #v[68]
    (.nil))

theorem instr_b517_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1951)
      [0x48, 0x89, 0xC6] (o_b517_9 place_printf_core)
      rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 71), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1952) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1951) (fun s => s.RIP = (place_printf_core.pc code 1951)) (movR64R64Effect (place_printf_core.pc code 1951) 6 0)
      [.gpr 0] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place_printf_core.pc code 1951) 6 0).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC6]) f9
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_printf_core.pc code 1951) 0x48 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_printf_core.pc code 1951) 0x48 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f9 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 71), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1952) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b517 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 1952) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1953)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 1952) (ForAllInputs (DataPushPre (π.pc code 1952))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1953)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 75) (.const ⟨64, π.pc code 1953⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 68), (1, 1), (2, 57), (3, 3), (4, 73), (5, 5), (6, 71), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 518, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))

theorem last_b517 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 71), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1952)
      [0xE8, 0x77, 0xD3, 0xFF, 0xFF] (t_b517 place_printf_core) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1952) (ForAllInputs (DataPushPre (place_printf_core.pc code 1952))) (callEffect (fun _ => (place_printf_core.sym "__fwritex")) (place_printf_core.pc code 1953))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1952) (place_printf_core.sym "__fwritex") (place_printf_core.pc code 1953)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x77, 0xD3, 0xFF, 0xFF]) f10
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1952) 0xffffd377 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1952) 0xffffd377 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f10 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 74) (ρ' := rmap%[(0, 68), (1, 1), (2, 57), (3, 3), (4, 73), (5, 5), (6, 71), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "__fwritex") f10 r10 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 75) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b518_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1953) (movR32M32Effect (π.pc code 1953) 8 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1953) (ForAllInputs (DataLoadPre (π.pc code 1953) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 1953) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1953) 8 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b518_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 518)) (place_printf_core.pc code 1953)
      [0x44, 0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b518_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1954) := by
  have f0 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1953)).facts
  have r0 := (spec_448B85F0FEFFFF (place_printf_core.pc code 1953)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1954) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b518_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1954) (movR64M64Effect (π.pc code 1954) 10 (.base 5 (.d32 0xfffffef8))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 5] []) (.reg (.gpr 10))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1954) (ForAllInputs (DataLoadPre (π.pc code 1954) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 1954) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1954) 10 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b518_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1954)
      [0x4C, 0x8B, 0x95, 0xF8, 0xFE, 0xFF, 0xFF] (o_b518_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1955) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1954) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1954) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((place_printf_core.pc code 1954) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_printf_core.pc code 1954) 10 (.base 5 (.d32 0xfffffef8)))
      [.gpr 5] [] [.reg 10, .rip] :=
    ((movR64M64Effect_footprint (place_printf_core.pc code 1954) 10 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x95, 0xF8, 0xFE, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_printf_core.pc code 1954) 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_printf_core.pc code 1954) 0x4c (by kernel_decide) 2 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1955) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b518_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1955) (movR32M32Effect (π.pc code 1955) 11 (.base 5 (.d32 0xffffff00))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 1955) (ForAllInputs (DataLoadPre (π.pc code 1955) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 1955) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1955) 11 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b518_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1955)
      [0x44, 0x8B, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (o_b518_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1956) := by
  have f2 := (spec_448B9D00FFFFFF (place_printf_core.pc code 1955)).facts
  have r2 := (spec_448B9D00FFFFFF (place_printf_core.pc code 1955)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1956) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b518_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1956) (movR64M64Effect (π.pc code 1956) 9 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 5] []) (.reg (.gpr 9))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 1956) (ForAllInputs (DataLoadPre (π.pc code 1956) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1956) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1956) 9 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b518_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1956)
      [0x4C, 0x8B, 0x8D, 0x48, 0xFF, 0xFF, 0xFF] (o_b518_3 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 61), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1957) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1956) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1956) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((place_printf_core.pc code 1956) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_printf_core.pc code 1956) 9 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 9, .rip] :=
    ((movR64M64Effect_footprint (place_printf_core.pc code 1956) 9 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x8D, 0x48, 0xFF, 0xFF, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_printf_core.pc code 1956) 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_printf_core.pc code 1956) 0x4c (by kernel_decide) 1 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 61), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1957) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b518 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 503, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 61), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)

theorem last_b518 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 61), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1957)
      [0xE9, 0x2C, 0xFE, 0xFF, 0xFF] (t_b518 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x2C, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1957) 0xfffffe2c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1957) 0xfffffe2c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 503) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b519_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1958) (movR32M32LowEffect (π.pc code 1958) 2 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1958) (ForAllInputs (DataLoadPre (π.pc code 1958) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1958) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1958) 2 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b519_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 519)) (place_printf_core.pc code 1958)
      [0x8B, 0x95, 0x48, 0xFF, 0xFF, 0xFF] (o_b519_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1959) := by
  have f0 := (spec_8B9548FFFFFF (place_printf_core.pc code 1958)).facts
  have r0 := (spec_8B9548FFFFFF (place_printf_core.pc code 1958)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1959) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b519_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1959) (addR32Imm8Effect (π.pc code 1959) 3 2 0x12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1959) (fun s => s.RIP = (π.pc code 1959)) (addR32Imm8Effect (π.pc code 1959) 3 2 0x12) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b519_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1959)
      [0x83, 0xC2, 0x12] (o_b519_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1960) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1959) (fun s => s.RIP = (place_printf_core.pc code 1959)) (addR32Imm8Effect (place_printf_core.pc code 1959) 3 2 0x12)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_printf_core.pc code 1959) 3 2 0x12).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC2, 0x12]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place_printf_core.pc code 1959) 0xc2 0x12 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place_printf_core.pc code 1959) 0xc2 0x12 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1960) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b519_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 63 :=
  .letOp (n := 59) (.out (π.pc code 1960) (cmpR32Imm8Effect (π.pc code 1960) 3 2 0x12) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 1960) (cmpR32Imm8Effect (π.pc code 1960) 3 2 0x12) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[57]
    (.letOp (n := 61) (.out (π.pc code 1960) (cmpR32Imm8Effect (π.pc code 1960) 3 2 0x12) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 1960) (fun s => s.RIP = (π.pc code 1960)) (cmpR32Imm8Effect (π.pc code 1960) 3 2 0x12) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))))

theorem instr_b519_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1960)
      [0x83, 0xFA, 0x12] (o_b519_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1961) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1960) (fun s => s.RIP = (place_printf_core.pc code 1960)) (cmpR32Imm8Effect (place_printf_core.pc code 1960) 3 2 0x12)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_printf_core.pc code 1960) 3 2 0x12).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFA, 0x12]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_printf_core.pc code 1960) 0xfa 0x12 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_printf_core.pc code 1960) 0xfa 0x12 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 61) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1961) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b519 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 524, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 520, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b519 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1961)
      [0x7F, 0x45] (t_b519 place_printf_core) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x45])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1961) 15 0x45))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1961) 15 0x45))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 524) (fall := place_printf_core.blockAddr code 520) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b520_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1962) (movR64M64Effect (π.pc code 1962) 0 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1962) (ForAllInputs (DataLoadPre (π.pc code 1962) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1962) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1962) 0 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b520_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 520)) (place_printf_core.pc code 1962)
      [0x48, 0x8B, 0x85, 0x50, 0xFF, 0xFF, 0xFF] (o_b520_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1963) := by
  have f0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1962)).facts
  have r0 := (spec_488B8550FFFFFF (place_printf_core.pc code 1962)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1963) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b520_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1963) (testM8Imm8Effect (π.pc code 1963) 3 (.base 0 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1963) (ForAllInputs (DataLoadPre (π.pc code 1963) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 1963) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 1963) 3 (.base 0 .none) 0x20) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b520_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1963)
      [0xF6, 0x00, 0x20] (o_b520_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1964) := by
  have f1 := (spec_F60020 (place_printf_core.pc code 1963)).facts
  have r1 := (spec_F60020 (place_printf_core.pc code 1963)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1964) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b520 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 526, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 521, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b520 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1964)
      [0x74, 0x6D] (t_b520 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x6D])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1964) 4 0x6d))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1964) 4 0x6d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 526) (fall := place_printf_core.blockAddr code 521) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b521_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1965) (xorR32Imm32Effect (π.pc code 1965) 7 13 0x2000) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 1965) (fun s => s.RIP = (π.pc code 1965)) (xorR32Imm32Effect (π.pc code 1965) 7 13 0x2000) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b521_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 521)) (place_printf_core.pc code 1965)
      [0x41, 0x81, 0xF5, 0x00, 0x20, 0x00, 0x00] (o_b521_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1966) := by
  have f0 := (spec_4181F500200000 (place_printf_core.pc code 1965)).facts
  have r0 := (spec_4181F500200000 (place_printf_core.pc code 1965)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1966) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b521_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 1966) (andR32Imm32Effect (π.pc code 1966) 7 13 0x12000) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 1966) (andR32Imm32Effect (π.pc code 1966) 7 13 0x12000) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 1966) (fun s => s.RIP = (π.pc code 1966)) (andR32Imm32Effect (π.pc code 1966) 7 13 0x12000) (Reg.operands [.gpr 13] [])) #v[55]
    (.nil)))

theorem instr_b521_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1966)
      [0x41, 0x81, 0xE5, 0x00, 0x20, 0x01, 0x00] (o_b521_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1967) := by
  have f1 := (spec_4181E500200100 (place_printf_core.pc code 1966)).facts
  have r1 := (spec_4181E500200100 (place_printf_core.pc code 1966)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1967) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b521 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 523, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 522, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩))

theorem last_b521 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1967)
      [0x75, 0x0D] (t_b521 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x0D])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 1967) 5 0xd))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 1967) 5 0xd))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 523) (fall := place_printf_core.blockAddr code 522) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b522_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1968) (cmpM8Imm8Effect (π.pc code 1968) 7 (.base 5 (.d32 0xffffff20)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1968) (ForAllInputs (DataLoadPre (π.pc code 1968) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((π.pc code 1968) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 1968) 7 (.base 5 (.d32 0xffffff20)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b522_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 522)) (place_printf_core.pc code 1968)
      [0x80, 0xBD, 0x20, 0xFF, 0xFF, 0xFF, 0x00] (o_b522_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1969) := by
  have f0 := (spec_80BD20FFFFFF00 (place_printf_core.pc code 1968)).facts
  have r0 := (spec_80BD20FFFFFF00 (place_printf_core.pc code 1968)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1969) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b522 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 528, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 523, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b522 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1969)
      [0x0F, 0x84, 0x87, 0x00, 0x00, 0x00] (t_b522 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x87, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 1969) 4 0x87))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 1969) 4 0x87))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 528) (fall := place_printf_core.blockAddr code 523) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b523_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1970) (movR32M32LowEffect (π.pc code 1970) 0 (.base 5 (.d32 0xffffff30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1970) (ForAllInputs (DataLoadPre (π.pc code 1970) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((π.pc code 1970) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1970) 0 (.base 5 (.d32 0xffffff30))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b523_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 523)) (place_printf_core.pc code 1970)
      [0x8B, 0x85, 0x30, 0xFF, 0xFF, 0xFF] (o_b523_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1971) := by
  have f0 := (spec_8B8530FFFFFF (place_printf_core.pc code 1970)).facts
  have r0 := (spec_8B8530FFFFFF (place_printf_core.pc code 1970)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1971) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b523_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1971) (movR64M64Effect (π.pc code 1971) 4 (.base 5 (.d32 0xfffffee0))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 5] []) (.reg (.gpr 4))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1971) (ForAllInputs (DataLoadPre (π.pc code 1971) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee0)) s ((π.pc code 1971) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1971) 4 (.base 5 (.d32 0xfffffee0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b523_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1971)
      [0x48, 0x8B, 0xA5, 0xE0, 0xFE, 0xFF, 0xFF] (o_b523_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1972) := by
  have f1 := (spec_488BA5E0FEFFFF (place_printf_core.pc code 1971)).facts
  have r1 := (spec_488BA5E0FEFFFF (place_printf_core.pc code 1971)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1972) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b523_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 1972) (cmpR32R32Effect (π.pc code 1972) 3 0 11) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 11] []) (.flag .SF)) #v[55, 11]
    (.letOp (n := 60) (.out (π.pc code 1972) (cmpR32R32Effect (π.pc code 1972) 3 0 11) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 11] []) (.flag .OF)) #v[55, 11]
    (.letOp (n := 61) (.exec (π.pc code 1972) (fun s => s.RIP = (π.pc code 1972)) (cmpR32R32Effect (π.pc code 1972) 3 0 11) (Reg.operands [.gpr 0, .gpr 11] [])) #v[55, 11]
    (.nil)))

theorem instr_b523_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1972)
      [0x44, 0x39, 0xD8] (o_b523_2 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1973) := by
  have f2 := (spec_4439D8 (place_printf_core.pc code 1972)).facts
  have r2 := (spec_4439D8 (place_printf_core.pc code 1972)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1973) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b523_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 1973) (atFlags (condHolds 12) (cmovR32R32Effect (π.pc code 1973) 4 0 11)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 0))) #v[55, 11, 59, 60]
    (.letOp (n := 63) (.exec (π.pc code 1973) (fun s => s.RIP = (π.pc code 1973)) (atFlags (condHolds 12) (cmovR32R32Effect (π.pc code 1973) 4 0 11)) (Reg.operands [.gpr 0, .gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[55, 11, 59, 60]
    (.nil))

theorem instr_b523_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1973)
      [0x41, 0x0F, 0x4C, 0xC3] (o_b523_3 place_printf_core)
      rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1974) := by
  have f3 := (spec_410F4CC3 (place_printf_core.pc code 1973)).facts
  have r3 := (spec_410F4CC3 (place_printf_core.pc code 1973)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1974) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b523_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 1974) (movR32R32Effect (π.pc code 1974) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 1974) (fun s => s.RIP = (π.pc code 1974)) (movR32R32Effect (π.pc code 1974) 3 15 0) (Reg.operands [.gpr 0] [])) #v[62]
    (.nil))

theorem instr_b523_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1974)
      [0x41, 0x89, 0xC7] (o_b523_4 place_printf_core)
      rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 64), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1975) := by
  have f4 := (spec_4189C7 (place_printf_core.pc code 1974)).facts
  have r4 := (spec_4189C7 (place_printf_core.pc code 1974)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 64), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1975) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b523 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .terminate (.br ⟨.local 13, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 64), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩)

theorem last_b523 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 62), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 64), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1975)
      [0xE9, 0x29, 0xDA, 0xFF, 0xFF] (t_b523 place_printf_core) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x29, 0xDA, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1975) 0xffffda29 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1975) 0xffffda29 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 66) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 13) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b524_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1976) (movR64M64Effect (π.pc code 1976) 7 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1976) (ForAllInputs (DataLoadPre (π.pc code 1976) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1976) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1976) 7 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b524_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 524)) (place_printf_core.pc code 1976)
      [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF] (o_b524_0 place_printf_core)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1977) := by
  have f0 := (spec_488BBD50FFFFFF (place_printf_core.pc code 1976)).facts
  have r0 := (spec_488BBD50FFFFFF (place_printf_core.pc code 1976)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1977) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b524_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1977) (movR32Imm32Effect (π.pc code 1977) 5 1 0x12) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1977) (fun s => s.RIP = (π.pc code 1977)) (movR32Imm32Effect (π.pc code 1977) 5 1 0x12) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b524_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1977)
      [0xB9, 0x12, 0x00, 0x00, 0x00] (o_b524_1 place_printf_core)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1978) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1977) (fun s => s.RIP = (place_printf_core.pc code 1977)) (movR32Imm32Effect (place_printf_core.pc code 1977) 5 1 0x12)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place_printf_core.pc code 1977) 5 1 0x12).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x12, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_printf_core.pc code 1977) 0xb9 (by kernel_decide) 0x12) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_printf_core.pc code 1977) 0xb9 (by kernel_decide) 0x12) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1978) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b524_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1978) (movR32Imm32Effect (π.pc code 1978) 5 6 0x30) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1978) (fun s => s.RIP = (π.pc code 1978)) (movR32Imm32Effect (π.pc code 1978) 5 6 0x30) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b524_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1978)
      [0xBE, 0x30, 0x00, 0x00, 0x00] (o_b524_2 place_printf_core)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1979) := by
  have f2 := (spec_BE30000000 (place_printf_core.pc code 1978)).facts
  have r2 := (spec_BE30000000 (place_printf_core.pc code 1978)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1979) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b524_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 1979) (ForAllInputs (DataStorePre (π.pc code 1979) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1979) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1979) 8 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b524_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1979)
      [0x44, 0x89, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b524_3 place_printf_core)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1980) := by
  have f3 := (spec_44898540FFFFFF (place_printf_core.pc code 1979)).facts
  have r3 := (spec_44898540FFFFFF (place_printf_core.pc code 1979)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1980) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b524_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 1980) (ForAllInputs (DataStorePre (π.pc code 1980) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1980) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1980) 11 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b524_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1980)
      [0x44, 0x89, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (o_b524_4 place_printf_core)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1981) := by
  have f4 := (spec_44899D48FFFFFF (place_printf_core.pc code 1980)).facts
  have r4 := (spec_44899D48FFFFFF (place_printf_core.pc code 1980)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1981) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b524 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 1981) (callEffect (fun _ => (π.sym "pad.part.0")) (π.pc code 1982)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1981) (ForAllInputs (DataPushPre (π.pc code 1981))) (callEffect (fun _ => (π.sym "pad.part.0")) (π.pc code 1982)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 1982⟩) #v[]
    (.terminate (.call ⟨.fn "pad.part.0", RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 525, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b524 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1981)
      [0xE8, 0x9F, 0xD8, 0xFF, 0xFF] (t_b524 place_printf_core) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1981) (ForAllInputs (DataPushPre (place_printf_core.pc code 1981))) (callEffect (fun _ => (place_printf_core.sym "pad.part.0")) (place_printf_core.pc code 1982))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1981) (place_printf_core.sym "pad.part.0") (place_printf_core.pc code 1982)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x9F, 0xD8, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1981) 0xffffd89f (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1981) 0xffffd89f (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "pad.part.0") f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b525_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1982) (movR32M32Effect (π.pc code 1982) 8 (.base 5 (.d32 0xffffff40))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1982) (ForAllInputs (DataLoadPre (π.pc code 1982) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1982) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1982) 8 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b525_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 525)) (place_printf_core.pc code 1982)
      [0x44, 0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b525_0 place_printf_core)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1983) := by
  have f0 := (spec_448B8540FFFFFF (place_printf_core.pc code 1982)).facts
  have r0 := (spec_448B8540FFFFFF (place_printf_core.pc code 1982)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1983) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b525_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1983) (movR32M32Effect (π.pc code 1983) 11 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1983) (ForAllInputs (DataLoadPre (π.pc code 1983) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1983) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1983) 11 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b525_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1983)
      [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (o_b525_1 place_printf_core)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1984) := by
  have f1 := (spec_448B9D48FFFFFF (place_printf_core.pc code 1983)).facts
  have r1 := (spec_448B9D48FFFFFF (place_printf_core.pc code 1983)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1984) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b525 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 520, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b525 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1984)
      [0xEB, 0x87] (t_b525 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x87])
    (fun hl => (jmp_rel8_effect_step_data (place_printf_core.pc code 1984) 0x87 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_printf_core.pc code 1984) 0x87 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 520) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b526_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1985) (movR64M64Effect (π.pc code 1985) 7 (.base 5 (.d32 0xfffffec0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1985) (ForAllInputs (DataLoadPre (π.pc code 1985) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec0)) s ((π.pc code 1985) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1985) 7 (.base 5 (.d32 0xfffffec0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b526_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 526)) (place_printf_core.pc code 1985)
      [0x48, 0x8B, 0xBD, 0xC0, 0xFE, 0xFF, 0xFF] (o_b526_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1986) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1985) (ForAllInputs (DataLoadPre (place_printf_core.pc code 1985) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec0)) s ((place_printf_core.pc code 1985) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_printf_core.pc code 1985) 7 (.base 5 (.d32 0xfffffec0)))
      [.gpr 5] [] [.reg 7, .rip] :=
    ((movR64M64Effect_footprint (place_printf_core.pc code 1985) 7 (.base 5 (.d32 0xfffffec0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xBD, 0xC0, 0xFE, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_printf_core.pc code 1985) 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xfffffec0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_printf_core.pc code 1985) 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xfffffec0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1986) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b526_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1986) (leaR64Effect (π.pc code 1986) 6 (.base 5 (.d8 0x80))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1986) (fun s => s.RIP = (π.pc code 1986)) (leaR64Effect (π.pc code 1986) 6 (.base 5 (.d8 0x80))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b526_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1986)
      [0x48, 0x8D, 0x75, 0x80] (o_b526_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1987) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1986) (fun s => s.RIP = (place_printf_core.pc code 1986)) (leaR64Effect (place_printf_core.pc code 1986) 6 (.base 5 (.d8 0x80)))
      [.gpr 5] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 1986) 6 (.base 5 (.d8 0x80))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x75, 0x80]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 1986) 0x48 (by kernel_decide) 6 (.base 5 (.d8 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 1986) 0x48 (by kernel_decide) 6 (.base 5 (.d8 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1987) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b526_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1987) (movR64R64Effect (π.pc code 1987) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 1987) (fun s => s.RIP = (π.pc code 1987)) (movR64R64Effect (π.pc code 1987) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b526_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1987)
      [0x48, 0x89, 0xC2] (o_b526_2 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1988) := by
  have f2 := (spec_4889C2 (place_printf_core.pc code 1987)).facts
  have r2 := (spec_4889C2 (place_printf_core.pc code 1987)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1988) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b526_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 1988) (ForAllInputs (DataStorePre (π.pc code 1988) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1988) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1988) 8 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b526_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1988)
      [0x44, 0x89, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b526_3 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1989) := by
  have f3 := (spec_44898540FFFFFF (place_printf_core.pc code 1988)).facts
  have r3 := (spec_44898540FFFFFF (place_printf_core.pc code 1988)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1989) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b526_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 1989) (ForAllInputs (DataStorePre (π.pc code 1989) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1989) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1989) 11 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b526_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1989)
      [0x44, 0x89, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (o_b526_4 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1990) := by
  have f4 := (spec_44899D48FFFFFF (place_printf_core.pc code 1989)).facts
  have r4 := (spec_44899D48FFFFFF (place_printf_core.pc code 1989)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1990) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b526_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1990) (subR64R64Effect (π.pc code 1990) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 64) (.exec (π.pc code 1990) (fun s => s.RIP = (π.pc code 1990)) (subR64R64Effect (π.pc code 1990) 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[57, 55]
    (.nil))

theorem instr_b526_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1990)
      [0x48, 0x29, 0xFE] (o_b526_5 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1991) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1990) (fun s => s.RIP = (place_printf_core.pc code 1990)) (subR64R64Effect (place_printf_core.pc code 1990) 6 7)
      [.gpr 6, .gpr 7] [] [.reg 6, .flags, .rip] :=
    ((subR64R64Effect_footprint (place_printf_core.pc code 1990) 6 7).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xFE]) f5
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place_printf_core.pc code 1990) 0x48 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place_printf_core.pc code 1990) 0x48 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1991) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b526 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 1991) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1992)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1991) (ForAllInputs (DataPushPre (π.pc code 1991))) (callEffect (fun _ => (π.sym "__fwritex")) (π.pc code 1992)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 1992⟩) #v[]
    (.terminate (.call ⟨.fn "__fwritex", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 65), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 527, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))

theorem last_b526 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1991)
      [0xE8, 0xAB, 0xD2, 0xFF, 0xFF] (t_b526 place_printf_core) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 1991) (ForAllInputs (DataPushPre (place_printf_core.pc code 1991))) (callEffect (fun _ => (place_printf_core.sym "__fwritex")) (place_printf_core.pc code 1992))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_printf_core.pc code 1991) (place_printf_core.sym "__fwritex") (place_printf_core.pc code 1992)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xAB, 0xD2, 0xFF, 0xFF]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_printf_core.pc code 1991) 0xffffd2ab (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_printf_core.pc code 1991) 0xffffd2ab (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 65), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.sym "__fwritex") f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 67) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b527_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1992) (movR32M32Effect (π.pc code 1992) 8 (.base 5 (.d32 0xffffff40))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 5] []) (.reg (.gpr 8))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1992) (ForAllInputs (DataLoadPre (π.pc code 1992) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1992) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1992) 8 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b527_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 527)) (place_printf_core.pc code 1992)
      [0x44, 0x8B, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b527_0 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1993) := by
  have f0 := (spec_448B8540FFFFFF (place_printf_core.pc code 1992)).facts
  have r0 := (spec_448B8540FFFFFF (place_printf_core.pc code 1992)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1993) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b527_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1993) (movR32M32Effect (π.pc code 1993) 11 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1993) (ForAllInputs (DataLoadPre (π.pc code 1993) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 1993) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 1993) 11 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b527_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1993)
      [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (o_b527_1 place_printf_core)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1994) := by
  have f1 := (spec_448B9D48FFFFFF (place_printf_core.pc code 1993)).facts
  have r1 := (spec_448B9D48FFFFFF (place_printf_core.pc code 1993)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1994) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b527 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 521, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b527 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1994)
      [0xE9, 0x5C, 0xFF, 0xFF, 0xFF] (t_b527 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x5C, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 1994) 0xffffff5c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 1994) 0xffffff5c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 521) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b528_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1995) (movR32M32LowEffect (π.pc code 1995) 1 (.base 5 (.d32 0xffffff30))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1995) (ForAllInputs (DataLoadPre (π.pc code 1995) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((π.pc code 1995) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 1995) 1 (.base 5 (.d32 0xffffff30))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b528_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 528)) (place_printf_core.pc code 1995)
      [0x8B, 0x8D, 0x30, 0xFF, 0xFF, 0xFF] (o_b528_0 place_printf_core)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1996) := by
  have f0 := (spec_8B8D30FFFFFF (place_printf_core.pc code 1995)).facts
  have r0 := (spec_8B8D30FFFFFF (place_printf_core.pc code 1995)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1996) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b528_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1996) (movR64M64Effect (π.pc code 1996) 7 (.base 5 (.d32 0xffffff50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1996) (ForAllInputs (DataLoadPre (π.pc code 1996) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff50)) s ((π.pc code 1996) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1996) 7 (.base 5 (.d32 0xffffff50))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b528_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1996)
      [0x48, 0x8B, 0xBD, 0x50, 0xFF, 0xFF, 0xFF] (o_b528_1 place_printf_core)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1997) := by
  have f1 := (spec_488BBD50FFFFFF (place_printf_core.pc code 1996)).facts
  have r1 := (spec_488BBD50FFFFFF (place_printf_core.pc code 1996)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1997) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b528_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1997) (movR32R32Effect (π.pc code 1997) 3 2 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 11] []) (.reg (.gpr 2))) #v[11]
    (.letOp (n := 60) (.exec (π.pc code 1997) (fun s => s.RIP = (π.pc code 1997)) (movR32R32Effect (π.pc code 1997) 3 2 11) (Reg.operands [.gpr 11] [])) #v[11]
    (.nil))

theorem instr_b528_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1997)
      [0x44, 0x89, 0xDA] (o_b528_2 place_printf_core)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1998) := by
  have f2 := (spec_4489DA (place_printf_core.pc code 1997)).facts
  have r2 := (spec_4489DA (place_printf_core.pc code 1997)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1998) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b528_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1998) (movR32Imm32Effect (π.pc code 1998) 5 6 0x20) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 1998) (fun s => s.RIP = (π.pc code 1998)) (movR32Imm32Effect (π.pc code 1998) 5 6 0x20) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b528_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1998)
      [0xBE, 0x20, 0x00, 0x00, 0x00] (o_b528_3 place_printf_core)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1999) := by
  have f3 := (spec_BE20000000 (place_printf_core.pc code 1998)).facts
  have r3 := (spec_BE20000000 (place_printf_core.pc code 1998)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 1999) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b528_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 1999) (ForAllInputs (DataStorePre (π.pc code 1999) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 1999) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 1999) 8 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b528_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 1999)
      [0x44, 0x89, 0x85, 0x40, 0xFF, 0xFF, 0xFF] (o_b528_4 place_printf_core)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 2000) := by
  have f4 := (spec_44898540FFFFFF (place_printf_core.pc code 1999)).facts
  have r4 := (spec_44898540FFFFFF (place_printf_core.pc code 1999)).run cm blockCode
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 2000) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

end ProvableZdr.Llama2c.Img.Fn.printf_core
