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

private theorem spec_448B9D48FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 11 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 11, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 11 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B8548FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xffffff48)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_C1E81F (p : BitVec 64) :
    EngineSpec p [0xC1, 0xE8, 0x1F] (fun s => s.RIP = p) (shrR32Effect p 3 0 31)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xE8, 0x1F]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step p 0xe8 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact p 0xe8 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shrR32Effect_footprint p 3 0 31).facts pre_rip)

private theorem spec_448985E8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xfffffee8)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_44899D00FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 11 (.base 5 (.d32 0xffffff00)))
      [.gpr 11, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 11 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4883EC10 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xEC, 0x10] (fun s => s.RIP = p) (subR64Imm8Effect p 4 0x10)
      [.gpr 4] [] [.reg 4, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 4 0x10).facts pre_rip)

private theorem spec_448B9D00FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 11 (.base 5 (.d32 0xffffff00)))
      [.gpr 5] [] [.reg 11, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x9D, 0x00, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff00)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 11 (.base 5 (.d32 0xffffff00))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448985D8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 8 (.base 5 (.d32 0xfffffed8)))
      [.gpr 8, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.base 5 (.d32 0xfffffed8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_44899D20FFFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x9D, 0x20, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s (p + BitVec.ofNat 64 7)) 4)) (movM32R32Effect p 11 (.base 5 (.d32 0xffffff20)))
      [.gpr 11, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x9D, 0x20, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 3 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 11 (.base 5 (.d32 0xffffff20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_8B8530FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0x30, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xffffff30)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0x30, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B85D8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s (p + BitVec.ofNat 64 7)) 4)) (movR32M32Effect p 8 (.base 5 (.d32 0xfffffed8)))
      [.gpr 5] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x85, 0xD8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.base 5 (.d32 0xfffffed8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B8564FFFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0x64, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xffffff64)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0x64, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff64))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_898520FFFFFF (p : BitVec 64) :
    EngineSpec p [0x89, 0x85, 0x20, 0xFF, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s (p + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect p 0 (.base 5 (.d32 0xffffff20)))
      [.gpr 0, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x85, 0x20, 0xFF, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.base 5 (.d32 0xffffff20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_0F9585C8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x0F, 0x95, 0x85, 0xC8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec8)) s (p + BitVec.ofNat 64 7)) 1)) (atFlags (condHolds 5) (setccM8Effect p 7 (.base 5 (.d32 0xfffffec8))))
      [.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF, .gpr 5] [.ZF] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x95, 0x85, 0xC8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (StepEffect.atFlags fun c => (setcc_m8_effect_step_data p 5 0 (.base 5 (.d32 0xfffffec8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) c))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (StepExact.atFlags fun c => (setcc_m8_effect_exact_data p 5 0 (.base 5 (.d32 0xfffffec8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) c))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((setccM8Effect_footprint p 7 (.base 5 (.d32 0xfffffec8)) 5).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_41F7C500080000 (p : BitVec 64) :
    EngineSpec p [0x41, 0xF7, 0xC5, 0x00, 0x08, 0x00, 0x00] (fun s => s.RIP = p) (testR32Imm32Effect p 7 13 0x800)
      [.gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF7, 0xC5, 0x00, 0x08, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_imm32_rex_effect_step p 0x41 0xc5 0x800 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_imm32_rex_effect_exact p 0x41 0xc5 0x800 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32Imm32Effect_footprint p 7 13 0x800).facts pre_rip)

private theorem spec_488985E8FEFFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s (p + BitVec.ofNat 64 7)) 8)) (movM64R64Effect p 0 (.base 5 (.d32 0xfffffee8)))
      [.gpr 0, .gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffee8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.base 5 (.d32 0xfffffee8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_41F6C501 (p : BitVec 64) :
    EngineSpec p [0x41, 0xF6, 0xC5, 0x01] (fun s => s.RIP = p) (testR8Imm8Effect p 13 0x1)
      [.gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF6, 0xC5, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r8_imm8_effect_step p 0x41 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_imm8_effect_exact p 0x41 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR8Imm8Effect_footprint p 13 0x1).facts pre_rip)

private theorem spec_C785F0FEFFFF01000000 (p : BitVec 64) :
    EngineSpec p [0xC7, 0x85, 0xF0, 0xFE, 0xFF, 0xFF, 0x01, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect p 10 (.base 5 (.d32 0xfffffef0)) 0x1)
      [.gpr 5] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x85, 0xF0, 0xFE, 0xFF, 0xFF, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data p (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data p (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32Imm32Effect_footprint p 10 (.base 5 (.d32 0xfffffef0)) 0x1).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_F68530FFFFFF20 (p : BitVec 64) :
    EngineSpec p [0xF6, 0x85, 0x30, 0xFF, 0xFF, 0xFF, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s (p + BitVec.ofNat 64 7)) 1)) (testM8Imm8Effect p 7 (.base 5 (.d32 0xffffff30)) 0x20)
      [.gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF6, 0x85, 0x30, 0xFF, 0xFF, 0xFF, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (test_m8_imm8_effect_step_data p (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (test_m8_imm8_effect_exact_data p (.base 5 (.d32 0xffffff30)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x20)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testM8Imm8Effect_footprint p 7 (.base 5 (.d32 0xffffff30)) 0x20).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B85F0FEFFFF (p : BitVec 64) :
    EngineSpec p [0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s (p + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect p 0 (.base 5 (.d32 0xfffffef0)))
      [.gpr 5] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.base 5 (.d32 0xfffffef0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.base 5 (.d32 0xfffffef0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4539DC (p : BitVec 64) :
    EngineSpec p [0x45, 0x39, 0xDC] (fun s => s.RIP = p) (cmpR32R32Effect p 3 12 11)
      [.gpr 12, .gpr 11] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xDC]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x45 0xdc (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x45 0xdc (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 12 11).facts pre_rip)

private theorem spec_41F7C500200000 (p : BitVec 64) :
    EngineSpec p [0x41, 0xF7, 0xC5, 0x00, 0x20, 0x00, 0x00] (fun s => s.RIP = p) (testR32Imm32Effect p 7 13 0x2000)
      [.gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF7, 0xC5, 0x00, 0x20, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_imm32_rex_effect_step p 0x41 0xc5 0x2000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_imm32_rex_effect_exact p 0x41 0xc5 0x2000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32Imm32Effect_footprint p 7 13 0x2000).facts pre_rip)

noncomputable def o_b193_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 720) (movR32M32Effect (π.pc code 720) 11 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 5] []) (.reg (.gpr 11))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 720) (ForAllInputs (DataLoadPre (π.pc code 720) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 720) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 720) 11 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b193_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 720)
      [0x44, 0x8B, 0x9D, 0x48, 0xFF, 0xFF, 0xFF] (o_b193_1 place_printf_core)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 721) := by
  have f1 := (spec_448B9D48FFFFFF (place_printf_core.pc code 720)).facts
  have r1 := (spec_448B9D48FFFFFF (place_printf_core.pc code 720)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 721) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b193 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 191, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b193 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 721)
      [0xEB, 0xB3] (t_b193 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xB3])
    (fun hl => (jmp_rel8_effect_step_data (place_printf_core.pc code 721) 0xb3 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_printf_core.pc code 721) 0xb3 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 191) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b194_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 722) (movR32M32LowEffect (π.pc code 722) 0 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 722) (ForAllInputs (DataLoadPre (π.pc code 722) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 722) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 722) 0 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b194_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 194)) (place_printf_core.pc code 722)
      [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (o_b194_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 723) := by
  have f0 := (spec_8B8548FFFFFF (place_printf_core.pc code 722)).facts
  have r0 := (spec_8B8548FFFFFF (place_printf_core.pc code 722)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 723) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b194_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 723) (shrR32Effect (π.pc code 723) 3 0 31) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 723) (fun s => s.RIP = (π.pc code 723)) (shrR32Effect (π.pc code 723) 3 0 31) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b194_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 723)
      [0xC1, 0xE8, 0x1F] (o_b194_1 place_printf_core)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 724) := by
  have f1 := (spec_C1E81F (place_printf_core.pc code 723)).facts
  have r1 := (spec_C1E81F (place_printf_core.pc code 723)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 724) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b194_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 724) (andR8M8Effect (π.pc code 724) 6 0 (.base 5 (.d32 0xffffff20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 5] []) (.reg (.gpr 0))) #v[57, 5]
    (.letOp (n := 60) (.out (π.pc code 724) (andR8M8Effect (π.pc code 724) 6 0 (.base 5 (.d32 0xffffff20))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 5] []) (.flag .ZF)) #v[57, 5]
    (.letOp (n := 61) (.exec (π.pc code 724) (ForAllInputs (DataLoadPre (π.pc code 724) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((π.pc code 724) + BitVec.ofNat 64 6)) 1)) (andR8M8Effect (π.pc code 724) 6 0 (.base 5 (.d32 0xffffff20))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[57, 5]
    (.nil)))

theorem instr_b194_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 724)
      [0x22, 0x85, 0x20, 0xFF, 0xFF, 0xFF] (o_b194_2 place_printf_core)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 725) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 724) (ForAllInputs (DataLoadPre (place_printf_core.pc code 724) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((place_printf_core.pc code 724) + BitVec.ofNat 64 6)) 1)) (andR8M8Effect (place_printf_core.pc code 724) 6 0 (.base 5 (.d32 0xffffff20)))
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    ((andR8M8Effect_footprint (place_printf_core.pc code 724) 6 0 (.base 5 (.d32 0xffffff20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x22, 0x85, 0x20, 0xFF, 0xFF, 0xFF]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (and_r8_m8_effect_step_data (place_printf_core.pc code 724) 0 (by kernel_decide) (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (and_r8_m8_effect_exact_data (place_printf_core.pc code 724) 0 (by kernel_decide) (.base 5 (.d32 0xffffff20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 725) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b194_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 725) (ForAllInputs (DataStorePre (π.pc code 725) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffecf)) s ((π.pc code 725) + BitVec.ofNat 64 6)) 1)) (movM8R8Effect (π.pc code 725) 6 0 (.base 5 (.d32 0xfffffecf))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[59, 5]
    (.nil)

theorem instr_b194_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 725)
      [0x88, 0x85, 0xCF, 0xFE, 0xFF, 0xFF] (o_b194_3 place_printf_core)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 726) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 725) (ForAllInputs (DataStorePre (place_printf_core.pc code 725) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffecf)) s ((place_printf_core.pc code 725) + BitVec.ofNat 64 6)) 1)) (movM8R8Effect (place_printf_core.pc code 725) 6 0 (.base 5 (.d32 0xfffffecf)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM8R8Effect_footprint (place_printf_core.pc code 725) 6 0 (.base 5 (.d32 0xfffffecf))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x88, 0x85, 0xCF, 0xFE, 0xFF, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_r8_effect_step_data (place_printf_core.pc code 725) 0 (by kernel_decide) (.base 5 (.d32 0xfffffecf)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_r8_effect_exact_data (place_printf_core.pc code 725) 0 (by kernel_decide) (.base 5 (.d32 0xfffffecf)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 726) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b194 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 63) ⟨.local 53, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 195, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b194 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 726)
      [0x0F, 0x85, 0xA5, 0xF5, 0xFF, 0xFF] (t_b194 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0xA5, 0xF5, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 726) 5 0xfffff5a5))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 726) 5 0xfffff5a5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 53) (fall := place_printf_core.blockAddr code 195) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b195 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 727)

theorem last_b195 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 195)) (place_printf_core.pc code 727)
      [0xDB, 0x6D, 0x80] (t_b195 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b196_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 728) (addR64Imm8Effect (π.pc code 728) 0 0xf) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 728) (fun s => s.RIP = (π.pc code 728)) (addR64Imm8Effect (π.pc code 728) 0 0xf) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b196_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 196)) (place_printf_core.pc code 728)
      [0x48, 0x83, 0xC0, 0x0F] (o_b196_0 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 729) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 728) (fun s => s.RIP = (place_printf_core.pc code 728)) (addR64Imm8Effect (place_printf_core.pc code 728) 0 0xf)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_printf_core.pc code 728) 0 0xf).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x0F]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_printf_core.pc code 728) 0x48 0xc0 0xf (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_printf_core.pc code 728) 0x48 0xc0 0xf (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 729) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b196_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 729) (ForAllInputs (DataStorePre (π.pc code 729) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 729) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 729) 8 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b196_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 729)
      [0x44, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b196_1 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 730) := by
  have f1 := (spec_448985E8FEFFFF (place_printf_core.pc code 729)).facts
  have r1 := (spec_448985E8FEFFFF (place_printf_core.pc code 729)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 730) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b196_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 730) (andEaxImm32Effect (π.pc code 730) 0x3ff0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 730) (fun s => s.RIP = (π.pc code 730)) (andEaxImm32Effect (π.pc code 730) 0x3ff0) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b196_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 730)
      [0x25, 0xF0, 0x3F, 0x00, 0x00] (o_b196_2 place_printf_core)
      rmap%[(0, 58), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 731) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 730) (fun s => s.RIP = (place_printf_core.pc code 730)) (andEaxImm32Effect (place_printf_core.pc code 730) 0x3ff0)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((andEaxImm32Effect_footprint (place_printf_core.pc code 730) 0x3ff0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xF0, 0x3F, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step (place_printf_core.pc code 730) 0x3ff0) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact (place_printf_core.pc code 730) 0x3ff0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 731) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b196_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 731) (ForAllInputs (DataStorePre (π.pc code 731) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 731) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 731) 11 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b196_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 58), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 731)
      [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (o_b196_3 place_printf_core)
      rmap%[(0, 58), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 732) := by
  have f3 := (spec_44899D00FFFFFF (place_printf_core.pc code 731)).facts
  have r3 := (spec_44899D00FFFFFF (place_printf_core.pc code 731)).run cm blockCode
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 58), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 732) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b196_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 732) (subR64R64Effect (π.pc code 732) 4 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 0] []) (.reg (.gpr 4))) #v[4, 58]
    (.letOp (n := 62) (.exec (π.pc code 732) (fun s => s.RIP = (π.pc code 732)) (subR64R64Effect (π.pc code 732) 4 0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 58]
    (.nil))

theorem instr_b196_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 58), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 732)
      [0x48, 0x29, 0xC4] (o_b196_4 place_printf_core)
      rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 733) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 732) (fun s => s.RIP = (place_printf_core.pc code 732)) (subR64R64Effect (place_printf_core.pc code 732) 4 0)
      [.gpr 4, .gpr 0] [] [.reg 4, .flags, .rip] :=
    ((subR64R64Effect_footprint (place_printf_core.pc code 732) 4 0).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xC4]) f4
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place_printf_core.pc code 732) 0x48 0xc4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place_printf_core.pc code 732) 0x48 0xc4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 733) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b196_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 733) (ForAllInputs (DataStorePre (π.pc code 733) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s ((π.pc code 733) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 733) 10 (.base 5 (.d32 0xffffff64)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b196_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 733)
      [0xC7, 0x85, 0x64, 0xFF, 0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00] (o_b196_5 place_printf_core)
      rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 734) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 733) (ForAllInputs (DataStorePre (place_printf_core.pc code 733) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s ((place_printf_core.pc code 733) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (place_printf_core.pc code 733) 10 (.base 5 (.d32 0xffffff64)) 0x0)
      [.gpr 5] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_printf_core.pc code 733) 10 (.base 5 (.d32 0xffffff64)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x85, 0x64, 0xFF, 0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_printf_core.pc code 733) (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_printf_core.pc code 733) (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 734) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b196_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 734) (ForAllInputs (DataStorePre (π.pc code 734) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((π.pc code 734) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 734) 4 (.base 5 (.d32 0xffffff40))) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b196_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 734)
      [0x48, 0x89, 0xA5, 0x40, 0xFF, 0xFF, 0xFF] (o_b196_6 place_printf_core)
      rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 735) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 734) (ForAllInputs (DataStorePre (place_printf_core.pc code 734) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff40)) s ((place_printf_core.pc code 734) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 734) 4 (.base 5 (.d32 0xffffff40)))
      [.gpr 4, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 734) 4 (.base 5 (.d32 0xffffff40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xA5, 0x40, 0xFF, 0xFF, 0xFF]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 734) 0x48 (by kernel_decide) 4 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 734) 0x48 (by kernel_decide) 4 (.base 5 (.d32 0xffffff40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 735) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b196_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 735) (ForAllInputs (DataStorePre (π.pc code 735) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((π.pc code 735) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 735) 4 (.base 5 (.d32 0xfffffef8))) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b196_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 735)
      [0x48, 0x89, 0xA5, 0xF8, 0xFE, 0xFF, 0xFF] (o_b196_7 place_printf_core)
      rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 736) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 735) (ForAllInputs (DataStorePre (place_printf_core.pc code 735) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef8)) s ((place_printf_core.pc code 735) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 735) 4 (.base 5 (.d32 0xfffffef8)))
      [.gpr 4, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 735) 4 (.base 5 (.d32 0xfffffef8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xA5, 0xF8, 0xFE, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 735) 0x48 (by kernel_decide) 4 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 735) 0x48 (by kernel_decide) 4 (.base 5 (.d32 0xfffffef8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 736) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b196_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 736) (fun s => s.RIP = (π.pc code 736)) (subR64Imm8Effect (π.pc code 736) 4 0x10) (Reg.operands [.gpr 4] [])) #v[61]
    (.nil)

theorem instr_b196_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 58), (4, 61), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 736)
      [0x48, 0x83, 0xEC, 0x10] (o_b196_8 place_printf_core)
      rmap%[(0, 58), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 737) := by
  have f8 := (spec_4883EC10 (place_printf_core.pc code 736)).facts
  have r8 := (spec_4883EC10 (place_printf_core.pc code 736)).run cm blockCode
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 58), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 737) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b196 (π : Placement) : Body LinuxUser.KernelData 67 :=
  cutBlock (π.pc code 737)

theorem last_b196 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 58), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 737)
      [0xD9, 0xC0] (t_b196 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b197_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 738) (ForAllInputs (DataLoadPre (π.pc code 738) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 738) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 738) 11 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b197_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 197)) (place_printf_core.pc code 738)
      [0x44, 0x8B, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (o_b197_0 place_printf_core)
      rmap%[(5, 5)] (place_printf_core.pc code 739) := by
  have f0 := (spec_448B9D00FFFFFF (place_printf_core.pc code 738)).facts
  have r0 := (spec_448B9D00FFFFFF (place_printf_core.pc code 738)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5)]) (p' := place_printf_core.pc code 739) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b197 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 739)

theorem last_b197 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5)] (place_printf_core.pc code 739)
      [0xDB, 0xAD, 0x20, 0xFF, 0xFF, 0xFF] (t_b197 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b198_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 740) (fun s => s.RIP = (π.pc code 740)) (leaR64Effect (π.pc code 740) 0 (.rip (π.rel32 code 24))) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b198_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 198)) (place_printf_core.pc code 740)
      [0x48, 0x8D, 0x05, 0x84, 0x90, 0x00, 0x00] (o_b198_0 place_printf_core)
      rmap%[] (place_printf_core.pc code 741) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 740) (fun s => s.RIP = (place_printf_core.pc code 740)) (leaR64Effect (place_printf_core.pc code 740) 0 (.rip (place_printf_core.rel32 code 24)))
      [] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 740) 0 (.rip (place_printf_core.rel32 code 24))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x05, 0x84, 0x90, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 740) 0x48 (by kernel_decide) 0 (.rip (place_printf_core.rel32 code 24)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 740) 0x48 (by kernel_decide) 0 (.rip (place_printf_core.rel32 code 24)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[]) (p' := place_printf_core.pc code 741) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b198 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 741)

theorem last_b198 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[] (place_printf_core.pc code 741)
      [0xD9, 0xE0] (t_b198 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b199_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 742) (fun s => s.RIP = (π.pc code 742)) (subR64Imm8Effect (π.pc code 742) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b199_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 199)) (place_printf_core.pc code 742)
      [0x48, 0x83, 0xEC, 0x10] (o_b199_0 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 743) := by
  have f0 := (spec_4883EC10 (place_printf_core.pc code 742)).facts
  have r0 := (spec_4883EC10 (place_printf_core.pc code 742)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 743) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b199_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 743) (ForAllInputs (DataStorePre (π.pc code 743) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 743) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 743) 8 (.base 5 (.d32 0xfffffed8))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b199_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 743)
      [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (o_b199_1 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 744) := by
  have f1 := (spec_448985D8FEFFFF (place_printf_core.pc code 743)).facts
  have r1 := (spec_448985D8FEFFFF (place_printf_core.pc code 743)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 744) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b199_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 744) (ForAllInputs (DataStorePre (π.pc code 744) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff00)) s ((π.pc code 744) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 744) 11 (.base 5 (.d32 0xffffff00))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b199_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 744)
      [0x44, 0x89, 0x9D, 0x00, 0xFF, 0xFF, 0xFF] (o_b199_2 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 745) := by
  have f2 := (spec_44899D00FFFFFF (place_printf_core.pc code 744)).facts
  have r2 := (spec_44899D00FFFFFF (place_printf_core.pc code 744)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 745) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b199 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 745)

theorem last_b199 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 745)
      [0xD9, 0xC0] (t_b199 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b200_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 746) (popR64Effect (π.pc code 746) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 746) (ForAllInputs (DataPopPre (π.pc code 746))) (popR64Effect (π.pc code 746) 1 2) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b200_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 200)) (place_printf_core.pc code 746)
      [0x5A] (o_b200_0 place_printf_core)
      rmap%[(4, 55)] (place_printf_core.pc code 747) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 746) (ForAllInputs (DataPopPre (place_printf_core.pc code 746))) (popR64Effect (place_printf_core.pc code 746) 1 2)
      [.gpr 4] [] [.reg 2, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_printf_core.pc code 746) 1 2).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5A]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_printf_core.pc code 746) 0x5a (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_printf_core.pc code 746) 0x5a (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 55)]) (p' := place_printf_core.pc code 747) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b200_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 747) (ForAllInputs (DataPopPre (π.pc code 747))) (popR64Effect (π.pc code 747) 1 1) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil)

theorem instr_b200_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 55)] (place_printf_core.pc code 747)
      [0x59] (o_b200_1 place_printf_core)
      rmap%[] (place_printf_core.pc code 748) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 747) (ForAllInputs (DataPopPre (place_printf_core.pc code 747))) (popR64Effect (place_printf_core.pc code 747) 1 1)
      [.gpr 4] [] [.reg 1, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_printf_core.pc code 747) 1 1).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x59]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_printf_core.pc code 747) 0x59 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_printf_core.pc code 747) 0x59 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[]) (p' := place_printf_core.pc code 748) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b200 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 748)

theorem last_b200 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[] (place_printf_core.pc code 748)
      [0xDB, 0xAD, 0x20, 0xFF, 0xFF, 0xFF] (t_b200 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b201_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 749) (fun s => s.RIP = (π.pc code 749)) (subR64Imm8Effect (π.pc code 749) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b201_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 201)) (place_printf_core.pc code 749)
      [0x48, 0x83, 0xEC, 0x10] (o_b201_0 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 750) := by
  have f0 := (spec_4883EC10 (place_printf_core.pc code 749)).facts
  have r0 := (spec_4883EC10 (place_printf_core.pc code 749)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 750) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b201_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 750) (ForAllInputs (DataStorePre (π.pc code 750) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 750) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 750) 8 (.base 5 (.d32 0xfffffed8))) (Reg.operands [.gpr 8, .gpr 5] [])) #v[8, 5]
    (.nil)

theorem instr_b201_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 750)
      [0x44, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (o_b201_1 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 751) := by
  have f1 := (spec_448985D8FEFFFF (place_printf_core.pc code 750)).facts
  have r1 := (spec_448985D8FEFFFF (place_printf_core.pc code 750)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 751) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b201_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 751) (fun s => s.RIP = (π.pc code 751)) (leaR64Effect (π.pc code 751) 7 (.base 5 (.d32 0xffffff64))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b201_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 751)
      [0x48, 0x8D, 0xBD, 0x64, 0xFF, 0xFF, 0xFF] (o_b201_2 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 752) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 751) (fun s => s.RIP = (place_printf_core.pc code 751)) (leaR64Effect (place_printf_core.pc code 751) 7 (.base 5 (.d32 0xffffff64)))
      [.gpr 5] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 751) 7 (.base 5 (.d32 0xffffff64))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0xBD, 0x64, 0xFF, 0xFF, 0xFF]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 751) 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 751) 0x48 (by kernel_decide) 7 (.base 5 (.d32 0xffffff64)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 752) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b201_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 752) (ForAllInputs (DataStorePre (π.pc code 752) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((π.pc code 752) + BitVec.ofNat 64 7)) 4)) (movM32R32Effect (π.pc code 752) 11 (.base 5 (.d32 0xffffff20))) (Reg.operands [.gpr 11, .gpr 5] [])) #v[11, 5]
    (.nil)

theorem instr_b201_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 752)
      [0x44, 0x89, 0x9D, 0x20, 0xFF, 0xFF, 0xFF] (o_b201_3 place_printf_core)
      rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 753) := by
  have f3 := (spec_44899D20FFFFFF (place_printf_core.pc code 752)).facts
  have r3 := (spec_44899D20FFFFFF (place_printf_core.pc code 752)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 753) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b201 (π : Placement) : Body LinuxUser.KernelData 59 :=
  cutBlock (π.pc code 753)

theorem last_b201 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 753)
      [0xDB, 0x3C, 0x24] (t_b201 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b202_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 754) (ForAllInputs (DataLoadPre (π.pc code 754) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((π.pc code 754) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 754) 0 (.base 5 (.d32 0xffffff30))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b202_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 202)) (place_printf_core.pc code 754)
      [0x8B, 0x85, 0x30, 0xFF, 0xFF, 0xFF] (o_b202_0 place_printf_core)
      rmap%[(5, 5)] (place_printf_core.pc code 755) := by
  have f0 := (spec_8B8530FFFFFF (place_printf_core.pc code 754)).facts
  have r0 := (spec_8B8530FFFFFF (place_printf_core.pc code 754)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(5, 5)]) (p' := place_printf_core.pc code 755) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b202_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 755) (ForAllInputs (DataLoadPre (π.pc code 755) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 755) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 755) 8 (.base 5 (.d32 0xfffffed8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b202_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(5, 5)] (place_printf_core.pc code 755)
      [0x44, 0x8B, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (o_b202_1 place_printf_core)
      rmap%[(5, 5)] (place_printf_core.pc code 756) := by
  have f1 := (spec_448B85D8FEFFFF (place_printf_core.pc code 755)).facts
  have r1 := (spec_448B85D8FEFFFF (place_printf_core.pc code 755)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5)]) (p' := place_printf_core.pc code 756) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b202 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 756)

theorem last_b202 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5)] (place_printf_core.pc code 756)
      [0xD8, 0xC0] (t_b202 place_printf_core) :=
  InstrLast.cut

noncomputable def t_b203 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 229, RegMap.args (entryMap (live 203)) 56⟩ ⟨.local 204, RegMap.args (entryMap (live 203)) 56⟩))

theorem last_b203 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 203)) (place_printf_core.pc code 757)
      [0x0F, 0x85, 0x24, 0x02, 0x00, 0x00] (t_b203 place_printf_core) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x24, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 757) 5 0x224))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 757) 5 0x224))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 229) (fall := place_printf_core.blockAddr code 204) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b204_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 758) (cmpR32Imm8Effect (π.pc code 758) 3 0 0x61) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 758) (fun s => s.RIP = (π.pc code 758)) (cmpR32Imm8Effect (π.pc code 758) 3 0 0x61) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b204_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 204)) (place_printf_core.pc code 758)
      [0x83, 0xF8, 0x61] (o_b204_0 place_printf_core)
      rmap%[(0, 0), (5, 5), (8, 8), (14, 14), (19, 55)] (place_printf_core.pc code 759) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 758) (fun s => s.RIP = (place_printf_core.pc code 758)) (cmpR32Imm8Effect (place_printf_core.pc code 758) 3 0 0x61)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_printf_core.pc code 758) 3 0 0x61).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x61]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_printf_core.pc code 758) 0xf8 0x61 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_printf_core.pc code 758) 0xf8 0x61 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (5, 5), (8, 8), (14, 14), (19, 55)]) (p' := place_printf_core.pc code 759) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b204 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 240, RegMap.args [(0, 0), (5, 5), (8, 8), (14, 14), (19, 55)] 58⟩ ⟨.local 205, RegMap.args [(0, 0), (5, 5), (8, 8), (14, 14), (19, 55)] 58⟩))

theorem last_b204 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 0), (5, 5), (8, 8), (14, 14), (19, 55)] (place_printf_core.pc code 759)
      [0x0F, 0x84, 0x39, 0x03, 0x00, 0x00] (t_b204 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x39, 0x03, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 759) 4 0x339))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 759) 4 0x339))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 240) (fall := place_printf_core.blockAddr code 205) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b205_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 760) (movR32M32LowEffect (π.pc code 760) 0 (.base 5 (.d32 0xffffff64))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 760) (ForAllInputs (DataLoadPre (π.pc code 760) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff64)) s ((π.pc code 760) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 760) 0 (.base 5 (.d32 0xffffff64))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b205_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 205)) (place_printf_core.pc code 760)
      [0x8B, 0x85, 0x64, 0xFF, 0xFF, 0xFF] (o_b205_0 place_printf_core)
      rmap%[(0, 55), (5, 5), (14, 14)] (place_printf_core.pc code 761) := by
  have f0 := (spec_8B8564FFFFFF (place_printf_core.pc code 760)).facts
  have r0 := (spec_8B8564FFFFFF (place_printf_core.pc code 760)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 761) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b205_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 761) (ForAllInputs (DataStorePre (π.pc code 761) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff20)) s ((π.pc code 761) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 761) 0 (.base 5 (.d32 0xffffff20))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b205_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (5, 5), (14, 14)] (place_printf_core.pc code 761)
      [0x89, 0x85, 0x20, 0xFF, 0xFF, 0xFF] (o_b205_1 place_printf_core)
      rmap%[(0, 55), (5, 5), (14, 14)] (place_printf_core.pc code 762) := by
  have f1 := (spec_898520FFFFFF (place_printf_core.pc code 761)).facts
  have r1 := (spec_898520FFFFFF (place_printf_core.pc code 761)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 762) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b205_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 762) (movR32M32LowEffect (π.pc code 762) 0 (.base 5 (.d32 0xffffff48))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 762) (ForAllInputs (DataLoadPre (π.pc code 762) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff48)) s ((π.pc code 762) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 762) 0 (.base 5 (.d32 0xffffff48))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b205_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (5, 5), (14, 14)] (place_printf_core.pc code 762)
      [0x8B, 0x85, 0x48, 0xFF, 0xFF, 0xFF] (o_b205_2 place_printf_core)
      rmap%[(0, 58), (5, 5), (14, 14)] (place_printf_core.pc code 763) := by
  have f2 := (spec_8B8548FFFFFF (place_printf_core.pc code 762)).facts
  have r2 := (spec_8B8548FFFFFF (place_printf_core.pc code 762)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 763) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b205_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 63 :=
  .letOp (n := 60) (.out (π.pc code 763) (testR32R32Effect (π.pc code 763) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[58, 58]
    (.letOp (n := 61) (.out (π.pc code 763) (testR32R32Effect (π.pc code 763) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[58, 58]
    (.letOp (n := 62) (.exec (π.pc code 763) (fun s => s.RIP = (π.pc code 763)) (testR32R32Effect (π.pc code 763) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[58, 58]
    (.nil)))

theorem instr_b205_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 58), (5, 5), (14, 14)] (place_printf_core.pc code 763)
      [0x85, 0xC0] (o_b205_3 place_printf_core)
      rmap%[(0, 58), (5, 5), (14, 14), (19, 60), (20, 61)] (place_printf_core.pc code 764) := by
  have f3 := (spec_85C0 (place_printf_core.pc code 763)).facts
  have r3 := (spec_85C0 (place_printf_core.pc code 763)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 61) f3 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 58), (5, 5), (14, 14), (19, 60), (20, 61)]) (p' := place_printf_core.pc code 764) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b205 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 8)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 300, RegMap.args [(0, 58), (5, 5), (14, 14), (19, 60), (20, 61)] 64⟩ ⟨.local 206, RegMap.args [(0, 58), (5, 5), (14, 14), (19, 60), (20, 61)] 64⟩))

theorem last_b205 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 58), (5, 5), (14, 14), (19, 60), (20, 61)] (place_printf_core.pc code 764)
      [0x0F, 0x88, 0x6A, 0x08, 0x00, 0x00] (t_b205 place_printf_core) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x88, 0x6A, 0x08, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 764) 8 0x86a))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 764) 8 0x86a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 300) (fall := place_printf_core.blockAddr code 206) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b206_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 765) (ForAllInputs (DataStorePre (π.pc code 765) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffec8)) s ((π.pc code 765) + BitVec.ofNat 64 7)) 1)) (atFlags (condHolds 5) (setccM8Effect (π.pc code 765) 7 (.base 5 (.d32 0xfffffec8)))) (Reg.operands [.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF, .gpr 5] [.ZF])) #v[5, 19]
    (.nil)

theorem instr_b206_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 206)) (place_printf_core.pc code 765)
      [0x0F, 0x95, 0x85, 0xC8, 0xFE, 0xFF, 0xFF] (o_b206_0 place_printf_core)
      rmap%[(0, 0), (5, 5), (14, 14), (19, 19)] (place_printf_core.pc code 766) := by
  have f0 := (spec_0F9585C8FEFFFF (place_printf_core.pc code 765)).facts
  have r0 := (spec_0F9585C8FEFFFF (place_printf_core.pc code 765)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (5, 5), (14, 14), (19, 19)]) (p' := place_printf_core.pc code 766) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b206_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 766) (addR32Imm8Effect (π.pc code 766) 3 0 0x1d) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 766) (fun s => s.RIP = (π.pc code 766)) (addR32Imm8Effect (π.pc code 766) 3 0 0x1d) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b206_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (5, 5), (14, 14), (19, 19)] (place_printf_core.pc code 766)
      [0x83, 0xC0, 0x1D] (o_b206_1 place_printf_core)
      rmap%[(0, 56), (5, 5), (14, 14)] (place_printf_core.pc code 767) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 766) (fun s => s.RIP = (place_printf_core.pc code 766)) (addR32Imm8Effect (place_printf_core.pc code 766) 3 0 0x1d)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_printf_core.pc code 766) 3 0 0x1d).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC0, 0x1D]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place_printf_core.pc code 766) 0xc0 0x1d (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place_printf_core.pc code 766) 0xc0 0x1d (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 767) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 767) (imulR64R64Imm32Effect (π.pc code 767) 7 0 0 0x38e38e39) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 767) (fun s => s.RIP = (π.pc code 767)) (imulR64R64Imm32Effect (π.pc code 767) 7 0 0 0x38e38e39) (Reg.operands [.gpr 0] [])) #v[56]
    (.nil))

theorem instr_b206_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (5, 5), (14, 14)] (place_printf_core.pc code 767)
      [0x48, 0x69, 0xC0, 0x39, 0x8E, 0xE3, 0x38] (o_b206_2 place_printf_core)
      rmap%[(0, 58), (5, 5), (14, 14)] (place_printf_core.pc code 768) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 767) (fun s => s.RIP = (place_printf_core.pc code 767)) (imulR64R64Imm32Effect (place_printf_core.pc code 767) 7 0 0 0x38e38e39)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR64R64Imm32Effect_footprint (place_printf_core.pc code 767) 7 0 0 0x38e38e39).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x69, 0xC0, 0x39, 0x8E, 0xE3, 0x38]) f2
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_imm32_effect_step (place_printf_core.pc code 767) 0x48 (by kernel_decide) 0xc0 (by kernel_decide) 0x38e38e39) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_imm32_effect_exact (place_printf_core.pc code 767) 0x48 (by kernel_decide) 0xc0 (by kernel_decide) 0x38e38e39) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 768) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 768) (shrR64Effect (π.pc code 768) 4 0 33) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 768) (fun s => s.RIP = (π.pc code 768)) (shrR64Effect (π.pc code 768) 4 0 33) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[58]
    (.nil))

theorem instr_b206_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 58), (5, 5), (14, 14)] (place_printf_core.pc code 768)
      [0x48, 0xC1, 0xE8, 0x21] (o_b206_3 place_printf_core)
      rmap%[(0, 60), (5, 5), (14, 14)] (place_printf_core.pc code 769) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 768) (fun s => s.RIP = (place_printf_core.pc code 768)) (shrR64Effect (place_printf_core.pc code 768) 4 0 33)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((shrR64Effect_footprint (place_printf_core.pc code 768) 4 0 33).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE8, 0x21]) f3
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step (place_printf_core.pc code 768) 0x48 0xe8 0x21 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact (place_printf_core.pc code 768) 0x48 0xe8 0x21 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 60), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 769) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 769) (addR64Imm8Effect (π.pc code 769) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 769) (fun s => s.RIP = (π.pc code 769)) (addR64Imm8Effect (π.pc code 769) 0 0x1) (Reg.operands [.gpr 0] [])) #v[60]
    (.nil))

theorem instr_b206_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 60), (5, 5), (14, 14)] (place_printf_core.pc code 769)
      [0x48, 0x83, 0xC0, 0x01] (o_b206_4 place_printf_core)
      rmap%[(0, 62), (5, 5), (14, 14)] (place_printf_core.pc code 770) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 769) (fun s => s.RIP = (place_printf_core.pc code 769)) (addR64Imm8Effect (place_printf_core.pc code 769) 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_printf_core.pc code 769) 0 0x1).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x01]) f4
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_printf_core.pc code 769) 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_printf_core.pc code 769) 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 62), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 770) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 770) (ForAllInputs (DataStorePre (π.pc code 770) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((π.pc code 770) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 770) 0 (.base 5 (.d32 0xfffffed8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[62, 5]
    (.nil)

theorem instr_b206_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 62), (5, 5), (14, 14)] (place_printf_core.pc code 770)
      [0x48, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF] (o_b206_5 place_printf_core)
      rmap%[(0, 62), (5, 5), (14, 14)] (place_printf_core.pc code 771) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 770) (ForAllInputs (DataStorePre (place_printf_core.pc code 770) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed8)) s ((place_printf_core.pc code 770) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 770) 0 (.base 5 (.d32 0xfffffed8)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 770) 0 (.base 5 (.d32 0xfffffed8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x85, 0xD8, 0xFE, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 770) 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 770) 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 62), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 771) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b206_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 771) (shlR64Effect (π.pc code 771) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 771) (fun s => s.RIP = (π.pc code 771)) (shlR64Effect (π.pc code 771) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[62]
    (.nil))

theorem instr_b206_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 62), (5, 5), (14, 14)] (place_printf_core.pc code 771)
      [0x48, 0xC1, 0xE0, 0x02] (o_b206_6 place_printf_core)
      rmap%[(0, 65), (5, 5), (14, 14)] (place_printf_core.pc code 772) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 771) (fun s => s.RIP = (place_printf_core.pc code 771)) (shlR64Effect (place_printf_core.pc code 771) 4 0 2)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((shlR64Effect_footprint (place_printf_core.pc code 771) 4 0 2).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE0, 0x02]) f6
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place_printf_core.pc code 771) 0x48 0xe0 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place_printf_core.pc code 771) 0x48 0xe0 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 772) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 772) (ForAllInputs (DataStorePre (π.pc code 772) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s ((π.pc code 772) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 772) 0 (.base 5 (.d32 0xfffffed0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[65, 5]
    (.nil)

theorem instr_b206_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 65), (5, 5), (14, 14)] (place_printf_core.pc code 772)
      [0x48, 0x89, 0x85, 0xD0, 0xFE, 0xFF, 0xFF] (o_b206_7 place_printf_core)
      rmap%[(0, 65), (5, 5), (14, 14)] (place_printf_core.pc code 773) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 772) (ForAllInputs (DataStorePre (place_printf_core.pc code 772) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffed0)) s ((place_printf_core.pc code 772) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_printf_core.pc code 772) 0 (.base 5 (.d32 0xfffffed0)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_printf_core.pc code 772) 0 (.base 5 (.d32 0xfffffed0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x85, 0xD0, 0xFE, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_printf_core.pc code 772) 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_printf_core.pc code 772) 0x48 (by kernel_decide) 0 (.base 5 (.d32 0xfffffed0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 65), (5, 5), (14, 14)]) (p' := place_printf_core.pc code 773) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b206 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .terminate (.br ⟨.local 233, RegMap.args [(0, 65), (5, 5), (14, 14)] 68⟩)

theorem last_b206 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 65), (5, 5), (14, 14)] (place_printf_core.pc code 773)
      [0xE9, 0x36, 0x02, 0x00, 0x00] (t_b206 place_printf_core) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x36, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 773) 0x236 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 773) 0x236 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 68) r8 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 233) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b207_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 774) (movR32Imm32Effect (π.pc code 774) 5 0 0x1cb8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 774) (fun s => s.RIP = (π.pc code 774)) (movR32Imm32Effect (π.pc code 774) 5 0 0x1cb8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b207_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 207)) (place_printf_core.pc code 774)
      [0xB8, 0xB8, 0x1C, 0x00, 0x00] (o_b207_0 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 775) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 774) (fun s => s.RIP = (place_printf_core.pc code 774)) (movR32Imm32Effect (place_printf_core.pc code 774) 5 0 0x1cb8)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place_printf_core.pc code 774) 5 0 0x1cb8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0xB8, 0x1C, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_printf_core.pc code 774) 0xb8 (by kernel_decide) 0x1cb8) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_printf_core.pc code 774) 0xb8 (by kernel_decide) 0x1cb8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 775) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 775) (fun s => s.RIP = (π.pc code 775)) (movR32Imm32Effect (π.pc code 775) 6 14 0x727) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b207_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 775)
      [0x41, 0xBE, 0x27, 0x07, 0x00, 0x00] (o_b207_1 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 776) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 775) (fun s => s.RIP = (place_printf_core.pc code 775)) (movR32Imm32Effect (place_printf_core.pc code 775) 6 14 0x727)
      [] [] [.reg 14, .rip] :=
    ((movR32Imm32Effect_footprint (place_printf_core.pc code 775) 6 14 0x727).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBE, 0x27, 0x07, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place_printf_core.pc code 775) 0x41 0xbe (by kernel_decide) (by kernel_decide) 0x727) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place_printf_core.pc code 775) 0x41 0xbe (by kernel_decide) (by kernel_decide) 0x727) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 776) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b207 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 196, RegMap.args [(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] 58⟩)

theorem last_b207 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 776)
      [0xE9, 0x80, 0xFE, 0xFF, 0xFF] (t_b207 place_printf_core) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x80, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 776) 0xfffffe80 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 776) 0xfffffe80 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 196) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b208_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 777) (testR32Imm32Effect (π.pc code 777) 7 13 0x800) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 777) (fun s => s.RIP = (π.pc code 777)) (testR32Imm32Effect (π.pc code 777) 7 13 0x800) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b208_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 208)) (place_printf_core.pc code 777)
      [0x41, 0xF7, 0xC5, 0x00, 0x08, 0x00, 0x00] (o_b208_0 place_printf_core)
      rmap%[(4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 55)] (place_printf_core.pc code 778) := by
  have f0 := (spec_41F7C500080000 (place_printf_core.pc code 777)).facts
  have r0 := (spec_41F7C500080000 (place_printf_core.pc code 777)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 55)]) (p' := place_printf_core.pc code 778) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b208 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 211, RegMap.args [(4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 55)] 58⟩ ⟨.local 209, RegMap.args [(4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 55)] 58⟩))

theorem last_b208 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 55)] (place_printf_core.pc code 778)
      [0x75, 0x32] (t_b208 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x32])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 778) 5 0x32))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 778) 5 0x32))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 211) (fall := place_printf_core.blockAddr code 209) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b209_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 779) (leaR64Effect (π.pc code 779) 0 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 779) (fun s => s.RIP = (π.pc code 779)) (leaR64Effect (π.pc code 779) 0 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b209_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 209)) (place_printf_core.pc code 779)
      [0x48, 0x8D, 0x05, 0x66, 0x8F, 0x00, 0x00] (o_b209_0 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13)] (place_printf_core.pc code 780) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 779) (fun s => s.RIP = (place_printf_core.pc code 779)) (leaR64Effect (place_printf_core.pc code 779) 0 (.rip (place_printf_core.rel32 code 25)))
      [] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 779) 0 (.rip (place_printf_core.rel32 code 25))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x05, 0x66, 0x8F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 779) 0x48 (by kernel_decide) 0 (.rip (place_printf_core.rel32 code 25)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 779) 0x48 (by kernel_decide) 0 (.rip (place_printf_core.rel32 code 25)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13)]) (p' := place_printf_core.pc code 780) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b209_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 780) (ForAllInputs (DataStorePre (π.pc code 780) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 780) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 780) 0 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b209_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13)] (place_printf_core.pc code 780)
      [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b209_1 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13)] (place_printf_core.pc code 781) := by
  have f1 := (spec_488985E8FEFFFF (place_printf_core.pc code 780)).facts
  have r1 := (spec_488985E8FEFFFF (place_printf_core.pc code 780)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13)]) (p' := place_printf_core.pc code 781) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b209_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 781) (testR8Imm8Effect (π.pc code 781) 13 0x1) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 59) (.exec (π.pc code 781) (fun s => s.RIP = (π.pc code 781)) (testR8Imm8Effect (π.pc code 781) 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b209_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13)] (place_printf_core.pc code 781)
      [0x41, 0xF6, 0xC5, 0x01] (o_b209_2 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 58)] (place_printf_core.pc code 782) := by
  have f2 := (spec_41F6C501 (place_printf_core.pc code 781)).facts
  have r2 := (spec_41F6C501 (place_printf_core.pc code 781)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 58)]) (p' := place_printf_core.pc code 782) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b209 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 199, RegMap.args [(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 58)] 61⟩ ⟨.local 210, RegMap.args [(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 58)] 61⟩))

theorem last_b209 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11), (13, 13), (19, 58)] (place_printf_core.pc code 782)
      [0x0F, 0x84, 0xE3, 0xFE, 0xFF, 0xFF] (t_b209 place_printf_core) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xE3, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_printf_core.pc code 782) 4 0xfffffee3))
    (fun _ => (jcc_rel32_effect_exact (place_printf_core.pc code 782) 4 0xfffffee3))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 199) (fall := place_printf_core.blockAddr code 210) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b210_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 783) (ForAllInputs (DataStorePre (π.pc code 783) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 783) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 783) 10 (.base 5 (.d32 0xfffffef0)) 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b210_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 210)) (place_printf_core.pc code 783)
      [0xC7, 0x85, 0xF0, 0xFE, 0xFF, 0xFF, 0x01, 0x00, 0x00, 0x00] (o_b210_0 place_printf_core)
      rmap%[(0, 0), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 784) := by
  have f0 := (spec_C785F0FEFFFF01000000 (place_printf_core.pc code 783)).facts
  have r0 := (spec_C785F0FEFFFF01000000 (place_printf_core.pc code 783)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 784) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b210_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 784) (addR64Imm8Effect (π.pc code 784) 0 0x5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 784) (fun s => s.RIP = (π.pc code 784)) (addR64Imm8Effect (π.pc code 784) 0 0x5) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b210_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 784)
      [0x48, 0x83, 0xC0, 0x05] (o_b210_1 place_printf_core)
      rmap%[(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 785) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 784) (fun s => s.RIP = (place_printf_core.pc code 784)) (addR64Imm8Effect (place_printf_core.pc code 784) 0 0x5)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_printf_core.pc code 784) 0 0x5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x05]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_printf_core.pc code 784) 0x48 0xc0 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_printf_core.pc code 784) 0x48 0xc0 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 785) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b210_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 785) (ForAllInputs (DataStorePre (π.pc code 785) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 785) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 785) 0 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[56, 5]
    (.nil)

theorem instr_b210_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 785)
      [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b210_2 place_printf_core)
      rmap%[(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 786) := by
  have f2 := (spec_488985E8FEFFFF (place_printf_core.pc code 785)).facts
  have r2 := (spec_488985E8FEFFFF (place_printf_core.pc code 785)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 786) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b210 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 199, RegMap.args [(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)] 59⟩)

theorem last_b210 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 56), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 786)
      [0xE9, 0xC9, 0xFE, 0xFF, 0xFF] (t_b210 place_printf_core) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xC9, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 786) 0xfffffec9 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 786) 0xfffffec9 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 199) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b211_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 787) (leaR64Effect (π.pc code 787) 0 (.rip (π.rel32 code 26))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 787) (fun s => s.RIP = (π.pc code 787)) (leaR64Effect (π.pc code 787) 0 (.rip (π.rel32 code 26))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b211_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 211)) (place_printf_core.pc code 787)
      [0x48, 0x8D, 0x05, 0x36, 0x8F, 0x00, 0x00] (o_b211_0 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 788) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 787) (fun s => s.RIP = (place_printf_core.pc code 787)) (leaR64Effect (place_printf_core.pc code 787) 0 (.rip (place_printf_core.rel32 code 26)))
      [] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_printf_core.pc code 787) 0 (.rip (place_printf_core.rel32 code 26))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x05, 0x36, 0x8F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_printf_core.pc code 787) 0x48 (by kernel_decide) 0 (.rip (place_printf_core.rel32 code 26)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_printf_core.pc code 787) 0x48 (by kernel_decide) 0 (.rip (place_printf_core.rel32 code 26)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 788) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b211_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 788) (ForAllInputs (DataStorePre (π.pc code 788) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 788) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 788) 10 (.base 5 (.d32 0xfffffef0)) 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b211_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 788)
      [0xC7, 0x85, 0xF0, 0xFE, 0xFF, 0xFF, 0x01, 0x00, 0x00, 0x00] (o_b211_1 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 789) := by
  have f1 := (spec_C785F0FEFFFF01000000 (place_printf_core.pc code 788)).facts
  have r1 := (spec_C785F0FEFFFF01000000 (place_printf_core.pc code 788)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 789) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b211_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 789) (ForAllInputs (DataStorePre (π.pc code 789) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffee8)) s ((π.pc code 789) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 789) 0 (.base 5 (.d32 0xfffffee8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b211_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 789)
      [0x48, 0x89, 0x85, 0xE8, 0xFE, 0xFF, 0xFF] (o_b211_2 place_printf_core)
      rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 790) := by
  have f2 := (spec_488985E8FEFFFF (place_printf_core.pc code 789)).facts
  have r2 := (spec_488985E8FEFFFF (place_printf_core.pc code 789)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)]) (p' := place_printf_core.pc code 790) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b211 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 199, RegMap.args [(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] 59⟩)

theorem last_b211 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (4, 4), (5, 5), (8, 8), (11, 11)] (place_printf_core.pc code 790)
      [0xE9, 0xAC, 0xFE, 0xFF, 0xFF] (t_b211 place_printf_core) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xAC, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_printf_core.pc code 790) 0xfffffeac (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_printf_core.pc code 790) 0xfffffeac (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_printf_core.blockAddr code 199) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b212_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 791) (testM8Imm8Effect (π.pc code 791) 7 (.base 5 (.d32 0xffffff30)) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 791) (ForAllInputs (DataLoadPre (π.pc code 791) (fun s => AddrMode.addr (.base 5 (.d32 0xffffff30)) s ((π.pc code 791) + BitVec.ofNat 64 7)) 1)) (testM8Imm8Effect (π.pc code 791) 7 (.base 5 (.d32 0xffffff30)) 0x20) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b212_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 212)) (place_printf_core.pc code 791)
      [0xF6, 0x85, 0x30, 0xFF, 0xFF, 0xFF, 0x20] (o_b212_0 place_printf_core)
      rmap%[(5, 5), (19, 55)] (place_printf_core.pc code 792) := by
  have f0 := (spec_F68530FFFFFF20 (place_printf_core.pc code 791)).facts
  have r0 := (spec_F68530FFFFFF20 (place_printf_core.pc code 791)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(5, 5), (19, 55)]) (p' := place_printf_core.pc code 792) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b212 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 220, RegMap.args [(5, 5), (19, 55)] 58⟩ ⟨.local 213, RegMap.args [(5, 5), (19, 55)] 58⟩))

theorem last_b212 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(5, 5), (19, 55)] (place_printf_core.pc code 792)
      [0x75, 0x75] (t_b212 place_printf_core) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x75])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 792) 5 0x75))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 792) 5 0x75))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 220) (fall := place_printf_core.blockAddr code 213) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b213 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 793)

theorem last_b213 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) (entryMap (live 213)) (place_printf_core.pc code 793)
      [0xDF, 0xE8] (t_b213 place_printf_core) :=
  InstrLast.cut

noncomputable def o_b214_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 794) (movR32M32LowEffect (π.pc code 794) 0 (.base 5 (.d32 0xfffffef0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 794) (ForAllInputs (DataLoadPre (π.pc code 794) (fun s => AddrMode.addr (.base 5 (.d32 0xfffffef0)) s ((π.pc code 794) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 794) 0 (.base 5 (.d32 0xfffffef0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b214_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 214)) (place_printf_core.pc code 794)
      [0x8B, 0x85, 0xF0, 0xFE, 0xFF, 0xFF] (o_b214_0 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 795) := by
  have f0 := (spec_8B85F0FEFFFF (place_printf_core.pc code 794)).facts
  have r0 := (spec_8B85F0FEFFFF (place_printf_core.pc code 794)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 795) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b214_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 795) (leaR32Effect (π.pc code 795) 4 12 (.base 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 795) (fun s => s.RIP = (π.pc code 795)) (leaR32Effect (π.pc code 795) 4 12 (.base 0 (.d8 0x3))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b214_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 795)
      [0x44, 0x8D, 0x60, 0x03] (o_b214_1 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 796) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 795) (fun s => s.RIP = (place_printf_core.pc code 795)) (leaR32Effect (place_printf_core.pc code 795) 4 12 (.base 0 (.d8 0x3)))
      [.gpr 0] [] [.reg 12, .rip] :=
    ((leaR32Effect_footprint (place_printf_core.pc code 795) 4 12 (.base 0 (.d8 0x3))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x60, 0x03]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_printf_core.pc code 795) 0x44 (by kernel_decide) 4 (.base 0 (.d8 0x3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_printf_core.pc code 795) 0x44 (by kernel_decide) 4 (.base 0 (.d8 0x3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 796) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b214_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 796) (cmpR32R32Effect (π.pc code 796) 3 12 11) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 11] []) (.flag .SF)) #v[57, 11]
    (.letOp (n := 60) (.out (π.pc code 796) (cmpR32R32Effect (π.pc code 796) 3 12 11) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 11] []) (.flag .OF)) #v[57, 11]
    (.letOp (n := 61) (.exec (π.pc code 796) (fun s => s.RIP = (π.pc code 796)) (cmpR32R32Effect (π.pc code 796) 3 12 11) (Reg.operands [.gpr 12, .gpr 11] [])) #v[57, 11]
    (.nil)))

theorem instr_b214_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 796)
      [0x45, 0x39, 0xDC] (o_b214_2 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 797) := by
  have f2 := (spec_4539DC (place_printf_core.pc code 796)).facts
  have r2 := (spec_4539DC (place_printf_core.pc code 796)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 797) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b214_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 797) (atFlags (condHolds 13) (setccR8Effect (π.pc code 797) 4 14)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 14))) #v[14, 59, 60]
    (.letOp (n := 63) (.exec (π.pc code 797) (fun s => s.RIP = (π.pc code 797)) (atFlags (condHolds 13) (setccR8Effect (π.pc code 797) 4 14)) (Reg.operands [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[14, 59, 60]
    (.nil))

theorem instr_b214_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 797)
      [0x41, 0x0F, 0x9D, 0xC6] (o_b214_3 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 798) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_printf_core.pc code 797) (fun s => s.RIP = (place_printf_core.pc code 797)) (atFlags (condHolds 13) (setccR8Effect (place_printf_core.pc code 797) 4 14))
      [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF] [.reg 14, .rip] :=
    ((setccR8Effect_footprint (place_printf_core.pc code 797) 4 14 13).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x9D, 0xC6]) f3
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step (place_printf_core.pc code 797) 13 0x41 (by kernel_decide) 0xc6 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact (place_printf_core.pc code 797) 13 0x41 (by kernel_decide) 0xc6 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 798) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b214_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 798) (testR32Imm32Effect (π.pc code 798) 7 13 0x2000) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 65) (.exec (π.pc code 798) (fun s => s.RIP = (π.pc code 798)) (testR32Imm32Effect (π.pc code 798) 7 13 0x2000) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b214_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 798)
      [0x41, 0xF7, 0xC5, 0x00, 0x20, 0x00, 0x00] (o_b214_4 place_printf_core)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 799) := by
  have f4 := (spec_41F7C500200000 (place_printf_core.pc code 798)).facts
  have r4 := (spec_41F7C500200000 (place_printf_core.pc code 798)).run cm blockCode
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_printf_core.pc code 799) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b214 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 216, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 215, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩))

theorem last_b214 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_printf_core ctx (ir place_printf_core)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 62), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_printf_core.pc code 799)
      [0x75, 0x05] (t_b214 place_printf_core) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x05])
    (fun _ => (jcc_rel8_effect_step (place_printf_core.pc code 799) 5 0x5))
    (fun _ => (jcc_rel8_effect_exact (place_printf_core.pc code 799) 5 0x5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 66) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_printf_core.blockAddr code 216) (fall := place_printf_core.blockAddr code 215) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.printf_core
