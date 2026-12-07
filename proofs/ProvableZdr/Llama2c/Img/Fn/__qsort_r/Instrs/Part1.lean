/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__qsort_r
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bsf
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shld
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shrd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__qsort_r

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4157 (p : BitVec 64) :
    EngineSpec p [0x41, 0x57] (ForAllInputs (DataPushPre p)) (pushR64Effect p 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x57]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data p 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data p 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pushR64Effect_footprint p 2 15).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))

private theorem spec_4531ED (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xED] (fun s => s.RIP = p) (xorR32R32Effect p 3 13 13)
      [] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xED]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 13).facts pre_rip)

private theorem spec_BB01000000 (p : BitVec 64) :
    EngineSpec p [0xBB, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 3 0x1)
      [] [] [.reg 3, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBB, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbb (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbb (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 3 0x1).facts pre_rip)

private theorem spec_41BA01000000 (p : BitVec 64) :
    EngineSpec p [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 6 10 0x1)
      [] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step p 0x41 0xba (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact p 0x41 0xba (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 6 10 0x1).facts pre_rip)

private theorem spec_488B4C2410 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x4C, 0x24, 0x10] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 1 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4C, 0x24, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 1 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B542408 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x54, 0x24, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 2 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x54, 0x24, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 2 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4589D0 (p : BitVec 64) :
    EngineSpec p [0x45, 0x89, 0xD0] (fun s => s.RIP = p) (movR32R32Effect p 3 8 10)
      [.gpr 10] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x45 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x45 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 8 10).facts pre_rip)

private theorem spec_4D89F9 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x89, 0xF9] (fun s => s.RIP = p) (movR64R64Effect p 9 15)
      [.gpr 15] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x89, 0xF9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4d 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4d 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 9 15).facts pre_rip)

private theorem spec_4C89F6 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xF6] (fun s => s.RIP = p) (movR64R64Effect p 6 14)
      [.gpr 14] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 6 14).facts pre_rip)

private theorem spec_448954242C (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x54, 0x24, 0x2C] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s (p + BitVec.ofNat 64 5)) 4)) (movM32R32Effect p 10 (.sib 4 none 0 (.d8 0x2c)))
      [.gpr 10, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x54, 0x24, 0x2C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 10 (.sib 4 none 0 (.d8 0x2c))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_48897C2420 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x7C, 0x24, 0x20] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (p + BitVec.ofNat 64 5)) 8)) (movM64R64Effect p 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 7, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x7C, 0x24, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 7 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_448B54242C (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x54, 0x24, 0x2C] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s (p + BitVec.ofNat 64 5)) 4)) (movR32M32Effect p 10 (.sib 4 none 0 (.d8 0x2c)))
      [.gpr 4] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x54, 0x24, 0x2C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 10 (.sib 4 none 0 (.d8 0x2c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B7C2420 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x7C, 0x24, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x7C, 0x24, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_B940000000 (p : BitVec 64) :
    EngineSpec p [0xB9, 0x40, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 1 0x40)
      [] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x40, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xb9 (by kernel_decide) 0x40) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xb9 (by kernel_decide) 0x40) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 1 0x40).facts pre_rip)

private theorem spec_4889DA (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDA] (fun s => s.RIP = p) (movR64R64Effect p 2 3)
      [.gpr 3] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 2 3).facts pre_rip)

private theorem spec_4C89E8 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xE8] (fun s => s.RIP = p) (movR64R64Effect p 0 13)
      [.gpr 13] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xE8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 0 13).facts pre_rip)

private theorem spec_48D3E3 (p : BitVec 64) :
    EngineSpec p [0x48, 0xD3, 0xE3] (fun s => s.RIP = p) (shlR64ClEffect p 3 3)
      [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xD3, 0xE3]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_cl_effect_step p 0x48 0xe3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_cl_effect_exact p 0x48 0xe3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shlR64ClEffect_footprint p 3 3).facts pre_rip)

private theorem spec_4883CB01 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xCB, 0x01] (fun s => s.RIP = p) (orR64Imm8Effect p 3 0x1)
      [.gpr 3] [] [.reg 3, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xCB, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (or_r64_imm8_effect_step p 0x48 0xcb 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r64_imm8_effect_exact p 0x48 0xcb 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((orR64Imm8Effect_footprint p 3 0x1).facts pre_rip)

private theorem spec_4989C5 (p : BitVec 64) :
    EngineSpec p [0x49, 0x89, 0xC5] (fun s => s.RIP = p) (movR64R64Effect p 13 0)
      [.gpr 0] [] [.reg 13, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC5]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x49 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x49 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 13 0).facts pre_rip)

private theorem spec_4C01F7 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x01, 0xF7] (fun s => s.RIP = p) (addR64R64Effect p 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xF7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 7 14).facts pre_rip)

private theorem spec_4839EF (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xEF] (fun s => s.RIP = p) (cmpR64R64Effect p 7 5)
      [.gpr 7, .gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xEF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 7 5).facts pre_rip)

private theorem spec_48895C2430 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x5C, 0x24, 0x30] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (p + BitVec.ofNat 64 5)) 8)) (movM64R64Effect p 3 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 3, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x5C, 0x24, 0x30]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 3 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 3 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 3 (.sib 4 none 0 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4589D1 (p : BitVec 64) :
    EngineSpec p [0x45, 0x89, 0xD1] (fun s => s.RIP = p) (movR32R32Effect p 3 9 10)
      [.gpr 10] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x45 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x45 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 9 10).facts pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place___qsort_r.pc code 0)
      [0x41, 0x57] (o_b0_0 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 1) := by
  have f0 := (spec_4157 (place___qsort_r.pc code 0)).facts
  have r0 := (spec_4157 (place___qsort_r.pc code 0)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (imulR64R64Effect (π.pc code 1) 4 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (imulR64R64Effect (π.pc code 1) 4 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 1)
      [0x48, 0x0F, 0xAF, 0xF2] (o_b0_1 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 1) (fun s => s.RIP = (place___qsort_r.pc code 1)) (imulR64R64Effect (place___qsort_r.pc code 1) 4 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] :=
    ((imulR64R64Effect_footprint (place___qsort_r.pc code 1) 4 6 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x0F, 0xAF, 0xF2]) f1
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_effect_step (place___qsort_r.pc code 1) 0x48 (by kernel_decide) 0xf2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_effect_exact (place___qsort_r.pc code 1) 0x48 (by kernel_decide) 0xf2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 2)
      [0x41, 0x56] (o_b0_2 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 2) (ForAllInputs (DataPushPre (place___qsort_r.pc code 2))) (pushR64Effect (place___qsort_r.pc code 2) 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___qsort_r.pc code 2) 2 14).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x56]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place___qsort_r.pc code 2) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place___qsort_r.pc code 2) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 3)
      [0x41, 0x55] (o_b0_3 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 3) (ForAllInputs (DataPushPre (place___qsort_r.pc code 3))) (pushR64Effect (place___qsort_r.pc code 3) 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___qsort_r.pc code 3) 2 13).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x55]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place___qsort_r.pc code 3) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place___qsort_r.pc code 3) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 4)
      [0x41, 0x54] (o_b0_4 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 4) (ForAllInputs (DataPushPre (place___qsort_r.pc code 4))) (pushR64Effect (place___qsort_r.pc code 4) 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___qsort_r.pc code 4) 2 12).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x54]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place___qsort_r.pc code 4) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place___qsort_r.pc code 4) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 5)
      [0x55] (o_b0_5 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 5) (ForAllInputs (DataPushPre (place___qsort_r.pc code 5))) (pushR64Effect (place___qsort_r.pc code 5) 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___qsort_r.pc code 5) 1 5).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x55]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place___qsort_r.pc code 5) 0x55 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place___qsort_r.pc code 5) 0x55 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 6)
      [0x53] (o_b0_6 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 6) (ForAllInputs (DataPushPre (place___qsort_r.pc code 6))) (pushR64Effect (place___qsort_r.pc code 6) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___qsort_r.pc code 6) 1 3).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x53]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place___qsort_r.pc code 6) 0x53 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place___qsort_r.pc code 6) 0x53 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 7) (subR64Imm32Effect (π.pc code 7) 4 0x348) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm32Effect (π.pc code 7) 4 0x348) (Reg.operands [.gpr 4] [])) #v[67]
    (.nil))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 7)
      [0x48, 0x81, 0xEC, 0x48, 0x03, 0x00, 0x00] (o_b0_7 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 7) (fun s => s.RIP = (place___qsort_r.pc code 7)) (subR64Imm32Effect (place___qsort_r.pc code 7) 4 0x348)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm32Effect_footprint (place___qsort_r.pc code 7) 4 0x348).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xEC, 0x48, 0x03, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm32_effect_step (place___qsort_r.pc code 7) 0x48 0xec 0x348 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm32_effect_exact (place___qsort_r.pc code 7) 0x48 0xec 0x348 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 8) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 69]
    (.nil)

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 8)
      [0x48, 0x89, 0x4C, 0x24, 0x08] (o_b0_8 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 8) (ForAllInputs (DataStorePre (place___qsort_r.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place___qsort_r.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place___qsort_r.pc code 8) 1 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place___qsort_r.pc code 8) 1 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x4C, 0x24, 0x08]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___qsort_r.pc code 8) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___qsort_r.pc code 8) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 9) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 69]
    (.nil)

theorem instr_b0_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 9)
      [0x4C, 0x89, 0x44, 0x24, 0x10] (o_b0_9 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 10) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 9) (ForAllInputs (DataStorePre (place___qsort_r.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place___qsort_r.pc code 9) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place___qsort_r.pc code 9) 8 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place___qsort_r.pc code 9) 8 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x44, 0x24, 0x10]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___qsort_r.pc code 9) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___qsort_r.pc code 9) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 10) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 10) (testR64R64Effect (π.pc code 10) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 74) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR64R64Effect (π.pc code 10) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[57, 57]
    (.nil))

theorem instr_b0_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 10)
      [0x48, 0x85, 0xF6] (o_b0_10 place___qsort_r)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 11) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 10) (fun s => s.RIP = (place___qsort_r.pc code 10)) (testR64R64Effect (place___qsort_r.pc code 10) 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place___qsort_r.pc code 10) 6 6).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xF6]) f10
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place___qsort_r.pc code 10) 0x48 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place___qsort_r.pc code 10) 0x48 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f10 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 11) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.pure (condOp 4)) #v[73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 11)
      [0x0F, 0x84, 0x1F, 0x03, 0x00, 0x00] (t_b0 place___qsort_r) := by
  have r11 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x1F, 0x03, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 11) 4 0x31f))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 11) 4 0x31f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 75) r11 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 34) (fall := place___qsort_r.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 12) (movqXmmR64Effect (π.pc code 12) 5 0 2) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movqXmmR64Effect (π.pc code 12) 5 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place___qsort_r.pc code 12)
      [0x66, 0x48, 0x0F, 0x6E, 0xC2] (o_b1_0 place___qsort_r)
      rmap%[(2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 13) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 12) (fun s => s.RIP = (place___qsort_r.pc code 12)) (movqXmmR64Effect (place___qsort_r.pc code 12) 5 0 2)
      [.gpr 2] [] [.xmm 0, .rip] :=
    ((movqXmmR64Effect_footprint (place___qsort_r.pc code 12) 5 0 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x48, 0x0F, 0x6E, 0xC2]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_xmm_r64_rex_effect_step (place___qsort_r.pc code 12) 0x48 (by kernel_decide) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_xmm_r64_rex_effect_exact (place___qsort_r.pc code 12) 0x48 (by kernel_decide) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 13) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 13)
      [0x48, 0x89, 0xF0] (o_b1_1 place___qsort_r)
      rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 14) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 13) (fun s => s.RIP = (place___qsort_r.pc code 13)) (movR64R64Effect (place___qsort_r.pc code 13) 0 6)
      [.gpr 6] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 13) 0 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xF0]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 13) 0x48 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 13) 0x48 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 14) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 14)
      [0x49, 0x89, 0xD6] (o_b1_2 place___qsort_r)
      rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 15) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 14) (fun s => s.RIP = (place___qsort_r.pc code 14)) (movR64R64Effect (place___qsort_r.pc code 14) 14 2)
      [.gpr 2] [] [.reg 14, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 14) 14 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xD6]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 14) 0x49 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 14) 0x49 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 15) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 15) (subR64R64Effect (π.pc code 15) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 2]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (subR64R64Effect (π.pc code 15) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.nil))

theorem instr_b1_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 15)
      [0x48, 0x29, 0xD0] (o_b1_3 place___qsort_r)
      rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 16) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 15) (fun s => s.RIP = (place___qsort_r.pc code 15)) (subR64R64Effect (place___qsort_r.pc code 15) 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___qsort_r.pc code 15) 0 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xD0]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___qsort_r.pc code 15) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___qsort_r.pc code 15) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 16) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 16) (punpcklqdqXmmXmmEffect (π.pc code 16) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[55, 55]
    (.letOp (n := 64) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (punpcklqdqXmmXmmEffect (π.pc code 16) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[55, 55]
    (.nil))

theorem instr_b1_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 16)
      [0x66, 0x0F, 0x6C, 0xC0] (o_b1_4 place___qsort_r)
      rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 17) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 16) (fun s => s.RIP = (place___qsort_r.pc code 16)) (punpcklqdqXmmXmmEffect (place___qsort_r.pc code 16) 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] :=
    ((punpcklqdqXmmXmmEffect_footprint (place___qsort_r.pc code 16) 4 0 0).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6C, 0xC0]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklqdq_xmm_xmm_effect_step (place___qsort_r.pc code 16) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklqdq_xmm_xmm_effect_exact (place___qsort_r.pc code 16) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 17) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 17) (leaR64Effect (π.pc code 17) 2 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (leaR64Effect (π.pc code 17) 2 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b1_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (2, 2), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 17)
      [0x48, 0x8D, 0x54, 0x24, 0x50] (o_b1_5 place___qsort_r)
      rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 18) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 17) (fun s => s.RIP = (place___qsort_r.pc code 17)) (leaR64Effect (place___qsort_r.pc code 17) 2 (.sib 4 none 0 (.d8 0x50)))
      [.gpr 4] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place___qsort_r.pc code 17) 2 (.sib 4 none 0 (.d8 0x50))).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x54, 0x24, 0x50]) f5
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___qsort_r.pc code 17) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___qsort_r.pc code 17) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 18) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 8 14) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 8 14) (Reg.operands [.gpr 14] [])) #v[59]
    (.nil))

theorem instr_b1_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 18)
      [0x4D, 0x89, 0xF0] (o_b1_6 place___qsort_r)
      rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 19) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 18) (fun s => s.RIP = (place___qsort_r.pc code 18)) (movR64R64Effect (place___qsort_r.pc code 18) 8 14)
      [.gpr 14] [] [.reg 8, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 18) 8 14).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x89, 0xF0]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 18) 0x4d 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 18) 0x4d 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 19) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 5 (.sib 7 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7, .gpr 0] []) (.reg (.gpr 5))) #v[7, 61]
    (.letOp (n := 70) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 5 (.sib 7 (some 0) 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 61]
    (.nil))

theorem instr_b1_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 61), (2, 65), (4, 4), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 19)
      [0x48, 0x8D, 0x2C, 0x07] (o_b1_7 place___qsort_r)
      rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 20) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 19) (fun s => s.RIP = (place___qsort_r.pc code 19)) (leaR64Effect (place___qsort_r.pc code 19) 5 (.sib 7 (some 0) 0 .none))
      [.gpr 7, .gpr 0] [] [.reg 5, .rip] :=
    ((leaR64Effect_footprint (place___qsort_r.pc code 19) 5 (.sib 7 (some 0) 0 .none)).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x2C, 0x07]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___qsort_r.pc code 19) 0x48 (by kernel_decide) 5 (.sib 7 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___qsort_r.pc code 19) 0x48 (by kernel_decide) 5 (.sib 7 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 20) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 20) (ForAllInputs (DataAlignedStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 20) 5 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[63, 4]
    (.nil)

theorem instr_b1_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 20)
      [0x0F, 0x29, 0x44, 0x24, 0x40] (o_b1_8 place___qsort_r)
      rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 21) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 20) (ForAllInputs (DataAlignedStorePre (place___qsort_r.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place___qsort_r.pc code 20) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (place___qsort_r.pc code 20) 5 0 (.sib 4 none 0 (.d8 0x40)))
      [.xmm 0, .gpr 4] [] [.rip] :=
    ((movapsM128XmmEffect_footprint (place___qsort_r.pc code 20) 5 0 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataAlignedStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x29, 0x44, 0x24, 0x40]) f8
    (fun tsc pf => (StepEffectAt.of_sseAlignedStore (fun _ => (movaps_m128_xmm_effect_step_data (place___qsort_r.pc code 20) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseAlignedStore (fun _ => (movaps_m128_xmm_effect_exact_data (place___qsort_r.pc code 20) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 21) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b1_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 73) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 0 14) (Reg.operands [.gpr 14] [])) #v[59]
    (.nil))

theorem instr_b1_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 61), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 21)
      [0x4C, 0x89, 0xF0] (o_b1_9 place___qsort_r)
      rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 22) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 21) (fun s => s.RIP = (place___qsort_r.pc code 21)) (movR64R64Effect (place___qsort_r.pc code 21) 0 14)
      [.gpr 14] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 21) 0 14).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xF0]) f9
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 21) 0x4c 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 21) 0x4c 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 22) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 75 :=
  .letOp (n := 74) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (fun _ => nopEffect (π.pc code 22) 11) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b1_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 22)
      [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b1_10 place___qsort_r)
      rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 23) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 22) (fun s => s.RIP = (place___qsort_r.pc code 22)) (fun _ => nopEffect (place___qsort_r.pc code 22) 11)
      [] [] [.rip] :=
    ((nopEffect_footprint (place___qsort_r.pc code 22) 11).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place___qsort_r.pc code 22) [0x66, 0x66, 0x2E] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place___qsort_r.pc code 22) [0x66, 0x66, 0x2E] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 74) (InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 23) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (fun _ => nopEffect (π.pc code 23) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 23)
      [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00] (t_b1 place___qsort_r) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 23) (fun s => s.RIP = (place___qsort_r.pc code 23)) (fun _ => nopEffect (place___qsort_r.pc code 23) 7)
      [] [] [.rip] :=
    ((nopEffect_footprint (place___qsort_r.pc code 23) 7).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00]) f11
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place___qsort_r.pc code 23) [] (by kernel_decide) (by kernel_decide) (.base 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place___qsort_r.pc code 23) [] (by kernel_decide) (by kernel_decide) (.base 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 75) (InstrLastInside.exec (n := 75) (ρ' := rmap%[(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___qsort_r.pc code 24)) f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 76) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 24) (movR64R64Effect (π.pc code 24) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64R64Effect (π.pc code 24) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place___qsort_r.pc code 24)
      [0x48, 0x89, 0xC1] (o_b2_0 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 25) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 24) (fun s => s.RIP = (place___qsort_r.pc code 24)) (movR64R64Effect (place___qsort_r.pc code 24) 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 24) 1 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC1]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 24) 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 24) 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 25) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 25) (leaR64Effect (π.pc code 25) 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14, .gpr 0] []) (.reg (.gpr 0))) #v[14, 0]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (leaR64Effect (π.pc code 25) 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 25)
      [0x49, 0x8D, 0x04, 0x06] (o_b2_1 place___qsort_r)
      rmap%[(0, 57), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 26) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 25) (fun s => s.RIP = (place___qsort_r.pc code 25)) (leaR64Effect (place___qsort_r.pc code 25) 0 (.sib 14 (some 0) 0 .none))
      [.gpr 14, .gpr 0] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place___qsort_r.pc code 25) 0 (.sib 14 (some 0) 0 .none)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x04, 0x06]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___qsort_r.pc code 25) 0x49 (by kernel_decide) 0 (.sib 14 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___qsort_r.pc code 25) 0x49 (by kernel_decide) 0 (.sib 14 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 26) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b2_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 26)
      [0x48, 0x83, 0xC2, 0x08] (o_b2_2 place___qsort_r)
      rmap%[(0, 57), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 27) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 26) (fun s => s.RIP = (place___qsort_r.pc code 26)) (addR64Imm8Effect (place___qsort_r.pc code 26) 2 0x8)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___qsort_r.pc code 26) 2 0x8).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC2, 0x08]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___qsort_r.pc code 26) 0x48 0xc2 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___qsort_r.pc code 26) 0x48 0xc2 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 27) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 27) (addR64R64Effect (π.pc code 27) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[57, 8]
    (.letOp (n := 62) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64R64Effect (π.pc code 27) 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[57, 8]
    (.nil))

theorem instr_b2_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 27)
      [0x4C, 0x01, 0xC0] (o_b2_3 place___qsort_r)
      rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 28) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 27) (fun s => s.RIP = (place___qsort_r.pc code 27)) (addR64R64Effect (place___qsort_r.pc code 27) 0 8)
      [.gpr 0, .gpr 8] [] [.reg 0, .flags, .rip] :=
    ((addR64R64Effect_footprint (place___qsort_r.pc code 27) 0 8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xC0]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place___qsort_r.pc code 27) 0x4c 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place___qsort_r.pc code 27) 0x4c 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 28) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 8 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b2_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 28)
      [0x49, 0x89, 0xC8] (o_b2_4 place___qsort_r)
      rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 29) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 28) (fun s => s.RIP = (place___qsort_r.pc code 28)) (movR64R64Effect (place___qsort_r.pc code 28) 8 1)
      [.gpr 1] [] [.reg 8, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 28) 8 1).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC8]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 28) 0x49 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 28) 0x49 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 29) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 29) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[61, 59]
    (.nil)

theorem instr_b2_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 29)
      [0x48, 0x89, 0x42, 0xF8] (o_b2_5 place___qsort_r)
      rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 30) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 29) (ForAllInputs (DataStorePre (place___qsort_r.pc code 29) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((place___qsort_r.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___qsort_r.pc code 29) 0 (.base 2 (.d8 0xf8)))
      [.gpr 0, .gpr 2] [] [.rip] :=
    ((movM64R64Effect_footprint (place___qsort_r.pc code 29) 0 (.base 2 (.d8 0xf8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x42, 0xF8]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___qsort_r.pc code 29) 0x48 (by kernel_decide) 0 (.base 2 (.d8 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___qsort_r.pc code 29) 0x48 (by kernel_decide) 0 (.base 2 (.d8 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 30) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 30) (cmpR64R64Effect (π.pc code 30) 0 6) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 6] []) (.flag .CF)) #v[61, 6]
    (.letOp (n := 67) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (cmpR64R64Effect (π.pc code 30) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[61, 6]
    (.nil))

theorem instr_b2_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 30)
      [0x48, 0x39, 0xF0] (o_b2_6 place___qsort_r)
      rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 31) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 30) (fun s => s.RIP = (place___qsort_r.pc code 30)) (cmpR64R64Effect (place___qsort_r.pc code 30) 0 6)
      [.gpr 0, .gpr 6] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___qsort_r.pc code 30) 0 6).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xF0]) f6
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___qsort_r.pc code 30) 0x48 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___qsort_r.pc code 30) 0x48 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f6 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 31) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .letOp (n := 68) (.pure (condOp 2)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 2, RegMap.args [(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 3, RegMap.args [(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 31)
      [0x72, 0xE6] (t_b2 place___qsort_r) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x72, 0xE6])
    (fun _ => (jcc_rel8_effect_step (place___qsort_r.pc code 31) 2 0xe6))
    (fun _ => (jcc_rel8_effect_exact (place___qsort_r.pc code 31) 2 0xe6))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 68) r7 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 2) (fall := place___qsort_r.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 32) (leaR64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (leaR64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place___qsort_r.pc code 32)
      [0x48, 0x8D, 0x44, 0x24, 0x30] (o_b3_0 place___qsort_r)
      rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 33) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 32) (fun s => s.RIP = (place___qsort_r.pc code 32)) (leaR64Effect (place___qsort_r.pc code 32) 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place___qsort_r.pc code 32) 0 (.sib 4 none 0 (.d8 0x30))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x44, 0x24, 0x30]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___qsort_r.pc code 32) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___qsort_r.pc code 32) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 33) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 33) (xorR32R32Effect (π.pc code 33) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (xorR32R32Effect (π.pc code 33) 3 13 13) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 33)
      [0x45, 0x31, 0xED] (o_b3_1 place___qsort_r)
      rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 34) := by
  have f1 := (spec_4531ED (place___qsort_r.pc code 33)).facts
  have r1 := (spec_4531ED (place___qsort_r.pc code 33)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 34) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 34) (movR32Imm32Effect (π.pc code 34) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32Imm32Effect (π.pc code 34) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 34)
      [0xBB, 0x01, 0x00, 0x00, 0x00] (o_b3_2 place___qsort_r)
      rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 35) := by
  have f2 := (spec_BB01000000 (place___qsort_r.pc code 34)).facts
  have r2 := (spec_BB01000000 (place___qsort_r.pc code 34)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 35) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 35)
      [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b3_3 place___qsort_r)
      rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 36) := by
  have f3 := (spec_41BA01000000 (place___qsort_r.pc code 35)).facts
  have r3 := (spec_41BA01000000 (place___qsort_r.pc code 35)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 36) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 36) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 36) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b3_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 36)
      [0x48, 0x89, 0x44, 0x24, 0x18] (o_b3_4 place___qsort_r)
      rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 37) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 36) (ForAllInputs (DataStorePre (place___qsort_r.pc code 36) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place___qsort_r.pc code 36) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place___qsort_r.pc code 36) 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place___qsort_r.pc code 36) 0 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x18]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___qsort_r.pc code 36) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___qsort_r.pc code 36) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 37) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 37) (leaR64Effect (π.pc code 37) 15 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (leaR64Effect (π.pc code 37) 15 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b3_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 37)
      [0x4C, 0x8D, 0x7C, 0x24, 0x40] (o_b3_5 place___qsort_r)
      rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 38) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 37) (fun s => s.RIP = (place___qsort_r.pc code 37)) (leaR64Effect (place___qsort_r.pc code 37) 15 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 15, .rip] :=
    ((leaR64Effect_footprint (place___qsort_r.pc code 37) 15 (.sib 4 none 0 (.d8 0x40))).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x7C, 0x24, 0x40]) f5
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___qsort_r.pc code 37) 0x4c (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___qsort_r.pc code 37) 0x4c (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f5 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 38) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .terminate (.br ⟨.local 9, RegMap.args [(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩)

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 38)
      [0xEB, 0x68] (t_b3 place___qsort_r) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x68])
    (fun hl => (jmp_rel8_effect_step_data (place___qsort_r.pc code 38) 0x68 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___qsort_r.pc code 38) 0x68 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 66) r6 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___qsort_r.blockAddr code 9) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 39) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place___qsort_r.pc code 39)
      [0x48, 0x8B, 0x4C, 0x24, 0x10] (o_b4_0 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 40) := by
  have f0 := (spec_488B4C2410 (place___qsort_r.pc code 39)).facts
  have r0 := (spec_488B4C2410 (place___qsort_r.pc code 39)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 40) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 40) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 40) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 40)
      [0x48, 0x8B, 0x54, 0x24, 0x08] (o_b4_1 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 41) := by
  have f1 := (spec_488B542408 (place___qsort_r.pc code 40)).facts
  have r1 := (spec_488B542408 (place___qsort_r.pc code 40)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 41) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 41) (movR32R32Effect (π.pc code 41) 3 8 10) (EffectPart.reads (.reg (.gpr 8)) [.gpr 10] []) (.reg (.gpr 8))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32R32Effect (π.pc code 41) 3 8 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 41)
      [0x45, 0x89, 0xD0] (o_b4_2 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 42) := by
  have f2 := (spec_4589D0 (place___qsort_r.pc code 41)).facts
  have r2 := (spec_4589D0 (place___qsort_r.pc code 41)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 42) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 9 15) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15] []) (.reg (.gpr 9))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 9 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b4_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 42)
      [0x4D, 0x89, 0xF9] (o_b4_3 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 43) := by
  have f3 := (spec_4D89F9 (place___qsort_r.pc code 42)).facts
  have r3 := (spec_4D89F9 (place___qsort_r.pc code 42)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 43) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 43) (movR64R64Effect (π.pc code 43) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 64) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR64R64Effect (π.pc code 43) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b4_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 43)
      [0x4C, 0x89, 0xF6] (o_b4_4 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 44) := by
  have f4 := (spec_4C89F6 (place___qsort_r.pc code 43)).facts
  have r4 := (spec_4C89F6 (place___qsort_r.pc code 43)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 44) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 44) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 44) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.nil)

theorem instr_b4_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 44)
      [0x44, 0x89, 0x54, 0x24, 0x2C] (o_b4_5 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 45) := by
  have f5 := (spec_448954242C (place___qsort_r.pc code 44)).facts
  have r5 := (spec_448954242C (place___qsort_r.pc code 44)).run cm blockCode
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 45) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 45) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.nil)

theorem instr_b4_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 45)
      [0x48, 0x89, 0x7C, 0x24, 0x20] (o_b4_6 place___qsort_r)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 46) := by
  have f6 := (spec_48897C2420 (place___qsort_r.pc code 45)).facts
  have r6 := (spec_48897C2420 (place___qsort_r.pc code 45)).run cm blockCode
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 46) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "sift")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "sift")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "sift", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 67), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 46)
      [0xE8, 0x54, 0xFC, 0xFF, 0xFF] (t_b4 place___qsort_r) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 46) (ForAllInputs (DataPushPre (place___qsort_r.pc code 46))) (callEffect (fun _ => (place___qsort_r.sym "sift")) (place___qsort_r.pc code 47))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___qsort_r.pc code 46) (place___qsort_r.sym "sift") (place___qsort_r.pc code 47)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x54, 0xFC, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___qsort_r.pc code 46) 0xfffffc54 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___qsort_r.pc code 46) 0xfffffc54 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 67), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.sym "sift") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 69) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 47) (movR32M32Effect (π.pc code 47) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 47) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 47) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place___qsort_r.pc code 47)
      [0x44, 0x8B, 0x54, 0x24, 0x2C] (o_b5_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 48) := by
  have f0 := (spec_448B54242C (place___qsort_r.pc code 47)).facts
  have r0 := (spec_448B54242C (place___qsort_r.pc code 47)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 48) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 48) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 48) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 48)
      [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b5_1 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 57), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 49) := by
  have f1 := (spec_488B7C2420 (place___qsort_r.pc code 48)).facts
  have r1 := (spec_488B7C2420 (place___qsort_r.pc code 48)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 57), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 49) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 14, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 57), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 57), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 49)
      [0xE9, 0xA1, 0x00, 0x00, 0x00] (t_b5 place___qsort_r) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xA1, 0x00, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___qsort_r.pc code 49) 0xa1 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___qsort_r.pc code 49) 0xa1 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___qsort_r.blockAddr code 14) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 57) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (EffectPart.reads (.flag .OF) [.gpr 12] []) (.flag .OF)) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place___qsort_r.pc code 50)
      [0x41, 0x83, 0xFC, 0x3F] (o_b6_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 51) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 50) (fun s => s.RIP = (place___qsort_r.pc code 50)) (cmpR32Imm8Effect (place___qsort_r.pc code 50) 4 12 0x3f)
      [.gpr 12] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___qsort_r.pc code 50) 4 12 0x3f).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFC, 0x3F]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place___qsort_r.pc code 50) 0x41 0xfc 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place___qsort_r.pc code 50) 0x41 0xfc 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 51) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 51)
      [0x0F, 0x8F, 0xFE, 0x00, 0x00, 0x00] (t_b6 place___qsort_r) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xFE, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 51) 15 0xfe))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 51) 15 0xfe))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 18) (fall := place___qsort_r.blockAddr code 7) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 1 0x40) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 1 0x40) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place___qsort_r.pc code 52)
      [0xB9, 0x40, 0x00, 0x00, 0x00] (o_b7_0 place___qsort_r)
      rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 53) := by
  have f0 := (spec_B940000000 (place___qsort_r.pc code 52)).facts
  have r0 := (spec_B940000000 (place___qsort_r.pc code 52)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 53) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b7_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 53)
      [0x48, 0x89, 0xDA] (o_b7_1 place___qsort_r)
      rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 54) := by
  have f1 := (spec_4889DA (place___qsort_r.pc code 53)).facts
  have r1 := (spec_4889DA (place___qsort_r.pc code 53)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 54) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b7_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 54)
      [0x4C, 0x89, 0xE8] (o_b7_2 place___qsort_r)
      rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 55) := by
  have f2 := (spec_4C89E8 (place___qsort_r.pc code 54)).facts
  have r2 := (spec_4C89E8 (place___qsort_r.pc code 54)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 55) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 55) (movR32Imm32Effect (π.pc code 55) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR32Imm32Effect (π.pc code 55) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b7_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 55)
      [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b7_3 place___qsort_r)
      rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 56) := by
  have f3 := (spec_41BA01000000 (place___qsort_r.pc code 55)).facts
  have r3 := (spec_41BA01000000 (place___qsort_r.pc code 55)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 56) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 56) (subR32R32Effect (π.pc code 56) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 12] []) (.reg (.gpr 1))) #v[55, 12]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (subR32R32Effect (π.pc code 56) 3 1 12) (Reg.operands [.gpr 1, .gpr 12] [])) #v[55, 12]
    (.nil))

theorem instr_b7_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 56)
      [0x44, 0x29, 0xE1] (o_b7_4 place___qsort_r)
      rmap%[(0, 59), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 57) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 56) (fun s => s.RIP = (place___qsort_r.pc code 56)) (subR32R32Effect (place___qsort_r.pc code 56) 3 1 12)
      [.gpr 1, .gpr 12] [] [.reg 1, .flags, .rip] :=
    ((subR32R32Effect_footprint (place___qsort_r.pc code 56) 3 1 12).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x29, 0xE1]) f4
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step (place___qsort_r.pc code 56) 0x44 0xe1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact (place___qsort_r.pc code 56) 0x44 0xe1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 59), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 57) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 57) (shrR64ClEffect (π.pc code 57) 3 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57, 63]
    (.letOp (n := 66) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (shrR64ClEffect (π.pc code 57) 3 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 63]
    (.nil))

theorem instr_b7_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 59), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 57)
      [0x48, 0xD3, 0xEA] (o_b7_5 place___qsort_r)
      rmap%[(0, 59), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 58) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 57) (fun s => s.RIP = (place___qsort_r.pc code 57)) (shrR64ClEffect (place___qsort_r.pc code 57) 3 2)
      [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR64ClEffect_footprint (place___qsort_r.pc code 57) 3 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xD3, 0xEA]) f5
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_cl_effect_step (place___qsort_r.pc code 57) 0x48 0xea (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_cl_effect_exact (place___qsort_r.pc code 57) 0x48 0xea (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 59), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 58) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 68) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b7_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 59), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 58)
      [0x44, 0x89, 0xE1] (o_b7_6 place___qsort_r)
      rmap%[(0, 59), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 59) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 58) (fun s => s.RIP = (place___qsort_r.pc code 58)) (movR32R32Effect (place___qsort_r.pc code 58) 3 1 12)
      [.gpr 12] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place___qsort_r.pc code 58) 3 1 12).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xE1]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___qsort_r.pc code 58) 0x44 0xe1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___qsort_r.pc code 58) 0x44 0xe1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 59), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 59) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 59) (shlR64ClEffect (π.pc code 59) 3 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59, 67]
    (.letOp (n := 70) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (shlR64ClEffect (π.pc code 59) 3 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 67]
    (.nil))

theorem instr_b7_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 59), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 59)
      [0x48, 0xD3, 0xE0] (o_b7_7 place___qsort_r)
      rmap%[(0, 69), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 60) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 59) (fun s => s.RIP = (place___qsort_r.pc code 59)) (shlR64ClEffect (place___qsort_r.pc code 59) 3 0)
      [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((shlR64ClEffect_footprint (place___qsort_r.pc code 59) 3 0).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xD3, 0xE0]) f7
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_cl_effect_step (place___qsort_r.pc code 59) 0x48 0xe0 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_cl_effect_exact (place___qsort_r.pc code 59) 0x48 0xe0 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 69), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 60) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 60) (shlR64ClEffect (π.pc code 60) 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3, 67]
    (.letOp (n := 72) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (shlR64ClEffect (π.pc code 60) 3 3) (Reg.operands [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3, 67]
    (.nil))

theorem instr_b7_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 69), (1, 67), (2, 65), (3, 3), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 60)
      [0x48, 0xD3, 0xE3] (o_b7_8 place___qsort_r)
      rmap%[(0, 69), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 61) := by
  have f8 := (spec_48D3E3 (place___qsort_r.pc code 60)).facts
  have r8 := (spec_48D3E3 (place___qsort_r.pc code 60)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 69), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 61) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 61) (orR64R64Effect (π.pc code 61) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[69, 65]
    (.letOp (n := 74) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (orR64R64Effect (π.pc code 61) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[69, 65]
    (.nil))

theorem instr_b7_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 69), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 61)
      [0x48, 0x09, 0xD0] (o_b7_9 place___qsort_r)
      rmap%[(0, 73), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 62) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 61) (fun s => s.RIP = (place___qsort_r.pc code 61)) (orR64R64Effect (place___qsort_r.pc code 61) 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((orR64R64Effect_footprint (place___qsort_r.pc code 61) 0 2).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x09, 0xD0]) f9
    (fun tsc pf => (StepEffectAt.of_model (or_r64_r64_effect_step (place___qsort_r.pc code 61) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r64_r64_effect_exact (place___qsort_r.pc code 61) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 62) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 62) (orR64Imm8Effect (π.pc code 62) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (orR64Imm8Effect (π.pc code 62) 3 0x1) (Reg.operands [.gpr 3] [])) #v[71]
    (.nil))

theorem instr_b7_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 73), (1, 67), (2, 65), (3, 71), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 62)
      [0x48, 0x83, 0xCB, 0x01] (o_b7_10 place___qsort_r)
      rmap%[(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 63) := by
  have f10 := (spec_4883CB01 (place___qsort_r.pc code 62)).facts
  have r10 := (spec_4883CB01 (place___qsort_r.pc code 62)).run cm blockCode
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 63) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.out (π.pc code 63) (movR64R64Effect (π.pc code 63) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR64R64Effect (π.pc code 63) 13 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 77), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 63)
      [0x49, 0x89, 0xC5] (t_b7 place___qsort_r) := by
  have f11 := (spec_4989C5 (place___qsort_r.pc code 63)).facts
  have r11 := (spec_4989C5 (place___qsort_r.pc code 63)).run cm blockCode
  refine InstrLast.ofInside (n := 77) (InstrLastInside.out (n := 77) f11 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 78) (ρ' := rmap%[(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 77), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___qsort_r.pc code 64)) f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 79) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 64) (addR64R64Effect (π.pc code 64) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (addR64R64Effect (π.pc code 64) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) (entryMap (live 8)) (place___qsort_r.pc code 64)
      [0x4C, 0x01, 0xF7] (t_b8 place___qsort_r) := by
  have f0 := (spec_4C01F7 (place___qsort_r.pc code 64)).facts
  have r0 := (spec_4C01F7 (place___qsort_r.pc code 64)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___qsort_r.pc code 65)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 65) (cmpR64R64Effect (π.pc code 65) 7 5) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 5] []) (.flag .CF)) #v[7, 5]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpR64R64Effect (π.pc code 65) 7 5) (Reg.operands [.gpr 7, .gpr 5] [])) #v[7, 5]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place___qsort_r.pc code 65)
      [0x48, 0x39, 0xEF] (o_b9_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 66) := by
  have f0 := (spec_4839EF (place___qsort_r.pc code 65)).facts
  have r0 := (spec_4839EF (place___qsort_r.pc code 65)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 66) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 19, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 66)
      [0x0F, 0x83, 0xE9, 0x00, 0x00, 0x00] (t_b9 place___qsort_r) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x83, 0xE9, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 66) 3 0xe9))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 66) 3 0xe9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 19) (fall := place___qsort_r.blockAddr code 10) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 67) (movR64R64Effect (π.pc code 67) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movR64R64Effect (π.pc code 67) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place___qsort_r.pc code 67)
      [0x48, 0x89, 0xDA] (o_b10_0 place___qsort_r)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 68) := by
  have f0 := (spec_4889DA (place___qsort_r.pc code 67)).facts
  have r0 := (spec_4889DA (place___qsort_r.pc code 67)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 68) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 68) (notR64Effect (π.pc code 68) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (notR64Effect (π.pc code 68) 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b10_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 68)
      [0x48, 0xF7, 0xD2] (o_b10_1 place___qsort_r)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 69) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 68) (fun s => s.RIP = (place___qsort_r.pc code 68)) (notR64Effect (place___qsort_r.pc code 68) 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((notR64Effect_footprint (place___qsort_r.pc code 68) 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xF7, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (not_r64_effect_step (place___qsort_r.pc code 68) 0x48 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (not_r64_effect_exact (place___qsort_r.pc code 68) 0x48 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 69) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 69) (andR32Imm8Effect (π.pc code 69) 3 2 0x3) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (andR32Imm8Effect (π.pc code 69) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b10_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 69)
      [0x83, 0xE2, 0x03] (o_b10_2 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 70) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 69) (fun s => s.RIP = (place___qsort_r.pc code 69)) (andR32Imm8Effect (place___qsort_r.pc code 69) 3 2 0x3)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place___qsort_r.pc code 69) 3 2 0x3).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE2, 0x03]) f2
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place___qsort_r.pc code 69) 0xe2 0x3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place___qsort_r.pc code 69) 0xe2 0x3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 70) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b10 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 16, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 70)
      [0x74, 0x75] (t_b10 place___qsort_r) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x75])
    (fun _ => (jcc_rel8_effect_step (place___qsort_r.pc code 70) 4 0x75))
    (fun _ => (jcc_rel8_effect_exact (place___qsort_r.pc code 70) 4 0x75))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 16) (fall := place___qsort_r.blockAddr code 11) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 71) (leaR32Effect (π.pc code 71) 4 12 (.base 10 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 10] []) (.reg (.gpr 12))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (leaR32Effect (π.pc code 71) 4 12 (.base 10 (.d8 0xff))) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place___qsort_r.pc code 71)
      [0x45, 0x8D, 0x62, 0xFF] (o_b11_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 72) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 71) (fun s => s.RIP = (place___qsort_r.pc code 71)) (leaR32Effect (place___qsort_r.pc code 71) 4 12 (.base 10 (.d8 0xff)))
      [.gpr 10] [] [.reg 12, .rip] :=
    ((leaR32Effect_footprint (place___qsort_r.pc code 71) 4 12 (.base 10 (.d8 0xff))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x62, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___qsort_r.pc code 71) 0x45 (by kernel_decide) 4 (.base 10 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___qsort_r.pc code 71) 0x45 (by kernel_decide) 4 (.base 10 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 72) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 72) (movR64R64Effect (π.pc code 72) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR64R64Effect (π.pc code 72) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b11_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 72)
      [0x48, 0x89, 0xEA] (o_b11_1 place___qsort_r)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 73) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 72) (fun s => s.RIP = (place___qsort_r.pc code 72)) (movR64R64Effect (place___qsort_r.pc code 72) 2 5)
      [.gpr 5] [] [.reg 2, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 72) 2 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xEA]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 72) 0x48 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 72) 0x48 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 73) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 73) (movsxdR64R32Effect (π.pc code 73) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movsxdR64R32Effect (π.pc code 73) 3 1 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.nil))

theorem instr_b11_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 73)
      [0x49, 0x63, 0xCC] (o_b11_2 place___qsort_r)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 74) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 73) (fun s => s.RIP = (place___qsort_r.pc code 73)) (movsxdR64R32Effect (place___qsort_r.pc code 73) 3 1 12)
      [.gpr 12] [] [.reg 1, .rip] :=
    ((movsxdR64R32Effect_footprint (place___qsort_r.pc code 73) 3 1 12).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xCC]) f2
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place___qsort_r.pc code 73) 0x49 (by kernel_decide) 0xcc (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place___qsort_r.pc code 73) 0x49 (by kernel_decide) 0xcc (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 74) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 74) (subR64R64Effect (π.pc code 74) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[57, 7]
    (.letOp (n := 62) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (subR64R64Effect (π.pc code 74) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[57, 7]
    (.nil))

theorem instr_b11_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 74)
      [0x48, 0x29, 0xFA] (o_b11_3 place___qsort_r)
      rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 75) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 74) (fun s => s.RIP = (place___qsort_r.pc code 74)) (subR64R64Effect (place___qsort_r.pc code 74) 2 7)
      [.gpr 2, .gpr 7] [] [.reg 2, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___qsort_r.pc code 74) 2 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x29, 0xFA]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___qsort_r.pc code 74) 0x48 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___qsort_r.pc code 74) 0x48 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 75) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 75) (cmpMREffect (π.pc code 75) 5 64 2 (.sib 4 (some 1) 3 (.d8 0x40))) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 4, .gpr 1] []) (.flag .CF)) #v[61, 4, 59]
    (.letOp (n := 64) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 4 (some 1) 3 (.d8 0x40)) s ((π.pc code 75) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 75) 5 64 2 (.sib 4 (some 1) 3 (.d8 0x40))) (Reg.operands [.gpr 2, .gpr 4, .gpr 1] [])) #v[61, 4, 59]
    (.nil))

theorem instr_b11_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 75)
      [0x48, 0x39, 0x54, 0xCC, 0x40] (o_b11_4 place___qsort_r)
      rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 76) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 75) (ForAllInputs (DataLoadPre (place___qsort_r.pc code 75) (fun s => AddrMode.addr (.sib 4 (some 1) 3 (.d8 0x40)) s ((place___qsort_r.pc code 75) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (place___qsort_r.pc code 75) 5 64 2 (.sib 4 (some 1) 3 (.d8 0x40)))
      [.gpr 2, .gpr 4, .gpr 1] [] [.flags, .rip] :=
    ((cmpMREffect64_footprint (place___qsort_r.pc code 75) 5 2 (.sib 4 (some 1) 3 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0x54, 0xCC, 0x40]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_r64_effect_step_data (place___qsort_r.pc code 75) 0x48 (by kernel_decide) 2 (.sib 4 (some 1) 3 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_r64_effect_exact_data (place___qsort_r.pc code 75) 0x48 (by kernel_decide) 2 (.sib 4 (some 1) 3 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 76) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 2)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 76)
      [0x0F, 0x82, 0x6C, 0xFF, 0xFF, 0xFF] (t_b11 place___qsort_r) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x82, 0x6C, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 76) 2 0xffffff6c))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 76) 2 0xffffff6c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 4) (fall := place___qsort_r.blockAddr code 12) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 77) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 77) 3 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.nil)

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place___qsort_r.pc code 77)
      [0x48, 0x89, 0x5C, 0x24, 0x30] (o_b12_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 78) := by
  have f0 := (spec_48895C2430 (place___qsort_r.pc code 77)).facts
  have r0 := (spec_48895C2430 (place___qsort_r.pc code 77)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 78) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 78) (movR32R32Effect (π.pc code 78) 3 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10] []) (.reg (.gpr 9))) #v[10]
    (.letOp (n := 57) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (movR32R32Effect (π.pc code 78) 3 9 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b12_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 78)
      [0x45, 0x89, 0xD1] (o_b12_1 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 79) := by
  have f1 := (spec_4589D1 (place___qsort_r.pc code 78)).facts
  have r1 := (spec_4589D1 (place___qsort_r.pc code 78)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 79) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b12_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 79)
      [0x4C, 0x89, 0xF6] (o_b12_2 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 80) := by
  have f2 := (spec_4C89F6 (place___qsort_r.pc code 79)).facts
  have r2 := (spec_4C89F6 (place___qsort_r.pc code 79)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 80) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.__qsort_r
