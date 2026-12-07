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

private theorem spec_4C896C2438 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0x6C, 0x24, 0x38] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (p + BitVec.ofNat 64 5)) 8)) (movM64R64Effect p 13 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 13, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x6C, 0x24, 0x38]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x4c (by kernel_decide) 5 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x4c (by kernel_decide) 5 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 13 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4157 (p : BitVec 64) :
    EngineSpec p [0x41, 0x57] (ForAllInputs (DataPushPre p)) (pushR64Effect p 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x57]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data p 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data p 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pushR64Effect_footprint p 2 15).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))

private theorem spec_6A00 (p : BitVec 64) :
    EngineSpec p [0x6A, 0x00] (ForAllInputs (DataPushPre p)) (pushImm8Effect p 2 0x0)
      [.gpr 4] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x6A, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_imm8_effect_step_data p 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_imm8_effect_exact_data p 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pushImm8Effect_footprint p 2 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))

private theorem spec_4C8B442428 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x8B, 0x44, 0x24, 0x28] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 8 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 4] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x44, 0x24, 0x28]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 8 (.sib 4 none 0 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B4C2420 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x4C, 0x24, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 1 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4C, 0x24, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 1 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B542418 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x54, 0x24, 0x18] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 2 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x54, 0x24, 0x18]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 2 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448954243C (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x54, 0x24, 0x3C] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s (p + BitVec.ofNat 64 5)) 4)) (movM32R32Effect p 10 (.sib 4 none 0 (.d8 0x3c)))
      [.gpr 10, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x54, 0x24, 0x3C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x3c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x3c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 10 (.sib 4 none 0 (.d8 0x3c))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_48897C2430 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x7C, 0x24, 0x30] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s (p + BitVec.ofNat 64 5)) 8)) (movM64R64Effect p 7 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 7, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x7C, 0x24, 0x30]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 7 (.sib 4 none 0 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_488B7C2420 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x7C, 0x24, 0x20] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 7 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x7C, 0x24, 0x20]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B54242C (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x54, 0x24, 0x2C] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s (p + BitVec.ofNat 64 5)) 4)) (movR32M32Effect p 10 (.sib 4 none 0 (.d8 0x2c)))
      [.gpr 4] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x54, 0x24, 0x2C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 10 (.sib 4 none 0 (.d8 0x2c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4183FA01 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xFA, 0x01] (fun s => s.RIP = p) (cmpR32Imm8Effect p 4 10 0x1)
      [.gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFA, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step p 0x41 0xfa 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact p 0x41 0xfa 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 4 10 0x1).facts pre_rip)

private theorem spec_4C01F7 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x01, 0xF7] (fun s => s.RIP = p) (addR64R64Effect p 7 14)
      [.gpr 7, .gpr 14] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xF7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 7 14).facts pre_rip)

private theorem spec_488D5C1B01 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x5C, 0x1B, 0x01] (fun s => s.RIP = p) (leaR64Effect p 3 (.sib 3 (some 3) 0 (.d8 0x1)))
      [.gpr 3, .gpr 3] [] [.reg 3, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x5C, 0x1B, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 3 (.sib 3 (some 3) 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 3 (.sib 3 (some 3) 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 3 (.sib 3 (some 3) 0 (.d8 0x1))).facts pre_rip)

private theorem spec_4839EF (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xEF] (fun s => s.RIP = p) (cmpR64R64Effect p 7 5)
      [.gpr 7, .gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xEF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 7 5).facts pre_rip)

private theorem spec_488B542408 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x54, 0x24, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 2 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x54, 0x24, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 2 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B4C2410 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x4C, 0x24, 0x10] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 1 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4C, 0x24, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 1 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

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

private theorem spec_4C89EA (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xEA] (fun s => s.RIP = p) (movR64R64Effect p 2 13)
      [.gpr 13] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xEA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 2 13).facts pre_rip)

private theorem spec_4883CB01 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xCB, 0x01] (fun s => s.RIP = p) (orR64Imm8Effect p 3 0x1)
      [.gpr 3] [] [.reg 3, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xCB, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (or_r64_imm8_effect_step p 0x48 0xcb 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r64_imm8_effect_exact p 0x48 0xcb 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((orR64Imm8Effect_footprint p 3 0x1).facts pre_rip)

private theorem spec_41BA01000000 (p : BitVec 64) :
    EngineSpec p [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 6 10 0x1)
      [] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step p 0x41 0xba (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact p 0x41 0xba (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 6 10 0x1).facts pre_rip)

private theorem spec_48D3E3 (p : BitVec 64) :
    EngineSpec p [0x48, 0xD3, 0xE3] (fun s => s.RIP = p) (shlR64ClEffect p 3 3)
      [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xD3, 0xE3]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_cl_effect_step p 0x48 0xe3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_cl_effect_exact p 0x48 0xe3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shlR64ClEffect_footprint p 3 3).facts pre_rip)

private theorem spec_BB01000000 (p : BitVec 64) :
    EngineSpec p [0xBB, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 3 0x1)
      [] [] [.reg 3, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBB, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbb (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbb (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 3 0x1).facts pre_rip)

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

private theorem spec_4C89E7 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xE7] (fun s => s.RIP = p) (movR64R64Effect p 7 12)
      [.gpr 12] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xE7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 12).facts pre_rip)

private theorem spec_4889DA (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDA] (fun s => s.RIP = p) (movR64R64Effect p 2 3)
      [.gpr 3] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 2 3).facts pre_rip)

private theorem spec_4809D3 (p : BitVec 64) :
    EngineSpec p [0x48, 0x09, 0xD3] (fun s => s.RIP = p) (orR64R64Effect p 3 2)
      [.gpr 3, .gpr 2] [] [.reg 3, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x09, 0xD3]) ?f
    (fun tsc pf => (StepEffectAt.of_model (or_r64_r64_effect_step p 0x48 0xd3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r64_r64_effect_exact p 0x48 0xd3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((orR64R64Effect_footprint p 3 2).facts pre_rip)

noncomputable def o_b12_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 80) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 80) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.nil)

theorem instr_b12_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 80)
      [0x4C, 0x89, 0x6C, 0x24, 0x38] (o_b12_3 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 81) := by
  have f3 := (spec_4C896C2438 (place___qsort_r.pc code 80)).facts
  have r3 := (spec_4C896C2438 (place___qsort_r.pc code 80)).run cm blockCode
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 81) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 81) (pushR64Effect (π.pc code 81) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 62) (.exec (π.pc code 81) (ForAllInputs (DataPushPre (π.pc code 81))) (pushR64Effect (π.pc code 81) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b12_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 81)
      [0x41, 0x57] (o_b12_4 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 82) := by
  have f4 := (spec_4157 (place___qsort_r.pc code 81)).facts
  have r4 := (spec_4157 (place___qsort_r.pc code 81)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 82) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 82) (pushImm8Effect (π.pc code 82) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 82) (ForAllInputs (DataPushPre (π.pc code 82))) (pushImm8Effect (π.pc code 82) 2 0x0) (Reg.operands [.gpr 4] [])) #v[61]
    (.nil))

theorem instr_b12_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 82)
      [0x6A, 0x00] (o_b12_5 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 83) := by
  have f5 := (spec_6A00 (place___qsort_r.pc code 82)).facts
  have r5 := (spec_6A00 (place___qsort_r.pc code 82)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 83) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 83) (movR64M64Effect (π.pc code 83) 8 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 83) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 83) 8 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b12_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 83)
      [0x4C, 0x8B, 0x44, 0x24, 0x28] (o_b12_6 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 84) := by
  have f6 := (spec_4C8B442428 (place___qsort_r.pc code 83)).facts
  have r6 := (spec_4C8B442428 (place___qsort_r.pc code 83)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 84) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 84) (movR64M64Effect (π.pc code 84) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 84) (ForAllInputs (DataLoadPre (π.pc code 84) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 84) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 84) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b12_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 84)
      [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b12_7 place___qsort_r)
      rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 85) := by
  have f7 := (spec_488B4C2420 (place___qsort_r.pc code 84)).facts
  have r7 := (spec_488B4C2420 (place___qsort_r.pc code 84)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 85) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 85) (movR64M64Effect (π.pc code 85) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 85) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b12_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 85)
      [0x48, 0x8B, 0x54, 0x24, 0x18] (o_b12_8 place___qsort_r)
      rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 86) := by
  have f8 := (spec_488B542418 (place___qsort_r.pc code 85)).facts
  have r8 := (spec_488B542418 (place___qsort_r.pc code 85)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f8 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 86) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 86) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 86) 10 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 63]
    (.nil)

theorem instr_b12_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 86)
      [0x44, 0x89, 0x54, 0x24, 0x3C] (o_b12_9 place___qsort_r)
      rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 87) := by
  have f9 := (spec_448954243C (place___qsort_r.pc code 86)).facts
  have r9 := (spec_448954243C (place___qsort_r.pc code 86)).run cm blockCode
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 87) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 87) (ForAllInputs (DataStorePre (π.pc code 87) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 87) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 87) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 63]
    (.nil)

theorem instr_b12_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 87)
      [0x48, 0x89, 0x7C, 0x24, 0x30] (o_b12_10 place___qsort_r)
      rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 88) := by
  have f10 := (spec_48897C2430 (place___qsort_r.pc code 87)).facts
  have r10 := (spec_48897C2430 (place___qsort_r.pc code 87)).run cm blockCode
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 88) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b12 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 88) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 89)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 88) (ForAllInputs (DataPushPre (π.pc code 88))) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 89)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 89⟩) #v[]
    (.terminate (.call ⟨.fn "trinkle", RegMap.args [(0, 0), (1, 67), (2, 69), (3, 3), (4, 73), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 88)
      [0xE8, 0x8B, 0xFC, 0xFF, 0xFF] (t_b12 place___qsort_r) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 88) (ForAllInputs (DataPushPre (place___qsort_r.pc code 88))) (callEffect (fun _ => (place___qsort_r.sym "trinkle")) (place___qsort_r.pc code 89))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___qsort_r.pc code 88) (place___qsort_r.sym "trinkle") (place___qsort_r.pc code 89)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x8B, 0xFC, 0xFF, 0xFF]) f11
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___qsort_r.pc code 88) 0xfffffc8b (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___qsort_r.pc code 88) 0xfffffc8b (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f11 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 73), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.sym "trinkle") f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 75) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b13_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 89) (popR64Effect (π.pc code 89) 1 1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataPopPre (π.pc code 89))) (popR64Effect (π.pc code 89) 1 1) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b13_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 13)) (place___qsort_r.pc code 89)
      [0x59] (o_b13_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 55), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 90) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 89) (ForAllInputs (DataPopPre (place___qsort_r.pc code 89))) (popR64Effect (place___qsort_r.pc code 89) 1 1)
      [.gpr 4] [] [.reg 1, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___qsort_r.pc code 89) 1 1).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x59]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___qsort_r.pc code 89) 0x59 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___qsort_r.pc code 89) 0x59 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 55), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 90) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 90) (popR64Effect (π.pc code 90) 1 6) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 90) (ForAllInputs (DataPopPre (π.pc code 90))) (popR64Effect (π.pc code 90) 1 6) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil))

theorem instr_b13_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 55), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 90)
      [0x5E] (o_b13_1 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 91) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 90) (ForAllInputs (DataPopPre (place___qsort_r.pc code 90))) (popR64Effect (place___qsort_r.pc code 90) 1 6)
      [.gpr 4] [] [.reg 6, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___qsort_r.pc code 90) 1 6).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5E]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___qsort_r.pc code 90) 0x5e (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___qsort_r.pc code 90) 0x5e (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 91) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 91) (movR64M64Effect (π.pc code 91) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 91) (ForAllInputs (DataLoadPre (π.pc code 91) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 91) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 91) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[57]
    (.nil))

theorem instr_b13_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 91)
      [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b13_2 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 92) := by
  have f2 := (spec_488B7C2420 (place___qsort_r.pc code 91)).facts
  have r2 := (spec_488B7C2420 (place___qsort_r.pc code 91)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 92) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b13 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 92) (movR32M32Effect (π.pc code 92) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 92) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 92) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[57]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))

theorem last_b13 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 92)
      [0x44, 0x8B, 0x54, 0x24, 0x2C] (t_b13 place___qsort_r) := by
  have f3 := (spec_448B54242C (place___qsort_r.pc code 92)).facts
  have r3 := (spec_448B54242C (place___qsort_r.pc code 92)).run cm blockCode
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f3 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___qsort_r.pc code 93)) f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 63) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b14_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (cmpR32Imm8Effect (π.pc code 93) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b14_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 14)) (place___qsort_r.pc code 93)
      [0x41, 0x83, 0xFA, 0x01] (o_b14_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 94) := by
  have f0 := (spec_4183FA01 (place___qsort_r.pc code 93)).facts
  have r0 := (spec_4183FA01 (place___qsort_r.pc code 93)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 94) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b14 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b14 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 94)
      [0x0F, 0x85, 0x55, 0xFF, 0xFF, 0xFF] (t_b14 place___qsort_r) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x55, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 94) 5 0xffffff55))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 94) 5 0xffffff55))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 6) (fall := place___qsort_r.blockAddr code 15) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b15_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 95) (addR64R64Effect (π.pc code 95) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (addR64R64Effect (π.pc code 95) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.nil))

theorem instr_b15_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 15)) (place___qsort_r.pc code 95)
      [0x4C, 0x01, 0xF7] (o_b15_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 96) := by
  have f0 := (spec_4C01F7 (place___qsort_r.pc code 95)).facts
  have r0 := (spec_4C01F7 (place___qsort_r.pc code 95)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 96) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 96) (shldR64R64Effect (π.pc code 96) 5 13 3 1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13, 3]
    (.letOp (n := 58) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (shldR64R64Effect (π.pc code 96) 5 13 3 1) (Reg.operands [.gpr 13, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13, 3]
    (.nil))

theorem instr_b15_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 96)
      [0x49, 0x0F, 0xA4, 0xDD, 0x01] (o_b15_1 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 97) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 96) (fun s => s.RIP = (place___qsort_r.pc code 96)) (shldR64R64Effect (place___qsort_r.pc code 96) 5 13 3 1)
      [.gpr 13, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    ((shldR64R64Effect_footprint (place___qsort_r.pc code 96) 5 13 3 1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x0F, 0xA4, 0xDD, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (shld_r64_r64_imm8_effect_step (place___qsort_r.pc code 96) 0x49 (by kernel_decide) 0xdd (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shld_r64_r64_imm8_effect_exact (place___qsort_r.pc code 96) 0x49 (by kernel_decide) 0xdd (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 97) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 97) (xorR32R32Effect (π.pc code 97) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (xorR32R32Effect (π.pc code 97) 3 10 10) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b15_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 97)
      [0x45, 0x31, 0xD2] (o_b15_2 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 98) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 97) (fun s => s.RIP = (place___qsort_r.pc code 97)) (xorR32R32Effect (place___qsort_r.pc code 97) 3 10 10)
      [] [] [.reg 10, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___qsort_r.pc code 97) 3 10).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xD2]) f2
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place___qsort_r.pc code 97) 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place___qsort_r.pc code 97) 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 98) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 98) (leaR64Effect (π.pc code 98) 3 (.sib 3 (some 3) 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 3] []) (.reg (.gpr 3))) #v[3, 3]
    (.letOp (n := 62) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (leaR64Effect (π.pc code 98) 3 (.sib 3 (some 3) 0 (.d8 0x1))) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.nil))

theorem instr_b15_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 98)
      [0x48, 0x8D, 0x5C, 0x1B, 0x01] (o_b15_3 place___qsort_r)
      rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 99) := by
  have f3 := (spec_488D5C1B01 (place___qsort_r.pc code 98)).facts
  have r3 := (spec_488D5C1B01 (place___qsort_r.pc code 98)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 99) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 99) (cmpR64R64Effect (π.pc code 99) 7 5) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 5] []) (.flag .CF)) #v[55, 5]
    (.letOp (n := 64) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (cmpR64R64Effect (π.pc code 99) 7 5) (Reg.operands [.gpr 7, .gpr 5] [])) #v[55, 5]
    (.nil))

theorem instr_b15_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 99)
      [0x48, 0x39, 0xEF] (o_b15_4 place___qsort_r)
      rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 100) := by
  have f4 := (spec_4839EF (place___qsort_r.pc code 99)).facts
  have r4 := (spec_4839EF (place___qsort_r.pc code 99)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 100) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b15 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 3)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 19, RegMap.args [(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 16, RegMap.args [(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b15 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 100)
      [0x73, 0x69] (t_b15 place___qsort_r) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0x69])
    (fun _ => (jcc_rel8_effect_step (place___qsort_r.pc code 100) 3 0x69))
    (fun _ => (jcc_rel8_effect_exact (place___qsort_r.pc code 100) 3 0x69))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 19) (fall := place___qsort_r.blockAddr code 16) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b16_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 101) (movR64M64Effect (π.pc code 101) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 101) (ForAllInputs (DataLoadPre (π.pc code 101) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 101) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 101) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b16_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 16)) (place___qsort_r.pc code 101)
      [0x48, 0x8B, 0x54, 0x24, 0x08] (o_b16_0 place___qsort_r)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 102) := by
  have f0 := (spec_488B542408 (place___qsort_r.pc code 101)).facts
  have r0 := (spec_488B542408 (place___qsort_r.pc code 101)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 102) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 102) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 102) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b16_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 102)
      [0x48, 0x8B, 0x4C, 0x24, 0x10] (o_b16_1 place___qsort_r)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 103) := by
  have f1 := (spec_488B4C2410 (place___qsort_r.pc code 102)).facts
  have r1 := (spec_488B4C2410 (place___qsort_r.pc code 102)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 103) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 103) (movR32R32Effect (π.pc code 103) 3 8 10) (EffectPart.reads (.reg (.gpr 8)) [.gpr 10] []) (.reg (.gpr 8))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32R32Effect (π.pc code 103) 3 8 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b16_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 103)
      [0x45, 0x89, 0xD0] (o_b16_2 place___qsort_r)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 104) := by
  have f2 := (spec_4589D0 (place___qsort_r.pc code 103)).facts
  have r2 := (spec_4589D0 (place___qsort_r.pc code 103)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 104) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 104) (movR64R64Effect (π.pc code 104) 9 15) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15] []) (.reg (.gpr 9))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR64R64Effect (π.pc code 104) 9 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b16_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 104)
      [0x4D, 0x89, 0xF9] (o_b16_3 place___qsort_r)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 105) := by
  have f3 := (spec_4D89F9 (place___qsort_r.pc code 104)).facts
  have r3 := (spec_4D89F9 (place___qsort_r.pc code 104)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 105) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 105) (movR64R64Effect (π.pc code 105) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 64) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR64R64Effect (π.pc code 105) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b16_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 105)
      [0x4C, 0x89, 0xF6] (o_b16_4 place___qsort_r)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 106) := by
  have f4 := (spec_4C89F6 (place___qsort_r.pc code 105)).facts
  have r4 := (spec_4C89F6 (place___qsort_r.pc code 105)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 106) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 106) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 106) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.nil)

theorem instr_b16_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 106)
      [0x44, 0x89, 0x54, 0x24, 0x2C] (o_b16_5 place___qsort_r)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 107) := by
  have f5 := (spec_448954242C (place___qsort_r.pc code 106)).facts
  have r5 := (spec_448954242C (place___qsort_r.pc code 106)).run cm blockCode
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 107) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b16_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 107) (ForAllInputs (DataStorePre (π.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 107) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 107) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.nil)

theorem instr_b16_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 107)
      [0x48, 0x89, 0x7C, 0x24, 0x20] (o_b16_6 place___qsort_r)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 108) := by
  have f6 := (spec_48897C2420 (place___qsort_r.pc code 107)).facts
  have r6 := (spec_48897C2420 (place___qsort_r.pc code 107)).run cm blockCode
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 108) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b16 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 108) (callEffect (fun _ => (π.sym "sift")) (π.pc code 109)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 108) (ForAllInputs (DataPushPre (π.pc code 108))) (callEffect (fun _ => (π.sym "sift")) (π.pc code 109)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 109⟩) #v[]
    (.terminate (.call ⟨.fn "sift", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 67), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))

theorem last_b16 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 108)
      [0xE8, 0x63, 0xFB, 0xFF, 0xFF] (t_b16 place___qsort_r) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 108) (ForAllInputs (DataPushPre (place___qsort_r.pc code 108))) (callEffect (fun _ => (place___qsort_r.sym "sift")) (place___qsort_r.pc code 109))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___qsort_r.pc code 108) (place___qsort_r.sym "sift") (place___qsort_r.pc code 109)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x63, 0xFB, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___qsort_r.pc code 108) 0xfffffb63 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___qsort_r.pc code 108) 0xfffffb63 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 67), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.sym "sift") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 69) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b17_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 109) (movR64R64Effect (π.pc code 109) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR64R64Effect (π.pc code 109) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b17_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 17)) (place___qsort_r.pc code 109)
      [0x4C, 0x89, 0xEA] (o_b17_0 place___qsort_r)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 110) := by
  have f0 := (spec_4C89EA (place___qsort_r.pc code 109)).facts
  have r0 := (spec_4C89EA (place___qsort_r.pc code 109)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 110) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 110) (movR32M32Effect (π.pc code 110) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 110) (ForAllInputs (DataLoadPre (π.pc code 110) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 110) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 110) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b17_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 110)
      [0x44, 0x8B, 0x54, 0x24, 0x2C] (o_b17_1 place___qsort_r)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 111) := by
  have f1 := (spec_448B54242C (place___qsort_r.pc code 110)).facts
  have r1 := (spec_448B54242C (place___qsort_r.pc code 110)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 111) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 111) (movR64M64Effect (π.pc code 111) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 111) (ForAllInputs (DataLoadPre (π.pc code 111) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 111) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 111) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b17_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 111)
      [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b17_2 place___qsort_r)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 112) := by
  have f2 := (spec_488B7C2420 (place___qsort_r.pc code 111)).facts
  have r2 := (spec_488B7C2420 (place___qsort_r.pc code 111)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 112) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 112) (shldR64R64Effect (π.pc code 112) 5 2 3 62) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (shldR64R64Effect (π.pc code 112) 5 2 3 62) (Reg.operands [.gpr 2, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 3]
    (.nil))

theorem instr_b17_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 112)
      [0x48, 0x0F, 0xA4, 0xDA, 0x3E] (o_b17_3 place___qsort_r)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 113) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 112) (fun s => s.RIP = (place___qsort_r.pc code 112)) (shldR64R64Effect (place___qsort_r.pc code 112) 5 2 3 62)
      [.gpr 2, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shldR64R64Effect_footprint (place___qsort_r.pc code 112) 5 2 3 62).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x0F, 0xA4, 0xDA, 0x3E]) f3
    (fun tsc pf => (StepEffectAt.of_model (shld_r64_r64_imm8_effect_step (place___qsort_r.pc code 112) 0x48 (by kernel_decide) 0xda (by kernel_decide) 0x3e) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shld_r64_r64_imm8_effect_exact (place___qsort_r.pc code 112) 0x48 (by kernel_decide) 0xda (by kernel_decide) 0x3e) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 113) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 113) (shrR64Effect (π.pc code 113) 4 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 64) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (shrR64Effect (π.pc code 113) 4 13 2) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13]
    (.nil))

theorem instr_b17_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 113)
      [0x49, 0xC1, 0xED, 0x02] (o_b17_4 place___qsort_r)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 114) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 113) (fun s => s.RIP = (place___qsort_r.pc code 113)) (shrR64Effect (place___qsort_r.pc code 113) 4 13 2)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    ((shrR64Effect_footprint (place___qsort_r.pc code 113) 4 13 2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xC1, 0xED, 0x02]) f4
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step (place___qsort_r.pc code 113) 0x49 0xed 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact (place___qsort_r.pc code 113) 0x49 0xed 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 114) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 114) (movR64R64Effect (π.pc code 114) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (movR64R64Effect (π.pc code 114) 3 2) (Reg.operands [.gpr 2] [])) #v[61]
    (.nil))

theorem instr_b17_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 114)
      [0x48, 0x89, 0xD3] (o_b17_5 place___qsort_r)
      rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 115) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 114) (fun s => s.RIP = (place___qsort_r.pc code 114)) (movR64R64Effect (place___qsort_r.pc code 114) 3 2)
      [.gpr 2] [] [.reg 3, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 114) 3 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD3]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 114) 0x48 0xd3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 114) 0x48 0xd3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 115) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 115) (addR32Imm8Effect (π.pc code 115) 4 10 0x2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 68) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR32Imm8Effect (π.pc code 115) 4 10 0x2) (Reg.operands [.gpr 10] [])) #v[57]
    (.nil))

theorem instr_b17_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 57), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 115)
      [0x41, 0x83, 0xC2, 0x02] (o_b17_6 place___qsort_r)
      rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 116) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 115) (fun s => s.RIP = (place___qsort_r.pc code 115)) (addR32Imm8Effect (place___qsort_r.pc code 115) 4 10 0x2)
      [.gpr 10] [] [.reg 10, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place___qsort_r.pc code 115) 4 10 0x2).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC2, 0x02]) f6
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step (place___qsort_r.pc code 115) 0x41 0xc2 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact (place___qsort_r.pc code 115) 0x41 0xc2 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 116) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 116) (orR64Imm8Effect (π.pc code 116) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (orR64Imm8Effect (π.pc code 116) 3 0x1) (Reg.operands [.gpr 3] [])) #v[65]
    (.nil))

theorem instr_b17_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 65), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 116)
      [0x48, 0x83, 0xCB, 0x01] (o_b17_7 place___qsort_r)
      rmap%[(0, 0), (2, 61), (3, 69), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 117) := by
  have f7 := (spec_4883CB01 (place___qsort_r.pc code 116)).facts
  have r7 := (spec_4883CB01 (place___qsort_r.pc code 116)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (2, 61), (3, 69), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 117) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b17 (_π : Placement) : Body LinuxUser.KernelData 71 :=
  .terminate (.br ⟨.local 8, RegMap.args [(0, 0), (2, 61), (3, 69), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)

theorem last_b17 (cm blockCode : CodeMap) :
    InstrLast (n := 71) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (2, 61), (3, 69), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 117)
      [0xE9, 0x2C, 0xFF, 0xFF, 0xFF] (t_b17 place___qsort_r) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x2C, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___qsort_r.pc code 117) 0xffffff2c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___qsort_r.pc code 117) 0xffffff2c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 71) r8 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___qsort_r.blockAddr code 8) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b18_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 118) (leaR32Effect (π.pc code 118) 4 1 (.base 10 (.d8 0xbf))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10] []) (.reg (.gpr 1))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (leaR32Effect (π.pc code 118) 4 1 (.base 10 (.d8 0xbf))) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b18_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 18)) (place___qsort_r.pc code 118)
      [0x41, 0x8D, 0x4A, 0xBF] (o_b18_0 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 119) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 118) (fun s => s.RIP = (place___qsort_r.pc code 118)) (leaR32Effect (place___qsort_r.pc code 118) 4 1 (.base 10 (.d8 0xbf)))
      [.gpr 10] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place___qsort_r.pc code 118) 4 1 (.base 10 (.d8 0xbf))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x4A, 0xBF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___qsort_r.pc code 118) 0x41 (by kernel_decide) 1 (.base 10 (.d8 0xbf)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___qsort_r.pc code 118) 0x41 (by kernel_decide) 1 (.base 10 (.d8 0xbf)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 119) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 119) (addR64R64Effect (π.pc code 119) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 58) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (addR64R64Effect (π.pc code 119) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.nil))

theorem instr_b18_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 119)
      [0x4C, 0x01, 0xF7] (o_b18_1 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 120) := by
  have f1 := (spec_4C01F7 (place___qsort_r.pc code 119)).facts
  have r1 := (spec_4C01F7 (place___qsort_r.pc code 119)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 120) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 120) (movR32Imm32Effect (π.pc code 120) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR32Imm32Effect (π.pc code 120) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 120)
      [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b18_2 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 121) := by
  have f2 := (spec_41BA01000000 (place___qsort_r.pc code 120)).facts
  have r2 := (spec_41BA01000000 (place___qsort_r.pc code 120)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 121) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 121) (shlR64ClEffect (π.pc code 121) 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3, 55]
    (.letOp (n := 62) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (shlR64ClEffect (π.pc code 121) 3 3) (Reg.operands [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3, 55]
    (.nil))

theorem instr_b18_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 121)
      [0x48, 0xD3, 0xE3] (o_b18_3 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 122) := by
  have f3 := (spec_48D3E3 (place___qsort_r.pc code 121)).facts
  have r3 := (spec_48D3E3 (place___qsort_r.pc code 121)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 122) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 122) (movR64R64Effect (π.pc code 122) 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (movR64R64Effect (π.pc code 122) 13 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.nil))

theorem instr_b18_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 122)
      [0x49, 0x89, 0xDD] (o_b18_4 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 123) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 122) (fun s => s.RIP = (place___qsort_r.pc code 122)) (movR64R64Effect (place___qsort_r.pc code 122) 13 3)
      [.gpr 3] [] [.reg 13, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 122) 13 3).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xDD]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 122) 0x49 0xdd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 122) 0x49 0xdd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 123) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 123) (movR32Imm32Effect (π.pc code 123) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (movR32Imm32Effect (π.pc code 123) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 61), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 123)
      [0xBB, 0x01, 0x00, 0x00, 0x00] (o_b18_5 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 124) := by
  have f5 := (spec_BB01000000 (place___qsort_r.pc code 123)).facts
  have r5 := (spec_BB01000000 (place___qsort_r.pc code 123)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 124) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 124) (cmpR64R64Effect (π.pc code 124) 7 5) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 5] []) (.flag .CF)) #v[57, 5]
    (.letOp (n := 68) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (cmpR64R64Effect (π.pc code 124) 7 5) (Reg.operands [.gpr 7, .gpr 5] [])) #v[57, 5]
    (.nil))

theorem instr_b18_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 124)
      [0x48, 0x39, 0xEF] (o_b18_6 place___qsort_r)
      rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 125) := by
  have f6 := (spec_4839EF (place___qsort_r.pc code 124)).facts
  have r6 := (spec_4839EF (place___qsort_r.pc code 124)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 125) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b18 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.pure (condOp 2)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 11, RegMap.args [(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))

theorem last_b18 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 125)
      [0x0F, 0x82, 0x22, 0xFF, 0xFF, 0xFF] (t_b18 place___qsort_r) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x82, 0x22, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 125) 2 0xffffff22))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 125) 2 0xffffff22))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 69) r7 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 11) (fall := place___qsort_r.blockAddr code 19) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b19_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 126) (ForAllInputs (DataStorePre (π.pc code 126) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 126) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 126) 3 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.nil)

theorem instr_b19_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 19)) (place___qsort_r.pc code 126)
      [0x48, 0x89, 0x5C, 0x24, 0x30] (o_b19_0 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 127) := by
  have f0 := (spec_48895C2430 (place___qsort_r.pc code 126)).facts
  have r0 := (spec_48895C2430 (place___qsort_r.pc code 126)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 127) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b19_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 127) (movR32R32Effect (π.pc code 127) 3 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10] []) (.reg (.gpr 9))) #v[10]
    (.letOp (n := 57) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movR32R32Effect (π.pc code 127) 3 9 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b19_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 127)
      [0x45, 0x89, 0xD1] (o_b19_1 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 128) := by
  have f1 := (spec_4589D1 (place___qsort_r.pc code 127)).facts
  have r1 := (spec_4589D1 (place___qsort_r.pc code 127)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 128) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 128) (movR64R64Effect (π.pc code 128) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (movR64R64Effect (π.pc code 128) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b19_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 128)
      [0x4C, 0x89, 0xF6] (o_b19_2 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 129) := by
  have f2 := (spec_4C89F6 (place___qsort_r.pc code 128)).facts
  have r2 := (spec_4C89F6 (place___qsort_r.pc code 128)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 129) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 129) (ForAllInputs (DataStorePre (π.pc code 129) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 129) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 129) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.nil)

theorem instr_b19_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 129)
      [0x4C, 0x89, 0x6C, 0x24, 0x38] (o_b19_3 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 130) := by
  have f3 := (spec_4C896C2438 (place___qsort_r.pc code 129)).facts
  have r3 := (spec_4C896C2438 (place___qsort_r.pc code 129)).run cm blockCode
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 130) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b19_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 130) (pushR64Effect (π.pc code 130) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 62) (.exec (π.pc code 130) (ForAllInputs (DataPushPre (π.pc code 130))) (pushR64Effect (π.pc code 130) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b19_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 130)
      [0x41, 0x57] (o_b19_4 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 131) := by
  have f4 := (spec_4157 (place___qsort_r.pc code 130)).facts
  have r4 := (spec_4157 (place___qsort_r.pc code 130)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 131) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 131) (pushImm8Effect (π.pc code 131) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 131) (ForAllInputs (DataPushPre (π.pc code 131))) (pushImm8Effect (π.pc code 131) 2 0x0) (Reg.operands [.gpr 4] [])) #v[61]
    (.nil))

theorem instr_b19_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 61), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 131)
      [0x6A, 0x00] (o_b19_5 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 132) := by
  have f5 := (spec_6A00 (place___qsort_r.pc code 131)).facts
  have r5 := (spec_6A00 (place___qsort_r.pc code 131)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 132) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 132) (movR64M64Effect (π.pc code 132) 8 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 132) (ForAllInputs (DataLoadPre (π.pc code 132) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 132) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 132) 8 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b19_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 132)
      [0x4C, 0x8B, 0x44, 0x24, 0x28] (o_b19_6 place___qsort_r)
      rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 133) := by
  have f6 := (spec_4C8B442428 (place___qsort_r.pc code 132)).facts
  have r6 := (spec_4C8B442428 (place___qsort_r.pc code 132)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 133) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 133) (movR64M64Effect (π.pc code 133) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 133) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 133) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b19_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 133)
      [0x48, 0x8B, 0x4C, 0x24, 0x20] (o_b19_7 place___qsort_r)
      rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 134) := by
  have f7 := (spec_488B4C2420 (place___qsort_r.pc code 133)).facts
  have r7 := (spec_488B4C2420 (place___qsort_r.pc code 133)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 134) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 134) (movR64M64Effect (π.pc code 134) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 134) (ForAllInputs (DataLoadPre (π.pc code 134) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 134) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 134) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil))

theorem instr_b19_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 134)
      [0x48, 0x8B, 0x54, 0x24, 0x18] (o_b19_8 place___qsort_r)
      rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 135) := by
  have f8 := (spec_488B542418 (place___qsort_r.pc code 134)).facts
  have r8 := (spec_488B542418 (place___qsort_r.pc code 134)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f8 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 135) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 135) (ForAllInputs (DataStorePre (π.pc code 135) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 135) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 135) 10 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 63]
    (.nil)

theorem instr_b19_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 135)
      [0x44, 0x89, 0x54, 0x24, 0x3C] (o_b19_9 place___qsort_r)
      rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 136) := by
  have f9 := (spec_448954243C (place___qsort_r.pc code 135)).facts
  have r9 := (spec_448954243C (place___qsort_r.pc code 135)).run cm blockCode
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 136) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b19_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 136) (ForAllInputs (DataStorePre (π.pc code 136) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 136) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 136) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 63]
    (.nil)

theorem instr_b19_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 136)
      [0x48, 0x89, 0x7C, 0x24, 0x30] (o_b19_10 place___qsort_r)
      rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 137) := by
  have f10 := (spec_48897C2430 (place___qsort_r.pc code 136)).facts
  have r10 := (spec_48897C2430 (place___qsort_r.pc code 136)).run cm blockCode
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 137) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b19 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 137) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 138)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 137) (ForAllInputs (DataPushPre (π.pc code 137))) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 138)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 138⟩) #v[]
    (.terminate (.call ⟨.fn "trinkle", RegMap.args [(0, 0), (1, 67), (2, 69), (3, 3), (4, 73), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))

theorem last_b19 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 63), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 137)
      [0xE8, 0xC5, 0xFB, 0xFF, 0xFF] (t_b19 place___qsort_r) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 137) (ForAllInputs (DataPushPre (place___qsort_r.pc code 137))) (callEffect (fun _ => (place___qsort_r.sym "trinkle")) (place___qsort_r.pc code 138))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___qsort_r.pc code 137) (place___qsort_r.sym "trinkle") (place___qsort_r.pc code 138)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xC5, 0xFB, 0xFF, 0xFF]) f11
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___qsort_r.pc code 137) 0xfffffbc5 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___qsort_r.pc code 137) 0xfffffbc5 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f11 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 67), (2, 69), (3, 3), (4, 73), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.sym "trinkle") f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 75) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b20_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 138) (popR64Effect (π.pc code 138) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 138) (popR64Effect (π.pc code 138) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 138) (ForAllInputs (DataPopPre (π.pc code 138))) (popR64Effect (π.pc code 138) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)))

theorem instr_b20_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 20)) (place___qsort_r.pc code 138)
      [0x58] (o_b20_0 place___qsort_r)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 56), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 139) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 138) (ForAllInputs (DataPopPre (place___qsort_r.pc code 138))) (popR64Effect (place___qsort_r.pc code 138) 1 0)
      [.gpr 4] [] [.reg 0, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___qsort_r.pc code 138) 1 0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x58]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___qsort_r.pc code 138) 0x58 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___qsort_r.pc code 138) 0x58 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 56), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 139) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 139) (popR64Effect (π.pc code 139) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 139) (popR64Effect (π.pc code 139) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 139) (ForAllInputs (DataPopPre (π.pc code 139))) (popR64Effect (π.pc code 139) 1 2) (Reg.operands [.gpr 4] [])) #v[56]
    (.nil)))

theorem instr_b20_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 56), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 139)
      [0x5A] (o_b20_1 place___qsort_r)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 140) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 139) (ForAllInputs (DataPopPre (place___qsort_r.pc code 139))) (popR64Effect (place___qsort_r.pc code 139) 1 2)
      [.gpr 4] [] [.reg 2, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___qsort_r.pc code 139) 1 2).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5A]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___qsort_r.pc code 139) 0x5a (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___qsort_r.pc code 139) 0x5a (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 140) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 140) (movR64M64Effect (π.pc code 140) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 140) (ForAllInputs (DataLoadPre (π.pc code 140) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 140) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 140) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[59]
    (.nil))

theorem instr_b20_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 140)
      [0x48, 0x8B, 0x7C, 0x24, 0x20] (o_b20_2 place___qsort_r)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 141) := by
  have f2 := (spec_488B7C2420 (place___qsort_r.pc code 140)).facts
  have r2 := (spec_488B7C2420 (place___qsort_r.pc code 140)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 141) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 141) (movR32M32Effect (π.pc code 141) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 141) (ForAllInputs (DataLoadPre (π.pc code 141) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 141) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 141) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[59]
    (.nil))

theorem instr_b20_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 141)
      [0x44, 0x8B, 0x54, 0x24, 0x2C] (o_b20_3 place___qsort_r)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (10, 63), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 142) := by
  have f3 := (spec_448B54242C (place___qsort_r.pc code 141)).facts
  have r3 := (spec_448B54242C (place___qsort_r.pc code 141)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f3 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (10, 63), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 142) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b20 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .terminate (.br ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (10, 63), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)

theorem last_b20 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (10, 63), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 142)
      [0xE9, 0x3E, 0x01, 0x00, 0x00] (t_b20 place___qsort_r) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x3E, 0x01, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___qsort_r.pc code 142) 0x13e (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___qsort_r.pc code 142) 0x13e (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 65) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___qsort_r.blockAddr code 37) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b21_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 143) (movR32R32Effect (π.pc code 143) 3 10 5) (EffectPart.reads (.reg (.gpr 10)) [.gpr 5] []) (.reg (.gpr 10))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (movR32R32Effect (π.pc code 143) 3 10 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b21_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 21)) (place___qsort_r.pc code 143)
      [0x41, 0x89, 0xEA] (o_b21_0 place___qsort_r)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 144) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 143) (fun s => s.RIP = (place___qsort_r.pc code 143)) (movR32R32Effect (place___qsort_r.pc code 143) 3 10 5)
      [.gpr 5] [] [.reg 10, .rip] :=
    ((movR32R32Effect_footprint (place___qsort_r.pc code 143) 3 10 5).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xEA]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___qsort_r.pc code 143) 0x41 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___qsort_r.pc code 143) 0x41 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 144) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b21 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 144) (movR64R64Effect (π.pc code 144) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (movR64R64Effect (π.pc code 144) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b21 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 144)
      [0x4C, 0x89, 0xE7] (t_b21 place___qsort_r) := by
  have f1 := (spec_4C89E7 (place___qsort_r.pc code 144)).facts
  have r1 := (spec_4C89E7 (place___qsort_r.pc code 144)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___qsort_r.pc code 145)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b22_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))))

theorem instr_b22_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 22)) (place___qsort_r.pc code 145)
      [0x41, 0x83, 0xFA, 0x01] (o_b22_0 place___qsort_r)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 146) := by
  have f0 := (spec_4183FA01 (place___qsort_r.pc code 145)).facts
  have r0 := (spec_4183FA01 (place___qsort_r.pc code 145)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 146) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b22 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b22 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___qsort_r ctx (ir place___qsort_r)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 146)
      [0x0F, 0x8E, 0xBE, 0x00, 0x00, 0x00] (t_b22 place___qsort_r) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0xBE, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___qsort_r.pc code 146) 14 0xbe))
    (fun _ => (jcc_rel32_effect_exact (place___qsort_r.pc code 146) 14 0xbe))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___qsort_r.blockAddr code 29) (fall := place___qsort_r.blockAddr code 23) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b23_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 147) (movR64R64Effect (π.pc code 147) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (movR64R64Effect (π.pc code 147) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b23_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 23)) (place___qsort_r.pc code 147)
      [0x48, 0x89, 0xDA] (o_b23_0 place___qsort_r)
      rmap%[(2, 55), (3, 3), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 148) := by
  have f0 := (spec_4889DA (place___qsort_r.pc code 147)).facts
  have r0 := (spec_4889DA (place___qsort_r.pc code 147)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 148) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 148) (shlR64Effect (π.pc code 148) 4 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (shlR64Effect (π.pc code 148) 4 3 2) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3]
    (.nil))

theorem instr_b23_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 55), (3, 3), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 148)
      [0x48, 0xC1, 0xE3, 0x02] (o_b23_1 place___qsort_r)
      rmap%[(2, 55), (3, 57), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 149) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 148) (fun s => s.RIP = (place___qsort_r.pc code 148)) (shlR64Effect (place___qsort_r.pc code 148) 4 3 2)
      [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] :=
    ((shlR64Effect_footprint (place___qsort_r.pc code 148) 4 3 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE3, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place___qsort_r.pc code 148) 0x48 0xe3 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place___qsort_r.pc code 148) 0x48 0xe3 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(2, 55), (3, 57), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 149) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 149) (leaR32Effect (π.pc code 149) 4 5 (.base 10 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 10] []) (.reg (.gpr 5))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (leaR32Effect (π.pc code 149) 4 5 (.base 10 (.d8 0xfe))) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b23_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(2, 55), (3, 57), (4, 4), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 149)
      [0x41, 0x8D, 0x6A, 0xFE] (o_b23_2 place___qsort_r)
      rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 150) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 149) (fun s => s.RIP = (place___qsort_r.pc code 149)) (leaR32Effect (place___qsort_r.pc code 149) 4 5 (.base 10 (.d8 0xfe)))
      [.gpr 10] [] [.reg 5, .rip] :=
    ((leaR32Effect_footprint (place___qsort_r.pc code 149) 4 5 (.base 10 (.d8 0xfe))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x6A, 0xFE]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___qsort_r.pc code 149) 0x41 (by kernel_decide) 5 (.base 10 (.d8 0xfe)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___qsort_r.pc code 149) 0x41 (by kernel_decide) 5 (.base 10 (.d8 0xfe)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 150) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 150) (leaR32Effect (π.pc code 150) 4 9 (.base 10 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10] []) (.reg (.gpr 9))) #v[10]
    (.letOp (n := 62) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (leaR32Effect (π.pc code 150) 4 9 (.base 10 (.d8 0xff))) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b23_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 150)
      [0x45, 0x8D, 0x4A, 0xFF] (o_b23_3 place___qsort_r)
      rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 151) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 150) (fun s => s.RIP = (place___qsort_r.pc code 150)) (leaR32Effect (place___qsort_r.pc code 150) 4 9 (.base 10 (.d8 0xff)))
      [.gpr 10] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place___qsort_r.pc code 150) 4 9 (.base 10 (.d8 0xff))).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x4A, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___qsort_r.pc code 150) 0x45 (by kernel_decide) 1 (.base 10 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___qsort_r.pc code 150) 0x45 (by kernel_decide) 1 (.base 10 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 151) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 151) (shrdR64R64Effect (π.pc code 151) 5 2 13 62) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55, 13]
    (.letOp (n := 64) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (shrdR64R64Effect (π.pc code 151) 5 2 13 62) (Reg.operands [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 13]
    (.nil))

theorem instr_b23_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(2, 55), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 151)
      [0x4C, 0x0F, 0xAC, 0xEA, 0x3E] (o_b23_4 place___qsort_r)
      rmap%[(2, 63), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 152) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 151) (fun s => s.RIP = (place___qsort_r.pc code 151)) (shrdR64R64Effect (place___qsort_r.pc code 151) 5 2 13 62)
      [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrdR64R64Effect_footprint (place___qsort_r.pc code 151) 5 2 13 62).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x0F, 0xAC, 0xEA, 0x3E]) f4
    (fun tsc pf => (StepEffectAt.of_model (shrd_r64_r64_imm8_effect_step (place___qsort_r.pc code 151) 0x4c (by kernel_decide) 0xea (by kernel_decide) 0x3e) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shrd_r64_r64_imm8_effect_exact (place___qsort_r.pc code 151) 0x4c (by kernel_decide) 0xea (by kernel_decide) 0x3e) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(2, 63), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 152) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 152) (shrR64Effect (π.pc code 152) 3 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (shrR64Effect (π.pc code 152) 3 3 1) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b23_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(2, 63), (3, 57), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 152)
      [0x48, 0xD1, 0xEB] (o_b23_5 place___qsort_r)
      rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 153) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 152) (fun s => s.RIP = (place___qsort_r.pc code 152)) (shrR64Effect (place___qsort_r.pc code 152) 3 3 1)
      [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 3, .flags, .rip] :=
    ((shrR64Effect_footprint (place___qsort_r.pc code 152) 3 3 1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xD1, 0xEB]) f5
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_one_effect_step (place___qsort_r.pc code 152) 0x48 0xeb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r64_one_effect_exact (place___qsort_r.pc code 152) 0x48 0xeb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 153) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 153) (movR64R64Effect (π.pc code 153) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (movR64R64Effect (π.pc code 153) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b23_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 153)
      [0x49, 0x89, 0xFC] (o_b23_6 place___qsort_r)
      rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 154) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 153) (fun s => s.RIP = (place___qsort_r.pc code 153)) (movR64R64Effect (place___qsort_r.pc code 153) 12 7)
      [.gpr 7] [] [.reg 12, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 153) 12 7).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xFC]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 153) 0x49 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 153) 0x49 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 154) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 154) (movR64R64Effect (π.pc code 154) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 70) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (movR64R64Effect (π.pc code 154) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b23_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 154)
      [0x4C, 0x89, 0xF6] (o_b23_7 place___qsort_r)
      rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 155) := by
  have f7 := (spec_4C89F6 (place___qsort_r.pc code 154)).facts
  have r7 := (spec_4C89F6 (place___qsort_r.pc code 154)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 155) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 155) (movR64R64Effect (π.pc code 155) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[63]
    (.letOp (n := 72) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR64R64Effect (π.pc code 155) 13 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b23_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 155)
      [0x49, 0x89, 0xD5] (o_b23_8 place___qsort_r)
      rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 156) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 155) (fun s => s.RIP = (place___qsort_r.pc code 155)) (movR64R64Effect (place___qsort_r.pc code 155) 13 2)
      [.gpr 2] [] [.reg 13, .rip] :=
    ((movR64R64Effect_footprint (place___qsort_r.pc code 155) 13 2).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xD5]) f8
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___qsort_r.pc code 155) 0x49 0xd5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___qsort_r.pc code 155) 0x49 0xd5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 156) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 156) (xorR64Imm8Effect (π.pc code 156) 3 0x3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[65]
    (.letOp (n := 74) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (xorR64Imm8Effect (π.pc code 156) 3 0x3) (Reg.operands [.gpr 3] [])) #v[65]
    (.nil))

theorem instr_b23_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(2, 63), (3, 65), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 156)
      [0x48, 0x83, 0xF3, 0x03] (o_b23_9 place___qsort_r)
      rmap%[(2, 63), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 157) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 156) (fun s => s.RIP = (place___qsort_r.pc code 156)) (xorR64Imm8Effect (place___qsort_r.pc code 156) 3 0x3)
      [.gpr 3] [] [.reg 3, .flags, .rip] :=
    ((xorR64Imm8Effect_footprint (place___qsort_r.pc code 156) 3 0x3).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF3, 0x03]) f9
    (fun tsc pf => (StepEffectAt.of_model (xor_r64_imm8_effect_step (place___qsort_r.pc code 156) 0x48 0xf3 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r64_imm8_effect_exact (place___qsort_r.pc code 156) 0x48 0xf3 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(2, 63), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 157) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 157) (shlR64Effect (π.pc code 157) 4 2 63) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 76) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (shlR64Effect (π.pc code 157) 4 2 63) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.nil))

theorem instr_b23_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(2, 63), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 157)
      [0x48, 0xC1, 0xE2, 0x3F] (o_b23_10 place___qsort_r)
      rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 158) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 157) (fun s => s.RIP = (place___qsort_r.pc code 157)) (shlR64Effect (place___qsort_r.pc code 157) 4 2 63)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shlR64Effect_footprint (place___qsort_r.pc code 157) 4 2 63).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC1, 0xE2, 0x3F]) f10
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place___qsort_r.pc code 157) 0x48 0xe2 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place___qsort_r.pc code 157) 0x48 0xe2 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 158) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 158) (subR64R64Effect (π.pc code 158) 12 14) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 14] []) (.reg (.gpr 12))) #v[67, 14]
    (.letOp (n := 78) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (subR64R64Effect (π.pc code 158) 12 14) (Reg.operands [.gpr 12, .gpr 14] [])) #v[67, 14]
    (.nil))

theorem instr_b23_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 67), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 158)
      [0x4D, 0x29, 0xF4] (o_b23_11 place___qsort_r)
      rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 159) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___qsort_r.pc code 158) (fun s => s.RIP = (place___qsort_r.pc code 158)) (subR64R64Effect (place___qsort_r.pc code 158) 12 14)
      [.gpr 12, .gpr 14] [] [.reg 12, .flags, .rip] :=
    ((subR64R64Effect_footprint (place___qsort_r.pc code 158) 12 14).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x29, 0xF4]) f11
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step (place___qsort_r.pc code 158) 0x4d 0xf4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact (place___qsort_r.pc code 158) 0x4d 0xf4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 159) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 159) (orR64R64Effect (π.pc code 159) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 2] []) (.reg (.gpr 3))) #v[73, 75]
    (.letOp (n := 80) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (orR64R64Effect (π.pc code 159) 3 2) (Reg.operands [.gpr 3, .gpr 2] [])) #v[73, 75]
    (.nil))

theorem instr_b23_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(2, 75), (3, 73), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 159)
      [0x48, 0x09, 0xD3] (o_b23_12 place___qsort_r)
      rmap%[(2, 75), (3, 79), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___qsort_r.pc code 160) := by
  have f12 := (spec_4809D3 (place___qsort_r.pc code 159)).facts
  have r12 := (spec_4809D3 (place___qsort_r.pc code 159)).run cm blockCode
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(2, 75), (3, 79), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___qsort_r.pc code 160) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.__qsort_r
