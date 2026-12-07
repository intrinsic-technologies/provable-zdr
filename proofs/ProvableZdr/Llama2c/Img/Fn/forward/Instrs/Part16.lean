/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.forward
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addps
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Divps
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movhps
import X86Proofs.Lift.Generated.Footprints.Movlps
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulps
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shufps
import X86Proofs.Lift.Generated.Footprints.Sqrtss
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Unpckhps
import X86Proofs.Lift.Generated.Footprints.Unpcklps
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.forward

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_410F100406 (p : BitVec 64) :
    EngineSpec p [0x41, 0x0F, 0x10, 0x04, 0x06] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s (p + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect p 5 0 (.sib 14 (some 0) 0 .none))
      [.gpr 14, .gpr 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x10, 0x04, 0x06]) ?f
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movups_xmm_m128_rex_effect_step_data p 0x41 (by kernel_decide) 0 (.sib 14 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movups_xmm_m128_rex_effect_exact_data p 0x41 (by kernel_decide) 0 (.sib 14 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movupsXmmM128Effect_footprint p 5 0 (.sib 14 (some 0) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_0F102403 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x10, 0x24, 0x03] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s (p + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect p 4 4 (.sib 3 (some 0) 0 .none))
      [.gpr 3, .gpr 0] [] [.xmm 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x10, 0x24, 0x03]) ?f
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movups_xmm_m128_effect_step_data p 4 (.sib 3 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movups_xmm_m128_effect_exact_data p 4 (.sib 3 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movupsXmmM128Effect_footprint p 4 4 (.sib 3 (some 0) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_0F59C2 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x59, 0xC2] (FpMasked (fun s => s.RIP = p)) (mulpsXmmXmmEffect p 3 0 2)
      [.xmm 0, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x59, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulps_xmm_xmm_effect_step p 0xc2 (by kernel_decide)) mulpsXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulps_xmm_xmm_effect_exact p 0xc2 (by kernel_decide)) mulpsXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulpsXmmXmmEffect_footprint p 3 0 2).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_0F59C4 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x59, 0xC4] (FpMasked (fun s => s.RIP = p)) (mulpsXmmXmmEffect p 3 0 4)
      [.xmm 0, .xmm 4, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x59, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulps_xmm_xmm_effect_step p 0xc4 (by kernel_decide)) mulpsXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulps_xmm_xmm_effect_exact p 0xc4 (by kernel_decide)) mulpsXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulpsXmmXmmEffect_footprint p 3 0 4).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_410F110406 (p : BitVec 64) :
    EngineSpec p [0x41, 0x0F, 0x11, 0x04, 0x06] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s (p + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect p 5 0 (.sib 14 (some 0) 0 .none))
      [.xmm 0, .gpr 14, .gpr 0] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x11, 0x04, 0x06]) ?f
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_rex_effect_step_data p 0x41 (by kernel_decide) 0 (.sib 14 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_rex_effect_exact_data p 0x41 (by kernel_decide) 0 (.sib 14 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movupsM128XmmEffect_footprint p 5 0 (.sib 14 (some 0) 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4883C010 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xC0, 0x10] (fun s => s.RIP = p) (addR64Imm8Effect p 0 0x10)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step p 0x48 0xc0 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact p 0x48 0xc0 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64Imm8Effect_footprint p 0 0x10).facts pre_rip)

private theorem spec_4839C2 (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xC2] (fun s => s.RIP = p) (cmpR64R64Effect p 2 0)
      [.gpr 2, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 2 0).facts pre_rip)

private theorem spec_8B7C245C (p : BitVec 64) :
    EngineSpec p [0x8B, 0x7C, 0x24, 0x5C] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect p 7 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 4] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x7C, 0x24, 0x5C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 7 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 7 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 7 (.sib 4 none 0 (.d8 0x5c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_89F8 (p : BitVec 64) :
    EngineSpec p [0x89, 0xF8] (fun s => s.RIP = p) (movR32R32Effect p 2 0 7)
      [.gpr 7] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 0 7).facts pre_rip)

private theorem spec_83E0FC (p : BitVec 64) :
    EngineSpec p [0x83, 0xE0, 0xFC] (fun s => s.RIP = p) (andR32Imm8Effect p 3 0 0xfc)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE0, 0xFC]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe0 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe0 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 0 0xfc).facts pre_rip)

private theorem spec_89C2 (p : BitVec 64) :
    EngineSpec p [0x89, 0xC2] (fun s => s.RIP = p) (movR32R32Effect p 2 2 0)
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 2 0).facts pre_rip)

private theorem spec_39C7 (p : BitVec 64) :
    EngineSpec p [0x39, 0xC7] (fun s => s.RIP = p) (cmpR32R32Effect p 2 7 0)
      [.gpr 7, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xC7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step p 0xc7 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact p 0xc7 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 2 7 0).facts pre_rip)

private theorem spec_83FF01 (p : BitVec 64) :
    EngineSpec p [0x83, 0xFF, 0x01] (fun s => s.RIP = p) (cmpR32Imm8Effect p 3 7 0x1)
      [.gpr 7] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFF, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step p 0xff 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact p 0xff 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 3 7 0x1).facts pre_rip)

private theorem spec_0F28D1 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x28, 0xD1] (fun s => s.RIP = p) (movapsXmmXmmEffect p 3 2 1)
      [.xmm 1] [] [.xmm 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step p 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact p 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapsXmmXmmEffect_footprint p 3 2 1).facts pre_rip)

private theorem spec_F30F7EC0 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x7E, 0xC0] (fun s => s.RIP = p) (movqXmmXmmEffect p 4 0 0)
      [.xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x7E, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movqXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_89EA (p : BitVec 64) :
    EngineSpec p [0x89, 0xEA] (fun s => s.RIP = p) (movR32R32Effect p 2 2 5)
      [.gpr 5] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xEA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xea (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xea (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 2 5).facts pre_rip)

private theorem spec_83E2FE (p : BitVec 64) :
    EngineSpec p [0x83, 0xE2, 0xFE] (fun s => s.RIP = p) (andR32Imm8Effect p 3 2 0xfe)
      [.gpr 2] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE2, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step p 0xe2 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact p 0xe2 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm8Effect_footprint p 3 2 0xfe).facts pre_rip)

private theorem spec_01D0 (p : BitVec 64) :
    EngineSpec p [0x01, 0xD0] (fun s => s.RIP = p) (addR32R32Effect p 2 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step p 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact p 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32R32Effect_footprint p 2 0 2).facts pre_rip)

private theorem spec_4898 (p : BitVec 64) :
    EngineSpec p [0x48, 0x98] (fun s => s.RIP = p) (cdqeEffect p 2)
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step p 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact p 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqeEffect_footprint p 2).facts pre_rip)

private theorem spec_498D1486 (p : BitVec 64) :
    EngineSpec p [0x49, 0x8D, 0x14, 0x86] (fun s => s.RIP = p) (leaR64Effect p 2 (.sib 14 (some 0) 2 .none))
      [.gpr 14, .gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x14, 0x86]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x49 (by kernel_decide) 2 (.sib 14 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x49 (by kernel_decide) 2 (.sib 14 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 2 (.sib 14 (some 0) 2 .none)).facts pre_rip)

private theorem spec_4C8B7C2470 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x8B, 0x7C, 0x24, 0x70] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 15 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 4] [] [.reg 15, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x7C, 0x24, 0x70]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x4c (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x4c (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 15 (.sib 4 none 0 (.d8 0x70))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C89FF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xFF] (fun s => s.RIP = p) (movR64R64Effect p 7 15)
      [.gpr 15] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 15).facts pre_rip)

private theorem spec_488B442438 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x44, 0x24, 0x38] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x44, 0x24, 0x38]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C89FE (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xFE] (fun s => s.RIP = p) (movR64R64Effect p 6 15)
      [.gpr 15] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 6 15).facts pre_rip)

private theorem spec_4889DF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDF] (fun s => s.RIP = p) (movR64R64Effect p 7 3)
      [.gpr 3] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 3).facts pre_rip)

private theorem spec_4889D8 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xD8] (fun s => s.RIP = p) (movR64R64Effect p 0 3)
      [.gpr 3] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 0 3).facts pre_rip)

private theorem spec_488BBC24B8000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s (p + BitVec.ofNat 64 8)) 8)) (movR64M64Effect p 7 (.sib 4 none 0 (.d32 0xb8)))
      [.gpr 4] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 7 (.sib 4 none 0 (.d32 0xb8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_48838424B000000001 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01] (ForAllInputs (DataRmwPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s (p + BitVec.ofNat 64 9)) 8)) (addMImm8Effect p 9 64 (.sib 4 none 0 (.d32 0xb0)) 0x1)
      [.gpr 4] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_m64_imm8_effect_step_data p 0x48 (by kernel_decide) (.sib 4 none 0 (.d32 0xb0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_m64_imm8_effect_exact_data p 0x48 (by kernel_decide) (.sib 4 none 0 (.d32 0xb0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addMImm8Effect64_footprint p 9 (.sib 4 none 0 (.d32 0xb0)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))

private theorem spec_488B8424B0000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s (p + BitVec.ofNat 64 8)) 8)) (movR64M64Effect p 0 (.sib 4 none 0 (.d32 0xb0)))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xb0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xb0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d32 0xb0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8944242C (p : BitVec 64) :
    EngineSpec p [0x89, 0x44, 0x24, 0x2C] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect p 0 (.sib 4 none 0 (.d8 0x2c)))
      [.gpr 0, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x24, 0x2C]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.sib 4 none 0 (.d8 0x2c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.sib 4 none 0 (.d8 0x2c))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4489E2 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xE2] (fun s => s.RIP = p) (movR32R32Effect p 3 2 12)
      [.gpr 12] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xE2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xe2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xe2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 2 12).facts pre_rip)

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

private theorem spec_31C9 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC9] (fun s => s.RIP = p) (xorR32R32Effect p 2 1 1)
      [] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 1).facts pre_rip)

private theorem spec_660FEFC9 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC9] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 1 1).facts pre_rip)

private theorem spec_31D2 (p : BitVec 64) :
    EngineSpec p [0x31, 0xD2] (fun s => s.RIP = p) (xorR32R32Effect p 2 2 2)
      [] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 2).facts pre_rip)

noncomputable def o_b200_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1200) (movupsXmmM128Effect (π.pc code 1200) 5 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1200) (ForAllInputs (DataLoadPre (π.pc code 1200) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1200) + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect (π.pc code 1200) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.nil))

theorem instr_b200_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 200)) (place_forward.pc code 1200)
      [0x41, 0x0F, 0x10, 0x04, 0x06] (o_b200_0 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1201) := by
  have f0 := (spec_410F100406 (place_forward.pc code 1200)).facts
  have r0 := (spec_410F100406 (place_forward.pc code 1200)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1201) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b200_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1201) (movupsXmmM128Effect (π.pc code 1201) 4 4 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 3, .gpr 0] []) (.reg (.xmm 4))) #v[3, 0]
    (.letOp (n := 58) (.exec (π.pc code 1201) (ForAllInputs (DataLoadPre (π.pc code 1201) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1201) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 1201) 4 4 (.sib 3 (some 0) 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.nil))

theorem instr_b200_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1201)
      [0x0F, 0x10, 0x24, 0x03] (o_b200_1 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1202) := by
  have f1 := (spec_0F102403 (place_forward.pc code 1201)).facts
  have r1 := (spec_0F102403 (place_forward.pc code 1201)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1202) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b200_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 1202) (mulpsXmmXmmEffect (π.pc code 1202) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 60) (.out (π.pc code 1202) (mulpsXmmXmmEffect (π.pc code 1202) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 25, 39]
    (.letOp (n := 61) (.exec (π.pc code 1202) (FpMasked (fun s => s.RIP = (π.pc code 1202))) (mulpsXmmXmmEffect (π.pc code 1202) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.nil)))

theorem instr_b200_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1202)
      [0x0F, 0x59, 0xC2] (o_b200_2 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1203) := by
  have f2 := (spec_0F59C2 (place_forward.pc code 1202)).facts
  have r2 := (spec_0F59C2 (place_forward.pc code 1202)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1203) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b200_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 1203) (mulpsXmmXmmEffect (π.pc code 1203) 3 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 1203) (mulpsXmmXmmEffect (π.pc code 1203) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 1203) (FpMasked (fun s => s.RIP = (π.pc code 1203))) (mulpsXmmXmmEffect (π.pc code 1203) 3 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[60, 57, 59]
    (.nil)))

theorem instr_b200_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1203)
      [0x0F, 0x59, 0xC4] (o_b200_3 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1204) := by
  have f3 := (spec_0F59C4 (place_forward.pc code 1203)).facts
  have r3 := (spec_0F59C4 (place_forward.pc code 1203)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1204) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b200_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 1204) (ForAllInputs (DataStorePre (π.pc code 1204) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1204) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 1204) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[63, 14, 0]
    (.nil)

theorem instr_b200_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1204)
      [0x41, 0x0F, 0x11, 0x04, 0x06] (o_b200_4 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1205) := by
  have f4 := (spec_410F110406 (place_forward.pc code 1204)).facts
  have r4 := (spec_410F110406 (place_forward.pc code 1204)).run cm blockCode
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1205) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b200_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 1205) (addR64Imm8Effect (π.pc code 1205) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 1205) (fun s => s.RIP = (π.pc code 1205)) (addR64Imm8Effect (π.pc code 1205) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b200_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1205)
      [0x48, 0x83, 0xC0, 0x10] (o_b200_5 place_forward)
      rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1206) := by
  have f5 := (spec_4883C010 (place_forward.pc code 1205)).facts
  have r5 := (spec_4883C010 (place_forward.pc code 1205)).run cm blockCode
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1206) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b200_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 1206) (cmpR64R64Effect (π.pc code 1206) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 66]
    (.letOp (n := 69) (.exec (π.pc code 1206) (fun s => s.RIP = (π.pc code 1206)) (cmpR64R64Effect (π.pc code 1206) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 66]
    (.nil))

theorem instr_b200_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1206)
      [0x48, 0x39, 0xC2] (o_b200_6 place_forward)
      rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1207) := by
  have f6 := (spec_4839C2 (place_forward.pc code 1206)).facts
  have r6 := (spec_4839C2 (place_forward.pc code 1206)).run cm blockCode
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1207) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b200 (_π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 200, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 201, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩))

theorem last_b200 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1207)
      [0x75, 0xE3] (t_b200 place_forward) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xE3])
    (fun _ => (jcc_rel8_effect_step (place_forward.pc code 1207) 5 0xe3))
    (fun _ => (jcc_rel8_effect_exact (place_forward.pc code 1207) 5 0xe3))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 70) r7 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 200) (fall := place_forward.blockAddr code 201) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b201_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1208) (movR32M32LowEffect (π.pc code 1208) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1208) (ForAllInputs (DataLoadPre (π.pc code 1208) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1208) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1208) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b201_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 201)) (place_forward.pc code 1208)
      [0x8B, 0x7C, 0x24, 0x5C] (o_b201_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1209) := by
  have f0 := (spec_8B7C245C (place_forward.pc code 1208)).facts
  have r0 := (spec_8B7C245C (place_forward.pc code 1208)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1209) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b201_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1209) (movR32R32Effect (π.pc code 1209) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1209) (fun s => s.RIP = (π.pc code 1209)) (movR32R32Effect (π.pc code 1209) 2 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b201_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1209)
      [0x89, 0xF8] (o_b201_1 place_forward)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1210) := by
  have f1 := (spec_89F8 (place_forward.pc code 1209)).facts
  have r1 := (spec_89F8 (place_forward.pc code 1209)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1210) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b201_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1210) (andR32Imm8Effect (π.pc code 1210) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 1210) (fun s => s.RIP = (π.pc code 1210)) (andR32Imm8Effect (π.pc code 1210) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))

theorem instr_b201_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1210)
      [0x83, 0xE0, 0xFC] (o_b201_2 place_forward)
      rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1211) := by
  have f2 := (spec_83E0FC (place_forward.pc code 1210)).facts
  have r2 := (spec_83E0FC (place_forward.pc code 1210)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1211) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b201_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1211) (movR32R32Effect (π.pc code 1211) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 1211) (fun s => s.RIP = (π.pc code 1211)) (movR32R32Effect (π.pc code 1211) 2 2 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil))

theorem instr_b201_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1211)
      [0x89, 0xC2] (o_b201_3 place_forward)
      rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1212) := by
  have f3 := (spec_89C2 (place_forward.pc code 1211)).facts
  have r3 := (spec_89C2 (place_forward.pc code 1211)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1212) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b201_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1212) (cmpR32R32Effect (π.pc code 1212) 2 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[55, 59]
    (.letOp (n := 64) (.exec (π.pc code 1212) (fun s => s.RIP = (π.pc code 1212)) (cmpR32R32Effect (π.pc code 1212) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[55, 59]
    (.nil))

theorem instr_b201_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1212)
      [0x39, 0xC7] (o_b201_4 place_forward)
      rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1213) := by
  have f4 := (spec_39C7 (place_forward.pc code 1212)).facts
  have r4 := (spec_39C7 (place_forward.pc code 1212)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1213) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b201 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 206, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 202, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b201 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1213)
      [0x74, 0x4E] (t_b201 place_forward) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x4E])
    (fun _ => (jcc_rel8_effect_step (place_forward.pc code 1213) 4 0x4e))
    (fun _ => (jcc_rel8_effect_exact (place_forward.pc code 1213) 4 0x4e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 206) (fall := place_forward.blockAddr code 202) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b202_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1214) (subR32R32Effect (π.pc code 1214) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 0]
    (.letOp (n := 56) (.exec (π.pc code 1214) (fun s => s.RIP = (π.pc code 1214)) (subR32R32Effect (π.pc code 1214) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.nil))

theorem instr_b202_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 202)) (place_forward.pc code 1214)
      [0x29, 0xC7] (o_b202_0 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1215) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1214) (fun s => s.RIP = (place_forward.pc code 1214)) (subR32R32Effect (place_forward.pc code 1214) 2 7 0)
      [.gpr 7, .gpr 0] [] [.reg 7, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_forward.pc code 1214) 2 7 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xC7]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_forward.pc code 1214) 0xc7 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_forward.pc code 1214) 0xc7 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1215) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b202_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1215) (movR32R32Effect (π.pc code 1215) 2 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1215) (fun s => s.RIP = (π.pc code 1215)) (movR32R32Effect (π.pc code 1215) 2 5 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b202_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1215)
      [0x89, 0xFD] (o_b202_1 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1216) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1215) (fun s => s.RIP = (place_forward.pc code 1215)) (movR32R32Effect (place_forward.pc code 1215) 2 5 7)
      [.gpr 7] [] [.reg 5, .rip] :=
    ((movR32R32Effect_footprint (place_forward.pc code 1215) 2 5 7).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xFD]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_forward.pc code 1215) 0xfd (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_forward.pc code 1215) 0xfd (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1216) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b202_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1216) (cmpR32Imm8Effect (π.pc code 1216) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 1216) (fun s => s.RIP = (π.pc code 1216)) (cmpR32Imm8Effect (π.pc code 1216) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b202_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1216)
      [0x83, 0xFF, 0x01] (o_b202_2 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1217) := by
  have f2 := (spec_83FF01 (place_forward.pc code 1216)).facts
  have r2 := (spec_83FF01 (place_forward.pc code 1216)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1217) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b202 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 205, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 203, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b202 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1217)
      [0x74, 0x32] (t_b202 place_forward) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x32])
    (fun _ => (jcc_rel8_effect_step (place_forward.pc code 1217) 4 0x32))
    (fun _ => (jcc_rel8_effect_exact (place_forward.pc code 1217) 4 0x32))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 205) (fall := place_forward.blockAddr code 203) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b203_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1218) (movqXmmM64Effect (π.pc code 1218) 6 0 (.sib 14 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 2] []) (.reg (.xmm 0))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 1218) (ForAllInputs (DataLoadPre (π.pc code 1218) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((π.pc code 1218) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 1218) 6 0 (.sib 14 (some 2) 2 .none)) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.nil))

theorem instr_b203_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 203)) (place_forward.pc code 1218)
      [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x96] (o_b203_0 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1219) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1218) (ForAllInputs (DataLoadPre (place_forward.pc code 1218) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((place_forward.pc code 1218) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (place_forward.pc code 1218) 6 0 (.sib 14 (some 2) 2 .none))
      [.gpr 14, .gpr 2] [] [.xmm 0, .rip] :=
    ((movqXmmM64Effect_footprint (place_forward.pc code 1218) 6 0 (.sib 14 (some 2) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x96]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movq_xmm_m64_rex_effect_step_data (place_forward.pc code 1218) 0x41 (by kernel_decide) 0 (.sib 14 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movq_xmm_m64_rex_effect_exact_data (place_forward.pc code 1218) 0x41 (by kernel_decide) 0 (.sib 14 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1219) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1219) (movapsXmmXmmEffect (π.pc code 1219) 3 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 1219) (fun s => s.RIP = (π.pc code 1219)) (movapsXmmXmmEffect (π.pc code 1219) 3 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b203_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1219)
      [0x0F, 0x28, 0xD1] (o_b203_1 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1220) := by
  have f1 := (spec_0F28D1 (place_forward.pc code 1219)).facts
  have r1 := (spec_0F28D1 (place_forward.pc code 1219)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1220) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1220) (shufpsXmmXmmImm8Effect (π.pc code 1220) 4 2 2 0xe0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 1220) (fun s => s.RIP = (π.pc code 1220)) (shufpsXmmXmmImm8Effect (π.pc code 1220) 4 2 2 0xe0) (Reg.operands [.xmm 2, .xmm 2] [])) #v[57, 57]
    (.nil))

theorem instr_b203_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1220)
      [0x0F, 0xC6, 0xD2, 0xE0] (o_b203_2 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1221) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1220) (fun s => s.RIP = (place_forward.pc code 1220)) (shufpsXmmXmmImm8Effect (place_forward.pc code 1220) 4 2 2 0xe0)
      [.xmm 2, .xmm 2] [] [.xmm 2, .rip] :=
    ((shufpsXmmXmmImm8Effect_footprint (place_forward.pc code 1220) 4 2 2 0xe0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xC6, 0xD2, 0xE0]) f2
    (fun tsc pf => (StepEffectAt.of_sse (shufps_xmm_xmm_imm8_effect_step (place_forward.pc code 1220) 0xd2 (by kernel_decide) 0xe0) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (shufps_xmm_xmm_imm8_effect_exact (place_forward.pc code 1220) 0xd2 (by kernel_decide) 0xe0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1221) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1221) (movqXmmXmmEffect (π.pc code 1221) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2] []) (.reg (.xmm 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 1221) (fun s => s.RIP = (π.pc code 1221)) (movqXmmXmmEffect (π.pc code 1221) 4 2 2) (Reg.operands [.xmm 2] [])) #v[59]
    (.nil))

theorem instr_b203_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1221)
      [0xF3, 0x0F, 0x7E, 0xD2] (o_b203_3 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1222) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1221) (fun s => s.RIP = (place_forward.pc code 1221)) (movqXmmXmmEffect (place_forward.pc code 1221) 4 2 2)
      [.xmm 2] [] [.xmm 2, .rip] :=
    ((movqXmmXmmEffect_footprint (place_forward.pc code 1221) 4 2 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x7E, 0xD2]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_xmm_xmm_effect_step (place_forward.pc code 1221) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_xmm_xmm_effect_exact (place_forward.pc code 1221) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1222) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 1222) (mulpsXmmXmmEffect (π.pc code 1222) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 61, 39]
    (.letOp (n := 64) (.out (π.pc code 1222) (mulpsXmmXmmEffect (π.pc code 1222) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 61, 39]
    (.letOp (n := 65) (.exec (π.pc code 1222) (FpMasked (fun s => s.RIP = (π.pc code 1222))) (mulpsXmmXmmEffect (π.pc code 1222) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 61, 39]
    (.nil)))

theorem instr_b203_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1222)
      [0x0F, 0x59, 0xC2] (o_b203_4 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1223) := by
  have f4 := (spec_0F59C2 (place_forward.pc code 1222)).facts
  have r4 := (spec_0F59C2 (place_forward.pc code 1222)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1223) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 1223) (movqXmmM64Effect (π.pc code 1223) 5 2 (.sib 3 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.gpr 3, .gpr 2] []) (.reg (.xmm 2))) #v[3, 2]
    (.letOp (n := 67) (.exec (π.pc code 1223) (ForAllInputs (DataLoadPre (π.pc code 1223) (fun s => AddrMode.addr (.sib 3 (some 2) 2 .none) s ((π.pc code 1223) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 1223) 5 2 (.sib 3 (some 2) 2 .none)) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 2]
    (.nil))

theorem instr_b203_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1223)
      [0xF3, 0x0F, 0x7E, 0x14, 0x93] (o_b203_5 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1224) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1223) (ForAllInputs (DataLoadPre (place_forward.pc code 1223) (fun s => AddrMode.addr (.sib 3 (some 2) 2 .none) s ((place_forward.pc code 1223) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (place_forward.pc code 1223) 5 2 (.sib 3 (some 2) 2 .none))
      [.gpr 3, .gpr 2] [] [.xmm 2, .rip] :=
    ((movqXmmM64Effect_footprint (place_forward.pc code 1223) 5 2 (.sib 3 (some 2) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x7E, 0x14, 0x93]) f5
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movq_xmm_m64_effect_step_data (place_forward.pc code 1223) 2 (.sib 3 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movq_xmm_m64_effect_exact_data (place_forward.pc code 1223) 2 (.sib 3 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1224) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 1224) (movqXmmXmmEffect (π.pc code 1224) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[64]
    (.letOp (n := 69) (.exec (π.pc code 1224) (fun s => s.RIP = (π.pc code 1224)) (movqXmmXmmEffect (π.pc code 1224) 4 0 0) (Reg.operands [.xmm 0] [])) #v[64]
    (.nil))

theorem instr_b203_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1224)
      [0xF3, 0x0F, 0x7E, 0xC0] (o_b203_6 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 68), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1225) := by
  have f6 := (spec_F30F7EC0 (place_forward.pc code 1224)).facts
  have r6 := (spec_F30F7EC0 (place_forward.pc code 1224)).run cm blockCode
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 68), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1225) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 73 :=
  .letOp (n := 70) (.out (π.pc code 1225) (mulpsXmmXmmEffect (π.pc code 1225) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[68, 66, 63]
    (.letOp (n := 71) (.out (π.pc code 1225) (mulpsXmmXmmEffect (π.pc code 1225) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[68, 66, 63]
    (.letOp (n := 72) (.exec (π.pc code 1225) (FpMasked (fun s => s.RIP = (π.pc code 1225))) (mulpsXmmXmmEffect (π.pc code 1225) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[68, 66, 63]
    (.nil)))

theorem instr_b203_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 68), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1225)
      [0x0F, 0x59, 0xC2] (o_b203_7 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1226) := by
  have f7 := (spec_0F59C2 (place_forward.pc code 1225)).facts
  have r7 := (spec_0F59C2 (place_forward.pc code 1225)).run cm blockCode
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 71) f7 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1226) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b203_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 74 :=
  .letOp (n := 73) (.exec (π.pc code 1226) (ForAllInputs (DataStorePre (π.pc code 1226) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((π.pc code 1226) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 1226) 5 0 (.sib 14 (some 2) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 2] [])) #v[71, 14, 2]
    (.nil)

theorem instr_b203_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1226)
      [0x41, 0x0F, 0x13, 0x04, 0x96] (o_b203_8 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1227) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1226) (ForAllInputs (DataStorePre (place_forward.pc code 1226) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((place_forward.pc code 1226) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (place_forward.pc code 1226) 5 0 (.sib 14 (some 2) 2 .none))
      [.xmm 0, .gpr 14, .gpr 2] [] [.rip] :=
    ((movlpsM64XmmEffect_footprint (place_forward.pc code 1226) 5 0 (.sib 14 (some 2) 2 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x13, 0x04, 0x96]) f8
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movlps_m64_xmm_rex_effect_step_data (place_forward.pc code 1226) 0x41 (by kernel_decide) 0 (.sib 14 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movlps_m64_xmm_rex_effect_exact_data (place_forward.pc code 1226) 0x41 (by kernel_decide) 0 (.sib 14 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 73) (InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1227) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b203_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 1227) (testR8Imm8Effect (π.pc code 1227) 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 75) (.exec (π.pc code 1227) (fun s => s.RIP = (π.pc code 1227)) (testR8Imm8Effect (π.pc code 1227) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b203_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1227)
      [0x40, 0xF6, 0xC5, 0x01] (o_b203_9 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1228) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1227) (fun s => s.RIP = (place_forward.pc code 1227)) (testR8Imm8Effect (place_forward.pc code 1227) 5 0x1)
      [.gpr 5] [] [.flags, .rip] :=
    ((testR8Imm8Effect_footprint (place_forward.pc code 1227) 5 0x1).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x40, 0xF6, 0xC5, 0x01]) f9
    (fun tsc pf => (StepEffectAt.of_model (test_r8_imm8_effect_step (place_forward.pc code 1227) 0x40 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_imm8_effect_exact (place_forward.pc code 1227) 0x40 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1228) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b203 (_π : Placement) : Body LinuxUser.KernelData 76 :=
  .letOp (n := 76) (.pure (condOp 4)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 206, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 204, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩))

theorem last_b203 (cm blockCode : CodeMap) :
    InstrLast (n := 76) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1228)
      [0x74, 0x1A] (t_b203 place_forward) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1A])
    (fun _ => (jcc_rel8_effect_step (place_forward.pc code 1228) 4 0x1a))
    (fun _ => (jcc_rel8_effect_exact (place_forward.pc code 1228) 4 0x1a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 76) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 206) (fall := place_forward.blockAddr code 204) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b204_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1229) (movR32R32Effect (π.pc code 1229) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1229) (fun s => s.RIP = (π.pc code 1229)) (movR32R32Effect (π.pc code 1229) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b204_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 204)) (place_forward.pc code 1229)
      [0x89, 0xEA] (o_b204_0 place_forward)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1230) := by
  have f0 := (spec_89EA (place_forward.pc code 1229)).facts
  have r0 := (spec_89EA (place_forward.pc code 1229)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1230) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b204_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1230) (andR32Imm8Effect (π.pc code 1230) 3 2 0xfe) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1230) (fun s => s.RIP = (π.pc code 1230)) (andR32Imm8Effect (π.pc code 1230) 3 2 0xfe) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b204_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1230)
      [0x83, 0xE2, 0xFE] (o_b204_1 place_forward)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1231) := by
  have f1 := (spec_83E2FE (place_forward.pc code 1230)).facts
  have r1 := (spec_83E2FE (place_forward.pc code 1230)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1231) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b204 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 1231) (addR32R32Effect (π.pc code 1231) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 1231) (fun s => s.RIP = (π.pc code 1231)) (addR32R32Effect (π.pc code 1231) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 57]
    (.terminate (.br ⟨.local 205, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))

theorem last_b204 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1231)
      [0x01, 0xD0] (t_b204 place_forward) := by
  have f2 := (spec_01D0 (place_forward.pc code 1231)).facts
  have r2 := (spec_01D0 (place_forward.pc code 1231)).run cm blockCode
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_forward.pc code 1232)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b205_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1232) (cdqeEffect (π.pc code 1232) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1232) (fun s => s.RIP = (π.pc code 1232)) (cdqeEffect (π.pc code 1232) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b205_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 205)) (place_forward.pc code 1232)
      [0x48, 0x98] (o_b205_0 place_forward)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1233) := by
  have f0 := (spec_4898 (place_forward.pc code 1232)).facts
  have r0 := (spec_4898 (place_forward.pc code 1232)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1233) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b205_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1233) (leaR64Effect (π.pc code 1233) 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 0] []) (.reg (.gpr 2))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 1233) (fun s => s.RIP = (π.pc code 1233)) (leaR64Effect (π.pc code 1233) 2 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.nil))

theorem instr_b205_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1233)
      [0x49, 0x8D, 0x14, 0x86] (o_b205_1 place_forward)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1234) := by
  have f1 := (spec_498D1486 (place_forward.pc code 1233)).facts
  have r1 := (spec_498D1486 (place_forward.pc code 1233)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1234) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b205_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 1234) (mulssXmmM32Effect (π.pc code 1234) 4 1 (.base 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 2] []) (.reg (.mxcsr))) #v[24, 39, 57]
    (.letOp (n := 60) (.out (π.pc code 1234) (mulssXmmM32Effect (π.pc code 1234) 4 1 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 2] []) (.reg (.xmm 1))) #v[24, 39, 57]
    (.letOp (n := 61) (.exec (π.pc code 1234) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1234) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 1234) + BitVec.ofNat 64 4)) 4))) (mulssXmmM32Effect (π.pc code 1234) 4 1 (.base 2 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 2] [])) #v[24, 39, 57]
    (.nil)))

theorem instr_b205_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1234)
      [0xF3, 0x0F, 0x59, 0x0A] (o_b205_2 place_forward)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1235) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1234) (FpMasked (ForAllInputs (DataLoadPre (place_forward.pc code 1234) (fun s => AddrMode.addr (.base 2 .none) s ((place_forward.pc code 1234) + BitVec.ofNat 64 4)) 4))) (mulssXmmM32Effect (place_forward.pc code 1234) 4 1 (.base 2 .none))
      [.xmm 1, .mxcsr, .gpr 2] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulssXmmM32Effect_footprint (place_forward.pc code 1234) 4 1 (.base 2 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0x0A]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (mulss_xmm_m32_effect_step_data (place_forward.pc code 1234) 1 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (mulss_xmm_m32_effect_exact_data (place_forward.pc code 1234) 1 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1235) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b205_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 1235) (mulssXmmM32Effect (π.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[60, 59, 3, 55]
    (.letOp (n := 63) (.out (π.pc code 1235) (mulssXmmM32Effect (π.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 1))) #v[60, 59, 3, 55]
    (.letOp (n := 64) (.exec (π.pc code 1235) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1235) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 1235) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 3, .gpr 0] [])) #v[60, 59, 3, 55]
    (.nil)))

theorem instr_b205_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1235)
      [0xF3, 0x0F, 0x59, 0x0C, 0x83] (o_b205_3 place_forward)
      rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1236) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1235) (FpMasked (ForAllInputs (DataLoadPre (place_forward.pc code 1235) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((place_forward.pc code 1235) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (place_forward.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none))
      [.xmm 1, .mxcsr, .gpr 3, .gpr 0] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulssXmmM32Effect_footprint (place_forward.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0x0C, 0x83]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (mulss_xmm_m32_effect_step_data (place_forward.pc code 1235) 1 (.sib 3 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (mulss_xmm_m32_effect_exact_data (place_forward.pc code 1235) 1 (.sib 3 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1236) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b205 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.exec (π.pc code 1236) (ForAllInputs (DataStorePre (π.pc code 1236) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 1236) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 1236) 4 1 (.base 2 .none)) (Reg.operands [.xmm 1, .gpr 2] [])) #v[63, 57]
    (.terminate (.br ⟨.local 206, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b205 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1236)
      [0xF3, 0x0F, 0x11, 0x0A] (t_b205 place_forward) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1236) (ForAllInputs (DataStorePre (place_forward.pc code 1236) (fun s => AddrMode.addr (.base 2 .none) s ((place_forward.pc code 1236) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (place_forward.pc code 1236) 4 1 (.base 2 .none))
      [.xmm 1, .gpr 2] [] [.rip] :=
    ((movssM32XmmEffect_footprint (place_forward.pc code 1236) 4 1 (.base 2 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x11, 0x0A]) f4
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movss_m32_xmm_effect_step_data (place_forward.pc code 1236) 1 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movss_m32_xmm_effect_exact_data (place_forward.pc code 1236) 1 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 65) (InstrLastInside.exec (n := 65) (ρ' := rmap%[(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_forward.pc code 1237)) f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 66) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b206_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1237) (movR32M32LowEffect (π.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1237) (ForAllInputs (DataLoadPre (π.pc code 1237) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1237) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b206_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 206)) (place_forward.pc code 1237)
      [0x8B, 0x6C, 0x24, 0x5C] (o_b206_0 place_forward)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1238) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1237) (ForAllInputs (DataLoadPre (place_forward.pc code 1237) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((place_forward.pc code 1237) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_forward.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 4] [] [.reg 5, .rip] :=
    ((movR32M32LowEffect_footprint (place_forward.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x6C, 0x24, 0x5C]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_forward.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_forward.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1238) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1238) (movR64M64Effect (π.pc code 1238) 15 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1238) (ForAllInputs (DataLoadPre (π.pc code 1238) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 1238) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1238) 15 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b206_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1238)
      [0x4C, 0x8B, 0x7C, 0x24, 0x70] (o_b206_1 place_forward)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1239) := by
  have f1 := (spec_4C8B7C2470 (place_forward.pc code 1238)).facts
  have r1 := (spec_4C8B7C2470 (place_forward.pc code 1238)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1239) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1239) (movR64R64Effect (π.pc code 1239) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 1239) (fun s => s.RIP = (π.pc code 1239)) (movR64R64Effect (π.pc code 1239) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b206_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1239)
      [0x4C, 0x89, 0xF6] (o_b206_2 place_forward)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1240) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1239) (fun s => s.RIP = (place_forward.pc code 1239)) (movR64R64Effect (place_forward.pc code 1239) 6 14)
      [.gpr 14] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place_forward.pc code 1239) 6 14).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xF6]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_forward.pc code 1239) 0x4c 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_forward.pc code 1239) 0x4c 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1240) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1240) (movR32R32Effect (π.pc code 1240) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1240) (fun s => s.RIP = (π.pc code 1240)) (movR32R32Effect (π.pc code 1240) 2 2 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.nil))

theorem instr_b206_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1240)
      [0x89, 0xEA] (o_b206_3 place_forward)
      rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1241) := by
  have f3 := (spec_89EA (place_forward.pc code 1240)).facts
  have r3 := (spec_89EA (place_forward.pc code 1240)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1241) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b206_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1241) (movR64R64Effect (π.pc code 1241) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 1241) (fun s => s.RIP = (π.pc code 1241)) (movR64R64Effect (π.pc code 1241) 7 15) (Reg.operands [.gpr 15] [])) #v[57]
    (.nil))

theorem instr_b206_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1241)
      [0x4C, 0x89, 0xFF] (o_b206_4 place_forward)
      rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1242) := by
  have f4 := (spec_4C89FF (place_forward.pc code 1241)).facts
  have r4 := (spec_4C89FF (place_forward.pc code 1241)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1242) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b206 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 1242) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 1243)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1242) (ForAllInputs (DataPushPre (π.pc code 1242))) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 1243)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 1243⟩) #v[]
    (.terminate (.call ⟨.fn "quantize", RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 65), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 207, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))

theorem last_b206 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1242)
      [0xE8, 0x17, 0xD9, 0xFF, 0xFF] (t_b206 place_forward) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1242) (ForAllInputs (DataPushPre (place_forward.pc code 1242))) (callEffect (fun _ => (place_forward.sym "quantize")) (place_forward.pc code 1243))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_forward.pc code 1242) (place_forward.sym "quantize") (place_forward.pc code 1243)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x17, 0xD9, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_forward.pc code 1242) 0xffffd917 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_forward.pc code 1242) 0xffffd917 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 65), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.sym "quantize") f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 67) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b207_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1243) (movR64M64Effect (π.pc code 1243) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1243) (ForAllInputs (DataLoadPre (π.pc code 1243) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1243) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1243) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b207_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 207)) (place_forward.pc code 1243)
      [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b207_0 place_forward)
      rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1244) := by
  have f0 := (spec_488B442438 (place_forward.pc code 1243)).facts
  have r0 := (spec_488B442438 (place_forward.pc code 1243)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1244) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1244) (movR32R32Effect (π.pc code 1244) 2 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1244) (fun s => s.RIP = (π.pc code 1244)) (movR32R32Effect (π.pc code 1244) 2 1 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b207_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1244)
      [0x89, 0xE9] (o_b207_1 place_forward)
      rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1245) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1244) (fun s => s.RIP = (place_forward.pc code 1244)) (movR32R32Effect (place_forward.pc code 1244) 2 1 5)
      [.gpr 5] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place_forward.pc code 1244) 2 1 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xE9]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_forward.pc code 1244) 0xe9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_forward.pc code 1244) 0xe9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1245) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1245) (movR64R64Effect (π.pc code 1245) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 1245) (fun s => s.RIP = (π.pc code 1245)) (movR64R64Effect (π.pc code 1245) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b207_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1245)
      [0x4C, 0x89, 0xFE] (o_b207_2 place_forward)
      rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1246) := by
  have f2 := (spec_4C89FE (place_forward.pc code 1245)).facts
  have r2 := (spec_4C89FE (place_forward.pc code 1245)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1246) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1246) (movR64M64Effect (π.pc code 1246) 3 (.base 0 (.d32 0xf0))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1246) (ForAllInputs (DataLoadPre (π.pc code 1246) (fun s => AddrMode.addr (.base 0 (.d32 0xf0)) s ((π.pc code 1246) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1246) 3 (.base 0 (.d32 0xf0))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b207_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1246)
      [0x48, 0x8B, 0x98, 0xF0, 0x00, 0x00, 0x00] (o_b207_3 place_forward)
      rmap%[(0, 55), (1, 57), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1247) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1246) (ForAllInputs (DataLoadPre (place_forward.pc code 1246) (fun s => AddrMode.addr (.base 0 (.d32 0xf0)) s ((place_forward.pc code 1246) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_forward.pc code 1246) 3 (.base 0 (.d32 0xf0)))
      [.gpr 0] [] [.reg 3, .rip] :=
    ((movR64M64Effect_footprint (place_forward.pc code 1246) 3 (.base 0 (.d32 0xf0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x98, 0xF0, 0x00, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_forward.pc code 1246) 0x48 (by kernel_decide) 3 (.base 0 (.d32 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_forward.pc code 1246) 0x48 (by kernel_decide) 3 (.base 0 (.d32 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 57), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1247) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1247) (movR64M64Effect (π.pc code 1247) 2 (.base 0 (.d32 0x80))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 1247) (ForAllInputs (DataLoadPre (π.pc code 1247) (fun s => AddrMode.addr (.base 0 (.d32 0x80)) s ((π.pc code 1247) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1247) 2 (.base 0 (.d32 0x80))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b207_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1247)
      [0x48, 0x8B, 0x90, 0x80, 0x00, 0x00, 0x00] (o_b207_4 place_forward)
      rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1248) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1247) (ForAllInputs (DataLoadPre (place_forward.pc code 1247) (fun s => AddrMode.addr (.base 0 (.d32 0x80)) s ((place_forward.pc code 1247) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_forward.pc code 1247) 2 (.base 0 (.d32 0x80)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place_forward.pc code 1247) 2 (.base 0 (.d32 0x80))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x90, 0x80, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_forward.pc code 1247) 0x48 (by kernel_decide) 2 (.base 0 (.d32 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_forward.pc code 1247) 0x48 (by kernel_decide) 2 (.base 0 (.d32 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1248) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 1248) (movR32M32Effect (π.pc code 1248) 8 (.base 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 1248) (ForAllInputs (DataLoadPre (π.pc code 1248) (fun s => AddrMode.addr (.base 0 (.d8 0x14)) s ((π.pc code 1248) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 1248) 8 (.base 0 (.d8 0x14))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b207_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1248)
      [0x44, 0x8B, 0x40, 0x14] (o_b207_5 place_forward)
      rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1249) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1248) (ForAllInputs (DataLoadPre (place_forward.pc code 1248) (fun s => AddrMode.addr (.base 0 (.d8 0x14)) s ((place_forward.pc code 1248) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (place_forward.pc code 1248) 8 (.base 0 (.d8 0x14)))
      [.gpr 0] [] [.reg 8, .rip] :=
    ((movR32M32Effect_footprint (place_forward.pc code 1248) 8 (.base 0 (.d8 0x14))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x40, 0x14]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_forward.pc code 1248) 0x44 (by kernel_decide) 0 (.base 0 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_forward.pc code 1248) 0x44 (by kernel_decide) 0 (.base 0 (.d8 0x14)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1249) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b207_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 1249) (movR64R64Effect (π.pc code 1249) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 1249) (fun s => s.RIP = (π.pc code 1249)) (movR64R64Effect (π.pc code 1249) 7 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.nil))

theorem instr_b207_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1249)
      [0x48, 0x89, 0xDF] (o_b207_6 place_forward)
      rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1250) := by
  have f6 := (spec_4889DF (place_forward.pc code 1249)).facts
  have r6 := (spec_4889DF (place_forward.pc code 1249)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1250) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b207 (π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.out (π.pc code 1250) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 1251)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 1250) (ForAllInputs (DataPushPre (π.pc code 1250))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 1251)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 1251⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 55), (1, 57), (2, 63), (3, 61), (4, 69), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 208, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))

theorem last_b207 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 4), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1250)
      [0xE8, 0x03, 0xE7, 0xFF, 0xFF] (t_b207 place_forward) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1250) (ForAllInputs (DataPushPre (place_forward.pc code 1250))) (callEffect (fun _ => (place_forward.sym "matmul")) (place_forward.pc code 1251))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_forward.pc code 1250) (place_forward.sym "matmul") (place_forward.pc code 1251)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x03, 0xE7, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_forward.pc code 1250) 0xffffe703 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_forward.pc code 1250) 0xffffe703 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 69) (InstrLastInside.out (n := 69) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 70) (ρ' := rmap%[(0, 55), (1, 57), (2, 63), (3, 61), (4, 69), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.sym "matmul") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 71) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b208_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1251) (addR64Imm32Effect (π.pc code 1251) 4 0x138) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1251) (fun s => s.RIP = (π.pc code 1251)) (addR64Imm32Effect (π.pc code 1251) 4 0x138) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b208_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 208)) (place_forward.pc code 1251)
      [0x48, 0x81, 0xC4, 0x38, 0x01, 0x00, 0x00] (o_b208_0 place_forward)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1252) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1251) (fun s => s.RIP = (place_forward.pc code 1251)) (addR64Imm32Effect (place_forward.pc code 1251) 4 0x138)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm32Effect_footprint (place_forward.pc code 1251) 4 0x138).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xC4, 0x38, 0x01, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm32_effect_step (place_forward.pc code 1251) 0x48 0xc4 0x138 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm32_effect_exact (place_forward.pc code 1251) 0x48 0xc4 0x138 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1252) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1252) (movR64R64Effect (π.pc code 1252) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 1252) (fun s => s.RIP = (π.pc code 1252)) (movR64R64Effect (π.pc code 1252) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b208_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1252)
      [0x48, 0x89, 0xD8] (o_b208_1 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1253) := by
  have f1 := (spec_4889D8 (place_forward.pc code 1252)).facts
  have r1 := (spec_4889D8 (place_forward.pc code 1252)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1253) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 1253) (popR64Effect (π.pc code 1253) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 1253) (popR64Effect (π.pc code 1253) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 1253) (ForAllInputs (DataPopPre (π.pc code 1253))) (popR64Effect (π.pc code 1253) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil)))

theorem instr_b208_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1253)
      [0x5B] (o_b208_2 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1254) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1253) (ForAllInputs (DataPopPre (place_forward.pc code 1253))) (popR64Effect (place_forward.pc code 1253) 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_forward.pc code 1253) 1 3).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5B]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_forward.pc code 1253) 0x5b (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_forward.pc code 1253) 0x5b (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1254) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 1254) (popR64Effect (π.pc code 1254) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 1254) (popR64Effect (π.pc code 1254) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 1254) (ForAllInputs (DataPopPre (π.pc code 1254))) (popR64Effect (π.pc code 1254) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.nil)))

theorem instr_b208_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1254)
      [0x5D] (o_b208_3 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1255) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1254) (ForAllInputs (DataPopPre (place_forward.pc code 1254))) (popR64Effect (place_forward.pc code 1254) 1 5)
      [.gpr 4] [] [.reg 5, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_forward.pc code 1254) 1 5).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5D]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_forward.pc code 1254) 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_forward.pc code 1254) 0x5d (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1255) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 1255) (popR64Effect (π.pc code 1255) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 1255) (popR64Effect (π.pc code 1255) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 1255) (ForAllInputs (DataPopPre (π.pc code 1255))) (popR64Effect (π.pc code 1255) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.nil)))

theorem instr_b208_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 63), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1255)
      [0x41, 0x5C] (o_b208_4 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1256) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1255) (ForAllInputs (DataPopPre (place_forward.pc code 1255))) (popR64Effect (place_forward.pc code 1255) 2 12)
      [.gpr 4] [] [.reg 12, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_forward.pc code 1255) 2 12).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5C]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_forward.pc code 1255) 0x41 0x5c (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_forward.pc code 1255) 0x41 0x5c (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f4 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1256) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 71 :=
  .letOp (n := 68) (.out (π.pc code 1256) (popR64Effect (π.pc code 1256) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 1256) (popR64Effect (π.pc code 1256) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 1256) (ForAllInputs (DataPopPre (π.pc code 1256))) (popR64Effect (π.pc code 1256) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.nil)))

theorem instr_b208_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 66), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1256)
      [0x41, 0x5D] (o_b208_5 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1257) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1256) (ForAllInputs (DataPopPre (place_forward.pc code 1256))) (popR64Effect (place_forward.pc code 1256) 2 13)
      [.gpr 4] [] [.reg 13, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_forward.pc code 1256) 2 13).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5D]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_forward.pc code 1256) 0x41 0x5d (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_forward.pc code 1256) 0x41 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f5 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 69) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1257) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 74 :=
  .letOp (n := 71) (.out (π.pc code 1257) (popR64Effect (π.pc code 1257) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 1257) (popR64Effect (π.pc code 1257) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 1257) (ForAllInputs (DataPopPre (π.pc code 1257))) (popR64Effect (π.pc code 1257) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.nil)))

theorem instr_b208_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1257)
      [0x41, 0x5E] (o_b208_6 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1258) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1257) (ForAllInputs (DataPopPre (place_forward.pc code 1257))) (popR64Effect (place_forward.pc code 1257) 2 14)
      [.gpr 4] [] [.reg 14, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_forward.pc code 1257) 2 14).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5E]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_forward.pc code 1257) 0x41 0x5e (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_forward.pc code 1257) 0x41 0x5e (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f6 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 72) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1258) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b208_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 77 :=
  .letOp (n := 74) (.out (π.pc code 1258) (popR64Effect (π.pc code 1258) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 1258) (popR64Effect (π.pc code 1258) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 1258) (ForAllInputs (DataPopPre (π.pc code 1258))) (popR64Effect (π.pc code 1258) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.nil)))

theorem instr_b208_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 72), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1258)
      [0x41, 0x5F] (o_b208_7 place_forward)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1259) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1258) (ForAllInputs (DataPopPre (place_forward.pc code 1258))) (popR64Effect (place_forward.pc code 1258) 2 15)
      [.gpr 4] [] [.reg 15, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_forward.pc code 1258) 2 15).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5F]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_forward.pc code 1258) 0x41 0x5f (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_forward.pc code 1258) 0x41 0x5f (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f7 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 75) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1259) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b208 (π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.out (π.pc code 1259) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 1259) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 1259) (ForAllInputs (DataRetPre (π.pc code 1259))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))

theorem last_b208 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1259)
      [0xC3] (t_b208 place_forward) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1259) (ForAllInputs (DataRetPre (place_forward.pc code 1259))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place_forward.pc code 1259)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place_forward.pc code 1259))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place_forward.pc code 1259))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 77) (InstrLastInside.out (n := 77) f8 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 78) f8 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 79) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f8 r8 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b209_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1260) (movR64M64Effect (π.pc code 1260) 1 (.sib 4 none 0 (.d32 0xd8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1260) (ForAllInputs (DataLoadPre (π.pc code 1260) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s ((π.pc code 1260) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1260) 1 (.sib 4 none 0 (.d32 0xd8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b209_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 209)) (place_forward.pc code 1260)
      [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00] (o_b209_0 place_forward)
      rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1261) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1260) (ForAllInputs (DataLoadPre (place_forward.pc code 1260) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s ((place_forward.pc code 1260) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (place_forward.pc code 1260) 1 (.sib 4 none 0 (.d32 0xd8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_forward.pc code 1260) 1 (.sib 4 none 0 (.d32 0xd8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_forward.pc code 1260) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_forward.pc code 1260) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d32 0xd8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1261) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b209_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1261) (ForAllInputs (DataRmwPre (π.pc code 1261) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 1261) + BitVec.ofNat 64 8)) 8)) (addMREffect (π.pc code 1261) 8 64 1 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b209_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1261)
      [0x48, 0x01, 0x8C, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b209_1 place_forward)
      rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1262) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1261) (ForAllInputs (DataRmwPre (place_forward.pc code 1261) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((place_forward.pc code 1261) + BitVec.ofNat 64 8)) 8)) (addMREffect (place_forward.pc code 1261) 8 64 1 (.sib 4 none 0 (.d32 0xb8)))
      [.gpr 1, .gpr 4] [] [.flags, .rip] :=
    ((addMREffect64_footprint (place_forward.pc code 1261) 8 1 (.sib 4 none 0 (.d32 0xb8))).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0x8C, 0x24, 0xB8, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_m64_r64_effect_step_data (place_forward.pc code 1261) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_m64_r64_effect_exact_data (place_forward.pc code 1261) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1262) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b209_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 1262) (movR64M64Effect (π.pc code 1262) 1 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 1262) (ForAllInputs (DataLoadPre (π.pc code 1262) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1262) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1262) 1 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b209_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1262)
      [0x48, 0x8B, 0x4C, 0x24, 0x38] (o_b209_2 place_forward)
      rmap%[(1, 58), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1263) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1262) (ForAllInputs (DataLoadPre (place_forward.pc code 1262) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((place_forward.pc code 1262) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_forward.pc code 1262) 1 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_forward.pc code 1262) 1 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4C, 0x24, 0x38]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_forward.pc code 1262) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_forward.pc code 1262) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 58), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1263) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b209_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 1263) (movR64M64Effect (π.pc code 1263) 7 (.sib 4 none 0 (.d32 0xb8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 1263) (ForAllInputs (DataLoadPre (π.pc code 1263) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 1263) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1263) 7 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b209_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(1, 58), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1263)
      [0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00, 0x00] (o_b209_3 place_forward)
      rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1264) := by
  have f3 := (spec_488BBC24B8000000 (place_forward.pc code 1263)).facts
  have r3 := (spec_488BBC24B8000000 (place_forward.pc code 1263)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1264) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b209_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 1264) (ForAllInputs (DataRmwPre (π.pc code 1264) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 1264) + BitVec.ofNat 64 9)) 8)) (addMImm8Effect (π.pc code 1264) 9 64 (.sib 4 none 0 (.d32 0xb0)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b209_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1264)
      [0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01] (o_b209_4 place_forward)
      rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1265) := by
  have f4 := (spec_48838424B000000001 (place_forward.pc code 1264)).facts
  have r4 := (spec_48838424B000000001 (place_forward.pc code 1264)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1265) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b209_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1265) (movR64M64Effect (π.pc code 1265) 0 (.sib 4 none 0 (.d32 0xb0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1265) (ForAllInputs (DataLoadPre (π.pc code 1265) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 1265) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1265) 0 (.sib 4 none 0 (.d32 0xb0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b209_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1265)
      [0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00] (o_b209_5 place_forward)
      rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1266) := by
  have f5 := (spec_488B8424B0000000 (place_forward.pc code 1265)).facts
  have r5 := (spec_488B8424B0000000 (place_forward.pc code 1265)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1266) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b209_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 69 :=
  .letOp (n := 65) (.out (π.pc code 1266) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[63, 58]
    (.letOp (n := 66) (.out (π.pc code 1266) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 1] []) (.flag .SF)) #v[63, 58]
    (.letOp (n := 67) (.out (π.pc code 1266) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 1] []) (.flag .OF)) #v[63, 58]
    (.letOp (n := 68) (.exec (π.pc code 1266) (ForAllInputs (DataLoadPre (π.pc code 1266) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 1266) + BitVec.ofNat 64 3)) 4)) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 1] [])) #v[63, 58]
    (.nil))))

theorem instr_b209_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1266)
      [0x39, 0x41, 0x08] (o_b209_6 place_forward)
      rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1267) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1266) (ForAllInputs (DataLoadPre (place_forward.pc code 1266) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((place_forward.pc code 1266) + BitVec.ofNat 64 3)) 4)) (cmpMREffect (place_forward.pc code 1266) 3 32 0 (.base 1 (.d8 0x8)))
      [.gpr 0, .gpr 1] [] [.flags, .rip] :=
    ((cmpMREffect32_footprint (place_forward.pc code 1266) 3 0 (.base 1 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0x41, 0x08]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_r32_effect_step_data (place_forward.pc code 1266) 0 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_r32_effect_exact_data (place_forward.pc code 1266) 0 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f6 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 67) f6 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1267) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b209 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 206, RegMap.args [(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 210, RegMap.args [(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))

theorem last_b209 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1267)
      [0x0F, 0x8E, 0x7A, 0xFF, 0xFF, 0xFF] (t_b209 place_forward) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x7A, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_forward.pc code 1267) 14 0xffffff7a))
    (fun _ => (jcc_rel32_effect_exact (place_forward.pc code 1267) 14 0xffffff7a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 69) r7 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 206) (fall := place_forward.blockAddr code 210) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b210_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 1268) (ForAllInputs (DataStorePre (π.pc code 1268) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 1268) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 1268) 0 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b210_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 210)) (place_forward.pc code 1268)
      [0x89, 0x44, 0x24, 0x2C] (o_b210_0 place_forward)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1269) := by
  have f0 := (spec_8944242C (place_forward.pc code 1268)).facts
  have r0 := (spec_8944242C (place_forward.pc code 1268)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1269) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b210_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 1269) (leaR64Effect (π.pc code 1269) 0 (.abs (some 7) 2 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 1269) (fun s => s.RIP = (π.pc code 1269)) (leaR64Effect (π.pc code 1269) 0 (.abs (some 7) 2 0x0)) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b210_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1269)
      [0x48, 0x8D, 0x04, 0xBD, 0x00, 0x00, 0x00, 0x00] (o_b210_1 place_forward)
      rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1270) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1269) (fun s => s.RIP = (place_forward.pc code 1269)) (leaR64Effect (place_forward.pc code 1269) 0 (.abs (some 7) 2 0x0))
      [.gpr 7] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_forward.pc code 1269) 0 (.abs (some 7) 2 0x0)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x04, 0xBD, 0x00, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_forward.pc code 1269) 0x48 (by kernel_decide) 0 (.abs (some 7) 2 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_forward.pc code 1269) 0x48 (by kernel_decide) 0 (.abs (some 7) 2 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1270) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b210_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 1270) (ForAllInputs (DataStorePre (π.pc code 1270) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((π.pc code 1270) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 1270) 0 (.sib 4 none 0 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[56, 4]
    (.nil)

theorem instr_b210_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1270)
      [0x48, 0x89, 0x84, 0x24, 0xC8, 0x00, 0x00, 0x00] (o_b210_2 place_forward)
      rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1271) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1270) (ForAllInputs (DataStorePre (place_forward.pc code 1270) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((place_forward.pc code 1270) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (place_forward.pc code 1270) 0 (.sib 4 none 0 (.d32 0xc8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_forward.pc code 1270) 0 (.sib 4 none 0 (.d32 0xc8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x84, 0x24, 0xC8, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_forward.pc code 1270) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_forward.pc code 1270) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0xc8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1271) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b210 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 27, RegMap.args [(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b210 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1271)
      [0xE9, 0x3B, 0xEE, 0xFF, 0xFF] (t_b210 place_forward) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x3B, 0xEE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_forward.pc code 1271) 0xffffee3b (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_forward.pc code 1271) 0xffffee3b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_forward.blockAddr code 27) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b211_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1272) (movR32R32Effect (π.pc code 1272) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 1272) (fun s => s.RIP = (π.pc code 1272)) (movR32R32Effect (π.pc code 1272) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b211_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 211)) (place_forward.pc code 1272)
      [0x44, 0x89, 0xE2] (o_b211_0 place_forward)
      rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1273) := by
  have f0 := (spec_4489E2 (place_forward.pc code 1272)).facts
  have r0 := (spec_4489E2 (place_forward.pc code 1272)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1273) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b211_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1273) (xorR32R32Effect (π.pc code 1273) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1273) (fun s => s.RIP = (π.pc code 1273)) (xorR32R32Effect (π.pc code 1273) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b211_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1273)
      [0x31, 0xC0] (o_b211_1 place_forward)
      rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1274) := by
  have f1 := (spec_31C0 (place_forward.pc code 1273)).facts
  have r1 := (spec_31C0 (place_forward.pc code 1273)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1274) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b211_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1274) (xorR32R32Effect (π.pc code 1274) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1274) (fun s => s.RIP = (π.pc code 1274)) (xorR32R32Effect (π.pc code 1274) 2 1 1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b211_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1274)
      [0x31, 0xC9] (o_b211_2 place_forward)
      rmap%[(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1275) := by
  have f2 := (spec_31C9 (place_forward.pc code 1274)).facts
  have r2 := (spec_31C9 (place_forward.pc code 1274)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1275) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b211 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 127, RegMap.args [(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)

theorem last_b211 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1275)
      [0xE9, 0x59, 0xF8, 0xFF, 0xFF] (t_b211 place_forward) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x59, 0xF8, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_forward.pc code 1275) 0xfffff859 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_forward.pc code 1275) 0xfffff859 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_forward.blockAddr code 127) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b212_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1276) (movssXmmM32Effect (π.pc code 1276) 5 0 (.base 14 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14] []) (.reg (.xmm 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 1276) (ForAllInputs (DataLoadPre (π.pc code 1276) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 1276) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 1276) 5 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b212_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 212)) (place_forward.pc code 1276)
      [0xF3, 0x41, 0x0F, 0x10, 0x06] (o_b212_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1277) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1276) (ForAllInputs (DataLoadPre (place_forward.pc code 1276) (fun s => AddrMode.addr (.base 14 .none) s ((place_forward.pc code 1276) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (place_forward.pc code 1276) 5 0 (.base 14 .none))
      [.gpr 14] [] [.xmm 0, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 1276) 5 0 (.base 14 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x41, 0x0F, 0x10, 0x06]) f0
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 1276) 0x41 (by kernel_decide) 0 (.base 14 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 1276) 0x41 (by kernel_decide) 0 (.base 14 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1277) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b212_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1277) (pxorXmmXmmEffect (π.pc code 1277) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 1277) (fun s => s.RIP = (π.pc code 1277)) (pxorXmmXmmEffect (π.pc code 1277) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b212_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1277)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b212_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1278) := by
  have f1 := (spec_660FEFC9 (place_forward.pc code 1277)).facts
  have r1 := (spec_660FEFC9 (place_forward.pc code 1277)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1278) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b212_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1278) (xorR32R32Effect (π.pc code 1278) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1278) (fun s => s.RIP = (π.pc code 1278)) (xorR32R32Effect (π.pc code 1278) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b212_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1278)
      [0x31, 0xC0] (o_b212_2 place_forward)
      rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1279) := by
  have f2 := (spec_31C0 (place_forward.pc code 1278)).facts
  have r2 := (spec_31C0 (place_forward.pc code 1278)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1279) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b212_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1279) (xorR32R32Effect (π.pc code 1279) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 1279) (fun s => s.RIP = (π.pc code 1279)) (xorR32R32Effect (π.pc code 1279) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b212_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1279)
      [0x31, 0xD2] (o_b212_3 place_forward)
      rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1280) := by
  have f3 := (spec_31D2 (place_forward.pc code 1279)).facts
  have r3 := (spec_31D2 (place_forward.pc code 1279)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1280) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.forward
