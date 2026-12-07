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

private theorem spec_4489E1 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xE1] (fun s => s.RIP = p) (movR32R32Effect p 3 1 12)
      [.gpr 12] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xE1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xe1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xe1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 1 12).facts pre_rip)

private theorem spec_448B842488000000 (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s (p + BitVec.ofNat 64 8)) 4)) (movR32M32Effect p 8 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 4] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.sib 4 none 0 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.sib 4 none 0 (.d32 0x88))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B742470 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x74, 0x24, 0x70] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 6 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 4] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x74, 0x24, 0x70]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 6 (.sib 4 none 0 (.d8 0x70))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4C01FA (p : BitVec 64) :
    EngineSpec p [0x4C, 0x01, 0xFA] (fun s => s.RIP = p) (addR64R64Effect p 2 15)
      [.gpr 2, .gpr 15] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xFA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4c 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4c 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 2 15).facts pre_rip)

private theorem spec_4889EF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xEF] (fun s => s.RIP = p) (movR64R64Effect p 7 5)
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xEF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 5).facts pre_rip)

private theorem spec_4585E4 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xE4] (fun s => s.RIP = p) (testR32R32Effect p 3 12 12)
      [.gpr 12, .gpr 12] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xE4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 12 12).facts pre_rip)

private theorem spec_448B4C2408 (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x4C, 0x24, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (p + BitVec.ofNat 64 5)) 4)) (movR32M32Effect p 9 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x4C, 0x24, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 9 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_660FEFE4 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xE4] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 4 4)
      [.xmm 4, .xmm 4] [] [.xmm 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xE4]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xe4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xe4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 4 4).facts pre_rip)

private theorem spec_4489CB (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xCB] (fun s => s.RIP = p) (movR32R32Effect p 3 3 9)
      [.gpr 9] [] [.reg 3, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xCB]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xcb (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xcb (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 3 9).facts pre_rip)

private theorem spec_F30F11642408 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s (p + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect p 6 4 (.sib 4 none 0 (.d8 0x8)))
      [.xmm 4, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movss_m32_xmm_effect_step_data p 4 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movss_m32_xmm_effect_exact_data p 4 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movssM32XmmEffect_footprint p 6 4 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_0F1F4000 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x1F, 0x40, 0x00] (fun s => s.RIP = p) (fun _ => nopEffect p 4)
      [] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x1F, 0x40, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step p [] (by kernel_decide) (by kernel_decide) (.base 0 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact p [] (by kernel_decide) (by kernel_decide) (.base 0 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((nopEffect_footprint p 4).facts pre_rip)

private theorem spec_660FEFC9 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC9] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 1 1).facts pre_rip)

private theorem spec_99 (p : BitVec 64) :
    EngineSpec p [0x99] (fun s => s.RIP = p) (cdqEffect p 1)
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x99]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdq_effect_step p) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdq_effect_exact p) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqEffect_footprint p 1).facts pre_rip)

private theorem spec_4C89FE (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xFE] (fun s => s.RIP = p) (movR64R64Effect p 6 15)
      [.gpr 15] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 6 15).facts pre_rip)

private theorem spec_0F28C8 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x28, 0xC8] (fun s => s.RIP = p) (movapsXmmXmmEffect p 3 1 0)
      [.xmm 0] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step p 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact p 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapsXmmXmmEffect_footprint p 3 1 0).facts pre_rip)

private theorem spec_0F28FC (p : BitVec 64) :
    EngineSpec p [0x0F, 0x28, 0xFC] (fun s => s.RIP = p) (movapsXmmXmmEffect p 3 7 4)
      [.xmm 4] [] [.xmm 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xFC]) ?f
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step p 0xfc (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact p 0xfc (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapsXmmXmmEffect_footprint p 3 7 4).facts pre_rip)

private theorem spec_0F28CD (p : BitVec 64) :
    EngineSpec p [0x0F, 0x28, 0xCD] (fun s => s.RIP = p) (movapsXmmXmmEffect p 3 1 5)
      [.xmm 5] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xCD]) ?f
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step p 0xcd (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact p 0xcd (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapsXmmXmmEffect_footprint p 3 1 5).facts pre_rip)

private theorem spec_F30F59FE (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x59, 0xFE] (FpMasked (fun s => s.RIP = p)) (mulssXmmXmmEffect p 4 7 6)
      [.xmm 7, .xmm 6, .mxcsr] [] [.mxcsr, .xmm 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step p 0xfe (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact p 0xfe (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulssXmmXmmEffect_footprint p 4 7 6).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F30F59C8 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x59, 0xC8] (FpMasked (fun s => s.RIP = p)) (mulssXmmXmmEffect p 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step p 0xc8 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact p 0xc8 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulssXmmXmmEffect_footprint p 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F30F59F5 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x59, 0xF5] (FpMasked (fun s => s.RIP = p)) (mulssXmmXmmEffect p 4 6 5)
      [.xmm 6, .xmm 5, .mxcsr] [] [.mxcsr, .xmm 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xF5]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step p 0xf5 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact p 0xf5 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulssXmmXmmEffect_footprint p 4 6 5).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F30F59C4 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x59, 0xC4] (FpMasked (fun s => s.RIP = p)) (mulssXmmXmmEffect p 4 0 4)
      [.xmm 0, .xmm 4, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step p 0xc4 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact p 0xc4 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulssXmmXmmEffect_footprint p 4 0 4).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F30F5CCF (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x5C, 0xCF] (FpMasked (fun s => s.RIP = p)) (subssXmmXmmEffect p 4 1 7)
      [.xmm 1, .xmm 7, .mxcsr] [] [.mxcsr, .xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5C, 0xCF]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (subss_xmm_xmm_effect_step p 0xcf (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (subss_xmm_xmm_effect_exact p 0xcf (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subssXmmXmmEffect_footprint p 4 1 7).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_F30F58C6 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x58, 0xC6] (FpMasked (fun s => s.RIP = p)) (addssXmmXmmEffect p 4 0 6)
      [.xmm 0, .xmm 6, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x58, 0xC6]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (addss_xmm_xmm_effect_step p 0xc6 (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (addss_xmm_xmm_effect_exact p 0xc6 (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addssXmmXmmEffect_footprint p 4 0 6).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_0F14C8 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x14, 0xC8] (fun s => s.RIP = p) (unpcklpsXmmXmmEffect p 3 1 0)
      [.xmm 1, .xmm 0] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x14, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_sse (unpcklps_xmm_xmm_effect_step p 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (unpcklps_xmm_xmm_effect_exact p 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((unpcklpsXmmXmmEffect_footprint p 3 1 0).facts pre_rip)

noncomputable def o_b29_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 240) (movR64M64Effect (π.pc code 240) 2 (.base 13 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 240) (ForAllInputs (DataLoadPre (π.pc code 240) (fun s => AddrMode.addr (.base 13 (.d8 0x48)) s ((π.pc code 240) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 240) 2 (.base 13 (.d8 0x48))) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b29_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 240)
      [0x49, 0x8B, 0x55, 0x48] (o_b29_1 place_forward)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 241) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 240) (ForAllInputs (DataLoadPre (place_forward.pc code 240) (fun s => AddrMode.addr (.base 13 (.d8 0x48)) s ((place_forward.pc code 240) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_forward.pc code 240) 2 (.base 13 (.d8 0x48)))
      [.gpr 13] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place_forward.pc code 240) 2 (.base 13 (.d8 0x48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0x55, 0x48]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_forward.pc code 240) 0x49 (by kernel_decide) 2 (.base 13 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_forward.pc code 240) 0x49 (by kernel_decide) 2 (.base 13 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 241) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 241) (movR32R32Effect (π.pc code 241) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movR32R32Effect (π.pc code 241) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b29_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 241)
      [0x44, 0x89, 0xE1] (o_b29_2 place_forward)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 242) := by
  have f2 := (spec_4489E1 (place_forward.pc code 241)).facts
  have r2 := (spec_4489E1 (place_forward.pc code 241)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 242) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 242) (movR32M32Effect (π.pc code 242) 8 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 242) (ForAllInputs (DataLoadPre (π.pc code 242) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 242) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 242) 8 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b29_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 242)
      [0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b29_3 place_forward)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 243) := by
  have f3 := (spec_448B842488000000 (place_forward.pc code 242)).facts
  have r3 := (spec_448B842488000000 (place_forward.pc code 242)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 243) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 243) (movR64M64Effect (π.pc code 243) 6 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 243) (ForAllInputs (DataLoadPre (π.pc code 243) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 243) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 243) 6 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b29_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 243)
      [0x48, 0x8B, 0x74, 0x24, 0x70] (o_b29_4 place_forward)
      rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 244) := by
  have f4 := (spec_488B742470 (place_forward.pc code 243)).facts
  have r4 := (spec_488B742470 (place_forward.pc code 243)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 244) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 244) (addR64R64Effect (π.pc code 244) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 15] []) (.reg (.gpr 2))) #v[57, 15]
    (.letOp (n := 66) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (addR64R64Effect (π.pc code 244) 2 15) (Reg.operands [.gpr 2, .gpr 15] [])) #v[57, 15]
    (.nil))

theorem instr_b29_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 244)
      [0x4C, 0x01, 0xFA] (o_b29_5 place_forward)
      rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 245) := by
  have f5 := (spec_4C01FA (place_forward.pc code 244)).facts
  have r5 := (spec_4C01FA (place_forward.pc code 244)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 245) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 245) (movR64R64Effect (π.pc code 245) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (movR64R64Effect (π.pc code 245) 7 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.nil))

theorem instr_b29_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 245)
      [0x48, 0x89, 0xEF] (o_b29_6 place_forward)
      rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 246) := by
  have f6 := (spec_4889EF (place_forward.pc code 245)).facts
  have r6 := (spec_4889EF (place_forward.pc code 245)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 246) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b29 (π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.out (π.pc code 246) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 247)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 246) (ForAllInputs (DataPushPre (π.pc code 246))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 247)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 247⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 59), (2, 65), (3, 3), (4, 69), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))

theorem last_b29 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 246)
      [0xE8, 0xE8, 0xF7, 0xFF, 0xFF] (t_b29 place_forward) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 246) (ForAllInputs (DataPushPre (place_forward.pc code 246))) (callEffect (fun _ => (place_forward.sym "matmul")) (place_forward.pc code 247))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_forward.pc code 246) (place_forward.sym "matmul") (place_forward.pc code 247)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xE8, 0xF7, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_forward.pc code 246) 0xfffff7e8 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_forward.pc code 246) 0xfffff7e8 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 69) (InstrLastInside.out (n := 69) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 69), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.sym "matmul") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 71) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b30_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 247) (addR64M64Effect (π.pc code 247) 15 (.base 13 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 13] []) (.reg (.gpr 15))) #v[15, 13]
    (.letOp (n := 56) (.exec (π.pc code 247) (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.base 13 (.d8 0x50)) s ((π.pc code 247) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 247) 15 (.base 13 (.d8 0x50))) (Reg.operands [.gpr 15, .gpr 13] [])) #v[15, 13]
    (.nil))

theorem instr_b30_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 30)) (place_forward.pc code 247)
      [0x4D, 0x03, 0x7D, 0x50] (o_b30_0 place_forward)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 248) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 247) (ForAllInputs (DataLoadPre (place_forward.pc code 247) (fun s => AddrMode.addr (.base 13 (.d8 0x50)) s ((place_forward.pc code 247) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (place_forward.pc code 247) 15 (.base 13 (.d8 0x50)))
      [.gpr 15, .gpr 13] [] [.reg 15, .flags, .rip] :=
    ((addR64M64Effect_footprint (place_forward.pc code 247) 15 (.base 13 (.d8 0x50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x03, 0x7D, 0x50]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_r64_m64_effect_step_data (place_forward.pc code 247) 0x4d (by kernel_decide) 7 (.base 13 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_r64_m64_effect_exact_data (place_forward.pc code 247) 0x4d (by kernel_decide) 7 (.base 13 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 248) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b30_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 248) (movR64M64Effect (π.pc code 248) 6 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 248) (ForAllInputs (DataLoadPre (π.pc code 248) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 248) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 248) 6 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b30_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 248)
      [0x48, 0x8B, 0x74, 0x24, 0x70] (o_b30_1 place_forward)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 249) := by
  have f1 := (spec_488B742470 (place_forward.pc code 248)).facts
  have r1 := (spec_488B742470 (place_forward.pc code 248)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 249) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b30_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 249) (movR32R32Effect (π.pc code 249) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (movR32R32Effect (π.pc code 249) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b30_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 249)
      [0x44, 0x89, 0xE1] (o_b30_2 place_forward)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 250) := by
  have f2 := (spec_4489E1 (place_forward.pc code 249)).facts
  have r2 := (spec_4489E1 (place_forward.pc code 249)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 250) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b30_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 250) (movR64M64Effect (π.pc code 250) 7 (.base 13 (.d32 0xe0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 62) (.exec (π.pc code 250) (ForAllInputs (DataLoadPre (π.pc code 250) (fun s => AddrMode.addr (.base 13 (.d32 0xe0)) s ((π.pc code 250) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 250) 7 (.base 13 (.d32 0xe0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b30_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 250)
      [0x49, 0x8B, 0xBD, 0xE0, 0x00, 0x00, 0x00] (o_b30_3 place_forward)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 251) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 250) (ForAllInputs (DataLoadPre (place_forward.pc code 250) (fun s => AddrMode.addr (.base 13 (.d32 0xe0)) s ((place_forward.pc code 250) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_forward.pc code 250) 7 (.base 13 (.d32 0xe0)))
      [.gpr 13] [] [.reg 7, .rip] :=
    ((movR64M64Effect_footprint (place_forward.pc code 250) 7 (.base 13 (.d32 0xe0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0xBD, 0xE0, 0x00, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_forward.pc code 250) 0x49 (by kernel_decide) 7 (.base 13 (.d32 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_forward.pc code 250) 0x49 (by kernel_decide) 7 (.base 13 (.d32 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 251) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b30_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 251) (movR32M32Effect (π.pc code 251) 8 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 251) (ForAllInputs (DataLoadPre (π.pc code 251) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 251) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 251) 8 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b30_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 251)
      [0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b30_4 place_forward)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 252) := by
  have f4 := (spec_448B842488000000 (place_forward.pc code 251)).facts
  have r4 := (spec_448B842488000000 (place_forward.pc code 251)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 252) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b30_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 252) (movR64R64Effect (π.pc code 252) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 252) (fun s => s.RIP = (π.pc code 252)) (movR64R64Effect (π.pc code 252) 2 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.nil))

theorem instr_b30_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 252)
      [0x4C, 0x89, 0xFA] (o_b30_5 place_forward)
      rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 253) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 252) (fun s => s.RIP = (place_forward.pc code 252)) (movR64R64Effect (place_forward.pc code 252) 2 15)
      [.gpr 15] [] [.reg 2, .rip] :=
    ((movR64R64Effect_footprint (place_forward.pc code 252) 2 15).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFA]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_forward.pc code 252) 0x4c 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_forward.pc code 252) 0x4c 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 253) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b30 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 253) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 254)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 253) (ForAllInputs (DataPushPre (π.pc code 253))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 254)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 254⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 59), (2, 65), (3, 3), (4, 67), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))

theorem last_b30 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 253)
      [0xE8, 0xC5, 0xF7, 0xFF, 0xFF] (t_b30 place_forward) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 253) (ForAllInputs (DataPushPre (place_forward.pc code 253))) (callEffect (fun _ => (place_forward.sym "matmul")) (place_forward.pc code 254))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_forward.pc code 253) (place_forward.sym "matmul") (place_forward.pc code 254)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xC5, 0xF7, 0xFF, 0xFF]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_forward.pc code 253) 0xfffff7c5 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_forward.pc code 253) 0xfffff7c5 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 59), (2, 65), (3, 3), (4, 67), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.sym "matmul") f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 69) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b31_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 254) (testR32R32Effect (π.pc code 254) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.out (π.pc code 254) (testR32R32Effect (π.pc code 254) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 254) (testR32R32Effect (π.pc code 254) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (testR32R32Effect (π.pc code 254) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.nil))))

theorem instr_b31_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 31)) (place_forward.pc code 254)
      [0x45, 0x85, 0xE4] (o_b31_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 255) := by
  have f0 := (spec_4585E4 (place_forward.pc code 254)).facts
  have r0 := (spec_4585E4 (place_forward.pc code 254)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 255) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b31_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 255) (movR32M32Effect (π.pc code 255) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 255) (ForAllInputs (DataLoadPre (π.pc code 255) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 255) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 255) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b31_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 255)
      [0x44, 0x8B, 0x4C, 0x24, 0x08] (o_b31_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 256) := by
  have f1 := (spec_448B4C2408 (place_forward.pc code 255)).facts
  have r1 := (spec_448B4C2408 (place_forward.pc code 255)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 256) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b31 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 41, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 32, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b31 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 256)
      [0x0F, 0x8E, 0x5C, 0x01, 0x00, 0x00] (t_b31 place_forward) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x5C, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_forward.pc code 256) 14 0x15c))
    (fun _ => (jcc_rel32_effect_exact (place_forward.pc code 256) 14 0x15c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 41) (fall := place_forward.blockAddr code 32) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b32_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 257) (pxorXmmXmmEffect (π.pc code 257) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[27, 27]
    (.letOp (n := 56) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (pxorXmmXmmEffect (π.pc code 257) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[27, 27]
    (.nil))

theorem instr_b32_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 32)) (place_forward.pc code 257)
      [0x66, 0x0F, 0xEF, 0xE4] (o_b32_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 258) := by
  have f0 := (spec_660FEFE4 (place_forward.pc code 257)).facts
  have r0 := (spec_660FEFE4 (place_forward.pc code 257)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 258) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 258) (movssXmmM32Effect (π.pc code 258) 8 2 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 258) (ForAllInputs (DataLoadPre (π.pc code 258) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 258) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 258) 8 2 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b32_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 258)
      [0xF3, 0x0F, 0x10, 0x15, 0x8B, 0x08, 0x01, 0x00] (o_b32_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 259) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 258) (ForAllInputs (DataLoadPre (place_forward.pc code 258) (fun s => AddrMode.addr (.rip (place_forward.rel32 code 7)) s ((place_forward.pc code 258) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (place_forward.pc code 258) 8 2 (.rip (place_forward.rel32 code 7)))
      [] [] [.xmm 2, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 258) 8 2 (.rip (place_forward.rel32 code 7))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x15, 0x8B, 0x08, 0x01, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 258) 2 (.rip (place_forward.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 258) 2 (.rip (place_forward.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 259) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 259) (ForAllInputs (DataStorePre (π.pc code 259) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 259) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 259) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.nil)

theorem instr_b32_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 259)
      [0x4C, 0x89, 0x74, 0x24, 0x40] (o_b32_2 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 260) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 259) (ForAllInputs (DataStorePre (place_forward.pc code 259) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_forward.pc code 259) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_forward.pc code 259) 14 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 14, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_forward.pc code 259) 14 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x74, 0x24, 0x40]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_forward.pc code 259) 0x4c (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_forward.pc code 259) 0x4c (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 260) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b32_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 260) (xorR32R32Effect (π.pc code 260) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (xorR32R32Effect (π.pc code 260) 3 13 13) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b32_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 260)
      [0x45, 0x31, 0xED] (o_b32_3 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 261) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 260) (fun s => s.RIP = (place_forward.pc code 260)) (xorR32R32Effect (place_forward.pc code 260) 3 13 13)
      [] [] [.reg 13, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place_forward.pc code 260) 3 13).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xED]) f3
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place_forward.pc code 260) 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place_forward.pc code 260) 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 261) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 261) (cvtsi2ssXmmR32Effect (π.pc code 261) 5 4 9) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .gpr 9, .mxcsr] []) (.reg (.mxcsr))) #v[55, 9, 39]
    (.letOp (n := 63) (.out (π.pc code 261) (cvtsi2ssXmmR32Effect (π.pc code 261) 5 4 9) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .gpr 9, .mxcsr] []) (.reg (.xmm 4))) #v[55, 9, 39]
    (.letOp (n := 64) (.exec (π.pc code 261) (FpMasked (fun s => s.RIP = (π.pc code 261))) (cvtsi2ssXmmR32Effect (π.pc code 261) 5 4 9) (Reg.operands [.xmm 4, .gpr 9, .mxcsr] [])) #v[55, 9, 39]
    (.nil)))

theorem instr_b32_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 261)
      [0xF3, 0x41, 0x0F, 0x2A, 0xE1] (o_b32_4 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 262) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 261) (FpMasked (fun s => s.RIP = (place_forward.pc code 261))) (cvtsi2ssXmmR32Effect (place_forward.pc code 261) 5 4 9)
      [.xmm 4, .gpr 9, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((cvtsi2ssXmmR32Effect_footprint (place_forward.pc code 261) 5 4 9).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x41, 0x0F, 0x2A, 0xE1]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (cvtsi2ss_xmm_r32_rex_effect_step (place_forward.pc code 261) 0x41 (by kernel_decide) 0xe1 (by kernel_decide)) cvtsi2ssXmmR32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (cvtsi2ss_xmm_r32_rex_effect_exact (place_forward.pc code 261) 0x41 (by kernel_decide) 0xe1 (by kernel_decide)) cvtsi2ssXmmR32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f4 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 262) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 262) (movR64R64Effect (π.pc code 262) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 3] []) (.reg (.gpr 14))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64R64Effect (π.pc code 262) 14 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b32_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 262)
      [0x49, 0x89, 0xDE] (o_b32_5 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 263) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 262) (fun s => s.RIP = (place_forward.pc code 262)) (movR64R64Effect (place_forward.pc code 262) 14 3)
      [.gpr 3] [] [.reg 14, .rip] :=
    ((movR64R64Effect_footprint (place_forward.pc code 262) 14 3).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xDE]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_forward.pc code 262) 0x49 0xde (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_forward.pc code 262) 0x49 0xde (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 263) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 263) (leaR64Effect (π.pc code 263) 15 (.sib 4 none 0 (.d32 0x128))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (leaR64Effect (π.pc code 263) 15 (.sib 4 none 0 (.d32 0x128))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b32_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 263)
      [0x4C, 0x8D, 0xBC, 0x24, 0x28, 0x01, 0x00, 0x00] (o_b32_6 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 264) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 263) (fun s => s.RIP = (place_forward.pc code 263)) (leaR64Effect (place_forward.pc code 263) 15 (.sib 4 none 0 (.d32 0x128)))
      [.gpr 4] [] [.reg 15, .rip] :=
    ((leaR64Effect_footprint (place_forward.pc code 263) 15 (.sib 4 none 0 (.d32 0x128))).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0xBC, 0x24, 0x28, 0x01, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_forward.pc code 263) 0x4c (by kernel_decide) 7 (.sib 4 none 0 (.d32 0x128)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_forward.pc code 263) 0x4c (by kernel_decide) 7 (.sib 4 none 0 (.d32 0x128)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 264) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 264) (movR32R32Effect (π.pc code 264) 3 3 9) (EffectPart.reads (.reg (.gpr 3)) [.gpr 9] []) (.reg (.gpr 3))) #v[9]
    (.letOp (n := 70) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (movR32R32Effect (π.pc code 264) 3 3 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b32_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 264)
      [0x44, 0x89, 0xCB] (o_b32_7 place_forward)
      rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 265) := by
  have f7 := (spec_4489CB (place_forward.pc code 264)).facts
  have r7 := (spec_4489CB (place_forward.pc code 264)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 265) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 265) (ForAllInputs (DataStorePre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 265) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 265) 6 2 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[57, 4]
    (.nil)

theorem instr_b32_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 265)
      [0xF3, 0x0F, 0x11, 0x54, 0x24, 0x20] (o_b32_8 place_forward)
      rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 266) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 265) (ForAllInputs (DataStorePre (place_forward.pc code 265) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((place_forward.pc code 265) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (place_forward.pc code 265) 6 2 (.sib 4 none 0 (.d8 0x20)))
      [.xmm 2, .gpr 4] [] [.rip] :=
    ((movssM32XmmEffect_footprint (place_forward.pc code 265) 6 2 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x11, 0x54, 0x24, 0x20]) f8
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movss_m32_xmm_effect_step_data (place_forward.pc code 265) 2 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movss_m32_xmm_effect_exact_data (place_forward.pc code 265) 2 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 266) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b32_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 266) (ForAllInputs (DataStorePre (π.pc code 266) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 266) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 266) 6 4 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 4, .gpr 4] [])) #v[63, 4]
    (.nil)

theorem instr_b32_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 266)
      [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08] (o_b32_9 place_forward)
      rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 267) := by
  have f9 := (spec_F30F11642408 (place_forward.pc code 266)).facts
  have r9 := (spec_F30F11642408 (place_forward.pc code 266)).run cm blockCode
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 267) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b32_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 267) (pxorXmmXmmEffect (π.pc code 267) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[63, 63]
    (.letOp (n := 74) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (pxorXmmXmmEffect (π.pc code 267) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[63, 63]
    (.nil))

theorem instr_b32_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 267)
      [0x66, 0x0F, 0xEF, 0xE4] (o_b32_10 place_forward)
      rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 73), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 268) := by
  have f10 := (spec_660FEFE4 (place_forward.pc code 267)).facts
  have r10 := (spec_660FEFE4 (place_forward.pc code 267)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f10 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 73), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 268) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 268) (cvtsi2ssXmmM32Effect (π.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[73, 62, 4]
    (.letOp (n := 76) (.out (π.pc code 268) (cvtsi2ssXmmM32Effect (π.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .mxcsr, .gpr 4] []) (.reg (.xmm 4))) #v[73, 62, 4]
    (.letOp (n := 77) (.exec (π.pc code 268) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 268) + BitVec.ofNat 64 6)) 4))) (cvtsi2ssXmmM32Effect (π.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.xmm 4, .mxcsr, .gpr 4] [])) #v[73, 62, 4]
    (.nil)))

theorem instr_b32_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 73), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 268)
      [0xF3, 0x0F, 0x2A, 0x64, 0x24, 0x4C] (o_b32_11 place_forward)
      rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 269) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 268) (FpMasked (ForAllInputs (DataLoadPre (place_forward.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((place_forward.pc code 268) + BitVec.ofNat 64 6)) 4))) (cvtsi2ssXmmM32Effect (place_forward.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c)))
      [.xmm 4, .mxcsr, .gpr 4] [] [.mxcsr, .xmm 4, .rip] :=
    ((cvtsi2ssXmmM32Effect_footprint (place_forward.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x2A, 0x64, 0x24, 0x4C]) f11
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (cvtsi2ss_xmm_m32_effect_step_data (place_forward.pc code 268) 4 (.sib 4 none 0 (.d8 0x4c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2ssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (cvtsi2ss_xmm_m32_effect_exact_data (place_forward.pc code 268) 4 (.sib 4 none 0 (.d8 0x4c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2ssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f11 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f11 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 269) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b32_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 79 :=
  .letOp (n := 78) (.exec (π.pc code 269) (ForAllInputs (DataStorePre (π.pc code 269) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 269) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 269) 6 4 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 4, .gpr 4] [])) #v[76, 4]
    (.nil)

theorem instr_b32_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 269)
      [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x18] (o_b32_12 place_forward)
      rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 270) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 269) (ForAllInputs (DataStorePre (place_forward.pc code 269) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place_forward.pc code 269) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (place_forward.pc code 269) 6 4 (.sib 4 none 0 (.d8 0x18)))
      [.xmm 4, .gpr 4] [] [.rip] :=
    ((movssM32XmmEffect_footprint (place_forward.pc code 269) 6 4 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x11, 0x64, 0x24, 0x18]) f12
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movss_m32_xmm_effect_step_data (place_forward.pc code 269) 4 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movss_m32_xmm_effect_exact_data (place_forward.pc code 269) 4 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 78) (InstrInsideOn.exec (n := 78) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 270) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b32 (π : Placement) : Body LinuxUser.KernelData 79 :=
  .letOp (n := 79) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (fun _ => nopEffect (π.pc code 270) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 33, RegMap.args [(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))

theorem last_b32 (cm blockCode : CodeMap) :
    InstrLast (n := 79) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 270)
      [0x0F, 0x1F, 0x40, 0x00] (t_b32 place_forward) := by
  have f13 := (spec_0F1F4000 (place_forward.pc code 270)).facts
  have r13 := (spec_0F1F4000 (place_forward.pc code 270)).run cm blockCode
  exact InstrLast.ofInside (n := 79) (InstrLastInside.exec (n := 79) (ρ' := rmap%[(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_forward.pc code 271)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 80) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b33_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 271) (movR32R32Effect (π.pc code 271) 3 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (movR32R32Effect (π.pc code 271) 3 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b33_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 33)) (place_forward.pc code 271)
      [0x44, 0x89, 0xE8] (o_b33_0 place_forward)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 272) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 271) (fun s => s.RIP = (place_forward.pc code 271)) (movR32R32Effect (place_forward.pc code 271) 3 0 13)
      [.gpr 13] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_forward.pc code 271) 3 0 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xE8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_forward.pc code 271) 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_forward.pc code 271) 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 272) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 272) (movssXmmM32Effect (π.pc code 272) 8 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 272) (ForAllInputs (DataLoadPre (π.pc code 272) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 272) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 272) 8 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b33_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 272)
      [0xF3, 0x0F, 0x10, 0x05, 0xED, 0x07, 0x01, 0x00] (o_b33_1 place_forward)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 273) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 272) (ForAllInputs (DataLoadPre (place_forward.pc code 272) (fun s => AddrMode.addr (.rip (place_forward.rel32 code 8)) s ((place_forward.pc code 272) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (place_forward.pc code 272) 8 0 (.rip (place_forward.rel32 code 8)))
      [] [] [.xmm 0, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 272) 8 0 (.rip (place_forward.rel32 code 8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x05, 0xED, 0x07, 0x01, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 272) 0 (.rip (place_forward.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 272) 0 (.rip (place_forward.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 273) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 273) (pxorXmmXmmEffect (π.pc code 273) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (pxorXmmXmmEffect (π.pc code 273) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b33_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 273)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b33_2 place_forward)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 274) := by
  have f2 := (spec_660FEFC9 (place_forward.pc code 273)).facts
  have r2 := (spec_660FEFC9 (place_forward.pc code 273)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 274) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 274) (cdqEffect (π.pc code 274) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (cdqEffect (π.pc code 274) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b33_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 274)
      [0x99] (o_b33_3 place_forward)
      rmap%[(0, 55), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 275) := by
  have f3 := (spec_99 (place_forward.pc code 274)).facts
  have r3 := (spec_99 (place_forward.pc code 274)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 275) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 275) (idivR32Effect (π.pc code 275) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[3, 61, 55]
    (.letOp (n := 64) (.out (π.pc code 275) (idivR32Effect (π.pc code 275) 2 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[3, 61, 55]
    (.letOp (n := 65) (.exec (π.pc code 275) (DivPre (fun s => s.RIP = (π.pc code 275)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 3 : Operand 32).read s))) (idivR32Effect (π.pc code 275) 2 3) (Reg.operands [.gpr 3, .gpr 2, .gpr 0] [])) #v[3, 61, 55]
    (.nil)))

theorem instr_b33_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 275)
      [0xF7, 0xFB] (o_b33_4 place_forward)
      rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 276) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 275) (DivPre (fun s => s.RIP = (place_forward.pc code 275)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 3 : Operand 32).read s))) (idivR32Effect (place_forward.pc code 275) 2 3)
      [.gpr 3, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] :=
    ((idivR32Effect_footprint (place_forward.pc code 275) 2 3).facts (DivPre.of_stateOf pre_rip (by lift_reads)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xFB]) f4
    (fun tsc pf => (StepEffectAt.of_model (idiv_r32_effect_step (place_forward.pc code 275) 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (idiv_r32_effect_exact (place_forward.pc code 275) 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 276) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 276) (cvtsi2ssXmmR32Effect (π.pc code 276) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 2, .mxcsr] []) (.reg (.mxcsr))) #v[59, 63, 39]
    (.letOp (n := 67) (.out (π.pc code 276) (cvtsi2ssXmmR32Effect (π.pc code 276) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 2, .mxcsr] []) (.reg (.xmm 1))) #v[59, 63, 39]
    (.letOp (n := 68) (.exec (π.pc code 276) (FpMasked (fun s => s.RIP = (π.pc code 276))) (cvtsi2ssXmmR32Effect (π.pc code 276) 4 1 2) (Reg.operands [.xmm 1, .gpr 2, .mxcsr] [])) #v[59, 63, 39]
    (.nil)))

theorem instr_b33_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 276)
      [0xF3, 0x0F, 0x2A, 0xCA] (o_b33_5 place_forward)
      rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 277) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 276) (FpMasked (fun s => s.RIP = (place_forward.pc code 276))) (cvtsi2ssXmmR32Effect (place_forward.pc code 276) 4 1 2)
      [.xmm 1, .gpr 2, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((cvtsi2ssXmmR32Effect_footprint (place_forward.pc code 276) 4 1 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x2A, 0xCA]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (cvtsi2ss_xmm_r32_effect_step (place_forward.pc code 276) 0xca (by kernel_decide)) cvtsi2ssXmmR32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (cvtsi2ss_xmm_r32_effect_exact (place_forward.pc code 276) 0xca (by kernel_decide)) cvtsi2ssXmmR32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 277) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b33_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 277) (divssXmmM32Effect (π.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[67, 66, 4]
    (.letOp (n := 70) (.out (π.pc code 277) (divssXmmM32Effect (π.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.xmm 1))) #v[67, 66, 4]
    (.letOp (n := 71) (.exec (π.pc code 277) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 277) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 277) + BitVec.ofNat 64 6)) 4))) (divssXmmM32Effect (π.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .mxcsr, .gpr 4] [])) #v[67, 66, 4]
    (.nil)))

theorem instr_b33_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 277)
      [0xF3, 0x0F, 0x5E, 0x4C, 0x24, 0x08] (o_b33_6 place_forward)
      rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 278) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 277) (FpMasked (ForAllInputs (DataLoadPre (place_forward.pc code 277) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place_forward.pc code 277) + BitVec.ofNat 64 6)) 4))) (divssXmmM32Effect (place_forward.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8)))
      [.xmm 1, .mxcsr, .gpr 4] [] [.mxcsr, .xmm 1, .rip] :=
    ((divssXmmM32Effect_footprint (place_forward.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5E, 0x4C, 0x24, 0x08]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (divss_xmm_m32_effect_step_data (place_forward.pc code 277) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) divssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (divss_xmm_m32_effect_exact_data (place_forward.pc code 277) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) divssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f6 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 278) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b33 (π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.out (π.pc code 278) (callEffect (fun _ => (π.sym "powf")) (π.pc code 279)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 278) (ForAllInputs (DataPushPre (π.pc code 278))) (callEffect (fun _ => (π.sym "powf")) (π.pc code 279)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.const ⟨64, π.pc code 279⟩) #v[]
    (.terminate (.call ⟨.fn "powf", RegMap.args [(0, 64), (1, 1), (2, 63), (3, 3), (4, 72), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ { target := .local 34, kept := #v[], arity := rfl, guard := some (Fin.last 74) }))))

theorem last_b33 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 278)
      [0xE8, 0x74, 0x4D, 0x00, 0x00] (t_b33 place_forward) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 278) (ForAllInputs (DataPushPre (place_forward.pc code 278))) (callEffect (fun _ => (place_forward.sym "powf")) (place_forward.pc code 279))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_forward.pc code 278) (place_forward.sym "powf") (place_forward.pc code 279)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x74, 0x4D, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_forward.pc code 278) 0x4d74 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_forward.pc code 278) 0x4d74 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 72) (InstrLastInside.out (n := 72) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 73) (ρ' := rmap%[(0, 64), (1, 1), (2, 63), (3, 3), (4, 72), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.sym "powf") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 74) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b34_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 279) (movR64R64Effect (π.pc code 279) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (movR64R64Effect (π.pc code 279) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b34_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 34)) (place_forward.pc code 279)
      [0x4C, 0x89, 0xFE] (o_b34_0 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 280) := by
  have f0 := (spec_4C89FE (place_forward.pc code 279)).facts
  have r0 := (spec_4C89FE (place_forward.pc code 279)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 280) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b34_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 280) (leaR64Effect (π.pc code 280) 7 (.sib 4 none 0 (.d32 0x12c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (leaR64Effect (π.pc code 280) 7 (.sib 4 none 0 (.d32 0x12c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b34_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 280)
      [0x48, 0x8D, 0xBC, 0x24, 0x2C, 0x01, 0x00, 0x00] (o_b34_1 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 281) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 280) (fun s => s.RIP = (place_forward.pc code 280)) (leaR64Effect (place_forward.pc code 280) 7 (.sib 4 none 0 (.d32 0x12c)))
      [.gpr 4] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place_forward.pc code 280) 7 (.sib 4 none 0 (.d32 0x12c))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0xBC, 0x24, 0x2C, 0x01, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_forward.pc code 280) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d32 0x12c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_forward.pc code 280) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d32 0x12c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 281) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b34_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 281) (movapsXmmXmmEffect (π.pc code 281) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 60) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (movapsXmmXmmEffect (π.pc code 281) 3 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b34_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 281)
      [0x0F, 0x28, 0xC8] (o_b34_2 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 282) := by
  have f2 := (spec_0F28C8 (place_forward.pc code 281)).facts
  have r2 := (spec_0F28C8 (place_forward.pc code 281)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 282) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b34_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 282) (movssXmmM32Effect (π.pc code 282) 6 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 282) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 282) 6 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b34_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 282)
      [0xF3, 0x0F, 0x10, 0x44, 0x24, 0x20] (o_b34_3 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 283) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 282) (ForAllInputs (DataLoadPre (place_forward.pc code 282) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((place_forward.pc code 282) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (place_forward.pc code 282) 6 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.xmm 0, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 282) 6 0 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x44, 0x24, 0x20]) f3
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 282) 0 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 282) 0 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 283) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b34_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 283) (divssXmmXmmEffect (π.pc code 283) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 59, 39]
    (.letOp (n := 64) (.out (π.pc code 283) (divssXmmXmmEffect (π.pc code 283) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[61, 59, 39]
    (.letOp (n := 65) (.exec (π.pc code 283) (FpMasked (fun s => s.RIP = (π.pc code 283))) (divssXmmXmmEffect (π.pc code 283) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[61, 59, 39]
    (.nil)))

theorem instr_b34_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 283)
      [0xF3, 0x0F, 0x5E, 0xC1] (o_b34_4 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 284) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 283) (FpMasked (fun s => s.RIP = (place_forward.pc code 283))) (divssXmmXmmEffect (place_forward.pc code 283) 4 0 1)
      [.xmm 0, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((divssXmmXmmEffect_footprint (place_forward.pc code 283) 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5E, 0xC1]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (divss_xmm_xmm_effect_step (place_forward.pc code 283) 0xc1 (by kernel_decide)) divssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (divss_xmm_xmm_effect_exact (place_forward.pc code 283) 0xc1 (by kernel_decide)) divssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 284) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b34_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 284) (mulssXmmM32Effect (π.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[64, 63, 4]
    (.letOp (n := 67) (.out (π.pc code 284) (mulssXmmM32Effect (π.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[64, 63, 4]
    (.letOp (n := 68) (.exec (π.pc code 284) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 284) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 284) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[64, 63, 4]
    (.nil)))

theorem instr_b34_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 284)
      [0xF3, 0x0F, 0x59, 0x44, 0x24, 0x18] (o_b34_5 place_forward)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 285) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 284) (FpMasked (ForAllInputs (DataLoadPre (place_forward.pc code 284) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place_forward.pc code 284) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (place_forward.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18)))
      [.xmm 0, .mxcsr, .gpr 4] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulssXmmM32Effect_footprint (place_forward.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0x44, 0x24, 0x18]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (mulss_xmm_m32_effect_step_data (place_forward.pc code 284) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (mulss_xmm_m32_effect_exact_data (place_forward.pc code 284) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 285) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b34 (π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.out (π.pc code 285) (callEffect (fun _ => (π.sym "sincosf")) (π.pc code 286)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 285) (ForAllInputs (DataPushPre (π.pc code 285))) (callEffect (fun _ => (π.sym "sincosf")) (π.pc code 286)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 286⟩) #v[]
    (.terminate (.call ⟨.fn "sincosf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 35, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))

theorem last_b34 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 285)
      [0xE8, 0xBC, 0x50, 0x00, 0x00] (t_b34 place_forward) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 285) (ForAllInputs (DataPushPre (place_forward.pc code 285))) (callEffect (fun _ => (place_forward.sym "sincosf")) (place_forward.pc code 286))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_forward.pc code 285) (place_forward.sym "sincosf") (place_forward.pc code 286)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xBC, 0x50, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_forward.pc code 285) 0x50bc (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_forward.pc code 285) 0x50bc (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 69) (InstrLastInside.out (n := 69) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.sym "sincosf") f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 71) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b35_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 286) (movssXmmM32Effect (π.pc code 286) 9 5 (.sib 4 none 0 (.d32 0x128))) (EffectPart.reads (.reg (.xmm 5)) [.gpr 4] []) (.reg (.xmm 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 286) (ForAllInputs (DataLoadPre (π.pc code 286) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x128)) s ((π.pc code 286) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 286) 9 5 (.sib 4 none 0 (.d32 0x128))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b35_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 35)) (place_forward.pc code 286)
      [0xF3, 0x0F, 0x10, 0xAC, 0x24, 0x28, 0x01, 0x00, 0x00] (o_b35_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 287) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 286) (ForAllInputs (DataLoadPre (place_forward.pc code 286) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x128)) s ((place_forward.pc code 286) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (place_forward.pc code 286) 9 5 (.sib 4 none 0 (.d32 0x128)))
      [.gpr 4] [] [.xmm 5, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 286) 9 5 (.sib 4 none 0 (.d32 0x128))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0xAC, 0x24, 0x28, 0x01, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 286) 5 (.sib 4 none 0 (.d32 0x128)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 286) 5 (.sib 4 none 0 (.d32 0x128)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 287) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b35_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 287) (movssXmmM32Effect (π.pc code 287) 9 4 (.sib 4 none 0 (.d32 0x12c))) (EffectPart.reads (.reg (.xmm 4)) [.gpr 4] []) (.reg (.xmm 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 287) (ForAllInputs (DataLoadPre (π.pc code 287) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x12c)) s ((π.pc code 287) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 287) 9 4 (.sib 4 none 0 (.d32 0x12c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b35_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 287)
      [0xF3, 0x0F, 0x10, 0xA4, 0x24, 0x2C, 0x01, 0x00, 0x00] (o_b35_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 288) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 287) (ForAllInputs (DataLoadPre (place_forward.pc code 287) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x12c)) s ((place_forward.pc code 287) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (place_forward.pc code 287) 9 4 (.sib 4 none 0 (.d32 0x12c)))
      [.gpr 4] [] [.xmm 4, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 287) 9 4 (.sib 4 none 0 (.d32 0x12c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0xA4, 0x24, 0x2C, 0x01, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 287) 4 (.sib 4 none 0 (.d32 0x12c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 287) 4 (.sib 4 none 0 (.d32 0x12c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 288) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b35_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 63 :=
  .letOp (n := 59) (.out (π.pc code 288) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 4] []) (.flag .ZF)) #v[13, 4]
    (.letOp (n := 60) (.out (π.pc code 288) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 4] []) (.flag .SF)) #v[13, 4]
    (.letOp (n := 61) (.out (π.pc code 288) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 4] []) (.flag .OF)) #v[13, 4]
    (.letOp (n := 62) (.exec (π.pc code 288) (ForAllInputs (DataLoadPre (π.pc code 288) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 288) + BitVec.ofNat 64 8)) 4)) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.nil))))

theorem instr_b35_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 288)
      [0x44, 0x39, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00] (o_b35_2 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 289) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 288) (ForAllInputs (DataLoadPre (place_forward.pc code 288) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((place_forward.pc code 288) + BitVec.ofNat 64 8)) 4)) (cmpMREffect (place_forward.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88)))
      [.gpr 13, .gpr 4] [] [.flags, .rip] :=
    ((cmpMREffect32_footprint (place_forward.pc code 288) 8 13 (.sib 4 none 0 (.d32 0x88))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_r32_rex_effect_step_data (place_forward.pc code 288) 0x44 (by kernel_decide) 5 (.sib 4 none 0 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_r32_rex_effect_exact_data (place_forward.pc code 288) 0x44 (by kernel_decide) 5 (.sib 4 none 0 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 61) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 289) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b35 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 37, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 36, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b35 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 289)
      [0x7F, 0x38] (t_b35 place_forward) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x38])
    (fun _ => (jcc_rel8_effect_step (place_forward.pc code 289) 15 0x38))
    (fun _ => (jcc_rel8_effect_exact (place_forward.pc code 289) 15 0x38))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_forward.blockAddr code 37) (fall := place_forward.blockAddr code 36) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b36_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 290) (movssXmmM32Effect (π.pc code 290) 6 6 (.sib 14 (some 13) 2 .none)) (EffectPart.reads (.reg (.xmm 6)) [.gpr 14, .gpr 13] []) (.reg (.xmm 6))) #v[14, 13]
    (.letOp (n := 56) (.exec (π.pc code 290) (ForAllInputs (DataLoadPre (π.pc code 290) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 290) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 290) 6 6 (.sib 14 (some 13) 2 .none)) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.nil))

theorem instr_b36_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 36)) (place_forward.pc code 290)
      [0xF3, 0x43, 0x0F, 0x10, 0x34, 0xAE] (o_b36_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 291) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 290) (ForAllInputs (DataLoadPre (place_forward.pc code 290) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((place_forward.pc code 290) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (place_forward.pc code 290) 6 6 (.sib 14 (some 13) 2 .none))
      [.gpr 14, .gpr 13] [] [.xmm 6, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 290) 6 6 (.sib 14 (some 13) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x43, 0x0F, 0x10, 0x34, 0xAE]) f0
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 290) 0x43 (by kernel_decide) 6 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 290) 0x43 (by kernel_decide) 6 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 291) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 291) (movssXmmM32Effect (π.pc code 291) 7 1 (.sib 14 (some 13) 2 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 13] []) (.reg (.xmm 1))) #v[14, 13]
    (.letOp (n := 58) (.exec (π.pc code 291) (ForAllInputs (DataLoadPre (π.pc code 291) (fun s => AddrMode.addr (.sib 14 (some 13) 2 (.d8 0x4)) s ((π.pc code 291) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 291) 7 1 (.sib 14 (some 13) 2 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.nil))

theorem instr_b36_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 291)
      [0xF3, 0x43, 0x0F, 0x10, 0x4C, 0xAE, 0x04] (o_b36_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 292) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 291) (ForAllInputs (DataLoadPre (place_forward.pc code 291) (fun s => AddrMode.addr (.sib 14 (some 13) 2 (.d8 0x4)) s ((place_forward.pc code 291) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (place_forward.pc code 291) 7 1 (.sib 14 (some 13) 2 (.d8 0x4)))
      [.gpr 14, .gpr 13] [] [.xmm 1, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 291) 7 1 (.sib 14 (some 13) 2 (.d8 0x4))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x43, 0x0F, 0x10, 0x4C, 0xAE, 0x04]) f1
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 291) 0x43 (by kernel_decide) 1 (.sib 14 (some 13) 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 291) 0x43 (by kernel_decide) 1 (.sib 14 (some 13) 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 292) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 292) (movapsXmmXmmEffect (π.pc code 292) 3 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 5] []) (.reg (.xmm 0))) #v[28]
    (.letOp (n := 60) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (movapsXmmXmmEffect (π.pc code 292) 3 0 5) (Reg.operands [.xmm 5] [])) #v[28]
    (.nil))

theorem instr_b36_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 292)
      [0x0F, 0x28, 0xC5] (o_b36_2 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 293) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 292) (fun s => s.RIP = (place_forward.pc code 292)) (movapsXmmXmmEffect (place_forward.pc code 292) 3 0 5)
      [.xmm 5] [] [.xmm 0, .rip] :=
    ((movapsXmmXmmEffect_footprint (place_forward.pc code 292) 3 0 5).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x28, 0xC5]) f2
    (fun tsc pf => (StepEffectAt.of_sse (movaps_xmm_xmm_effect_step (place_forward.pc code 292) 0xc5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (movaps_xmm_xmm_effect_exact (place_forward.pc code 292) 0xc5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 293) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 293) (movapsXmmXmmEffect (π.pc code 293) 3 7 4) (EffectPart.reads (.reg (.xmm 7)) [.xmm 4] []) (.reg (.xmm 7))) #v[27]
    (.letOp (n := 62) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (movapsXmmXmmEffect (π.pc code 293) 3 7 4) (Reg.operands [.xmm 4] [])) #v[27]
    (.nil))

theorem instr_b36_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 293)
      [0x0F, 0x28, 0xFC] (o_b36_3 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 294) := by
  have f3 := (spec_0F28FC (place_forward.pc code 293)).facts
  have r3 := (spec_0F28FC (place_forward.pc code 293)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 294) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 294) (mulssXmmXmmEffect (π.pc code 294) 4 0 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[59, 55, 39]
    (.letOp (n := 64) (.out (π.pc code 294) (mulssXmmXmmEffect (π.pc code 294) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.xmm 0))) #v[59, 55, 39]
    (.letOp (n := 65) (.exec (π.pc code 294) (FpMasked (fun s => s.RIP = (π.pc code 294))) (mulssXmmXmmEffect (π.pc code 294) 4 0 6) (Reg.operands [.xmm 0, .xmm 6, .mxcsr] [])) #v[59, 55, 39]
    (.nil)))

theorem instr_b36_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 294)
      [0xF3, 0x0F, 0x59, 0xC6] (o_b36_4 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 295) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 294) (FpMasked (fun s => s.RIP = (place_forward.pc code 294))) (mulssXmmXmmEffect (place_forward.pc code 294) 4 0 6)
      [.xmm 0, .xmm 6, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulssXmmXmmEffect_footprint (place_forward.pc code 294) 4 0 6).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xC6]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step (place_forward.pc code 294) 0xc6 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact (place_forward.pc code 294) 0xc6 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 295) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 295) (mulssXmmXmmEffect (π.pc code 295) 4 7 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 63]
    (.letOp (n := 67) (.out (π.pc code 295) (mulssXmmXmmEffect (π.pc code 295) 4 7 1) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 1, .mxcsr] []) (.reg (.xmm 7))) #v[61, 57, 63]
    (.letOp (n := 68) (.exec (π.pc code 295) (FpMasked (fun s => s.RIP = (π.pc code 295))) (mulssXmmXmmEffect (π.pc code 295) 4 7 1) (Reg.operands [.xmm 7, .xmm 1, .mxcsr] [])) #v[61, 57, 63]
    (.nil)))

theorem instr_b36_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 61), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 295)
      [0xF3, 0x0F, 0x59, 0xF9] (o_b36_5 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 296) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 295) (FpMasked (fun s => s.RIP = (place_forward.pc code 295))) (mulssXmmXmmEffect (place_forward.pc code 295) 4 7 1)
      [.xmm 7, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 7, .rip] :=
    ((mulssXmmXmmEffect_footprint (place_forward.pc code 295) 4 7 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xF9]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step (place_forward.pc code 295) 0xf9 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact (place_forward.pc code 295) 0xf9 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 296) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 296) (mulssXmmXmmEffect (π.pc code 296) 4 4 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[27, 55, 66]
    (.letOp (n := 70) (.out (π.pc code 296) (mulssXmmXmmEffect (π.pc code 296) 4 4 6) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 6, .mxcsr] []) (.reg (.xmm 4))) #v[27, 55, 66]
    (.letOp (n := 71) (.exec (π.pc code 296) (FpMasked (fun s => s.RIP = (π.pc code 296))) (mulssXmmXmmEffect (π.pc code 296) 4 4 6) (Reg.operands [.xmm 4, .xmm 6, .mxcsr] [])) #v[27, 55, 66]
    (.nil)))

theorem instr_b36_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 296)
      [0xF3, 0x0F, 0x59, 0xE6] (o_b36_6 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 297) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 296) (FpMasked (fun s => s.RIP = (place_forward.pc code 296))) (mulssXmmXmmEffect (place_forward.pc code 296) 4 4 6)
      [.xmm 4, .xmm 6, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((mulssXmmXmmEffect_footprint (place_forward.pc code 296) 4 4 6).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xE6]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step (place_forward.pc code 296) 0xe6 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact (place_forward.pc code 296) 0xe6 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f6 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 297) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 297) (mulssXmmXmmEffect (π.pc code 297) 4 5 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 5, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[28, 57, 69]
    (.letOp (n := 73) (.out (π.pc code 297) (mulssXmmXmmEffect (π.pc code 297) 4 5 1) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 1, .mxcsr] []) (.reg (.xmm 5))) #v[28, 57, 69]
    (.letOp (n := 74) (.exec (π.pc code 297) (FpMasked (fun s => s.RIP = (π.pc code 297))) (mulssXmmXmmEffect (π.pc code 297) 4 5 1) (Reg.operands [.xmm 5, .xmm 1, .mxcsr] [])) #v[28, 57, 69]
    (.nil)))

theorem instr_b36_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 28), (29, 55), (30, 67), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 297)
      [0xF3, 0x0F, 0x59, 0xE9] (o_b36_7 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 298) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 297) (FpMasked (fun s => s.RIP = (place_forward.pc code 297))) (mulssXmmXmmEffect (place_forward.pc code 297) 4 5 1)
      [.xmm 5, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 5, .rip] :=
    ((mulssXmmXmmEffect_footprint (place_forward.pc code 297) 4 5 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x59, 0xE9]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (mulss_xmm_xmm_effect_step (place_forward.pc code 297) 0xe9 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (mulss_xmm_xmm_effect_exact (place_forward.pc code 297) 0xe9 (by kernel_decide)) mulssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f7 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 298) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 298) (subssXmmXmmEffect (π.pc code 298) 4 0 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[64, 67, 72]
    (.letOp (n := 76) (.out (π.pc code 298) (subssXmmXmmEffect (π.pc code 298) 4 0 7) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.xmm 0))) #v[64, 67, 72]
    (.letOp (n := 77) (.exec (π.pc code 298) (FpMasked (fun s => s.RIP = (π.pc code 298))) (subssXmmXmmEffect (π.pc code 298) 4 0 7) (Reg.operands [.xmm 0, .xmm 7, .mxcsr] [])) #v[64, 67, 72]
    (.nil)))

theorem instr_b36_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 298)
      [0xF3, 0x0F, 0x5C, 0xC7] (o_b36_8 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 299) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 298) (FpMasked (fun s => s.RIP = (place_forward.pc code 298))) (subssXmmXmmEffect (place_forward.pc code 298) 4 0 7)
      [.xmm 0, .xmm 7, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((subssXmmXmmEffect_footprint (place_forward.pc code 298) 4 0 7).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5C, 0xC7]) f8
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (subss_xmm_xmm_effect_step (place_forward.pc code 298) 0xc7 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (subss_xmm_xmm_effect_exact (place_forward.pc code 298) 0xc7 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f8 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 299) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 81 :=
  .letOp (n := 78) (.out (π.pc code 299) (addssXmmXmmEffect (π.pc code 299) 4 4 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[70, 73, 75]
    (.letOp (n := 79) (.out (π.pc code 299) (addssXmmXmmEffect (π.pc code 299) 4 4 5) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 5, .mxcsr] []) (.reg (.xmm 4))) #v[70, 73, 75]
    (.letOp (n := 80) (.exec (π.pc code 299) (FpMasked (fun s => s.RIP = (π.pc code 299))) (addssXmmXmmEffect (π.pc code 299) 4 4 5) (Reg.operands [.xmm 4, .xmm 5, .mxcsr] [])) #v[70, 73, 75]
    (.nil)))

theorem instr_b36_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 70), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 299)
      [0xF3, 0x0F, 0x58, 0xE5] (o_b36_9 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 300) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 299) (FpMasked (fun s => s.RIP = (place_forward.pc code 299))) (addssXmmXmmEffect (place_forward.pc code 299) 4 4 5)
      [.xmm 4, .xmm 5, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((addssXmmXmmEffect_footprint (place_forward.pc code 299) 4 4 5).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x58, 0xE5]) f9
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (addss_xmm_xmm_effect_step (place_forward.pc code 299) 0xe5 (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (addss_xmm_xmm_effect_exact (place_forward.pc code 299) 0xe5 (by kernel_decide)) addssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f9 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 79) f9 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 300) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 300) (unpcklpsXmmXmmEffect (π.pc code 300) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4] []) (.reg (.xmm 0))) #v[76, 79]
    (.letOp (n := 82) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (unpcklpsXmmXmmEffect (π.pc code 300) 3 0 4) (Reg.operands [.xmm 0, .xmm 4] [])) #v[76, 79]
    (.nil))

theorem instr_b36_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 300)
      [0x0F, 0x14, 0xC4] (o_b36_10 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 301) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 300) (fun s => s.RIP = (place_forward.pc code 300)) (unpcklpsXmmXmmEffect (place_forward.pc code 300) 3 0 4)
      [.xmm 0, .xmm 4] [] [.xmm 0, .rip] :=
    ((unpcklpsXmmXmmEffect_footprint (place_forward.pc code 300) 3 0 4).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x14, 0xC4]) f10
    (fun tsc pf => (StepEffectAt.of_sse (unpcklps_xmm_xmm_effect_step (place_forward.pc code 300) 0xc4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse (unpcklps_xmm_xmm_effect_exact (place_forward.pc code 300) 0xc4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 301) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b36_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 83 84 :=
  .letOp (n := 83) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 301) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 301) 5 0 (.sib 14 (some 13) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 13] [])) #v[81, 14, 13]
    (.nil)

theorem instr_b36_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 301)
      [0x43, 0x0F, 0x13, 0x04, 0xAE] (o_b36_11 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 302) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 301) (ForAllInputs (DataStorePre (place_forward.pc code 301) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((place_forward.pc code 301) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (place_forward.pc code 301) 5 0 (.sib 14 (some 13) 2 .none))
      [.xmm 0, .gpr 14, .gpr 13] [] [.rip] :=
    ((movlpsM64XmmEffect_footprint (place_forward.pc code 301) 5 0 (.sib 14 (some 13) 2 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x43, 0x0F, 0x13, 0x04, 0xAE]) f11
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movlps_m64_xmm_rex_effect_step_data (place_forward.pc code 301) 0x43 (by kernel_decide) 0 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movlps_m64_xmm_rex_effect_exact_data (place_forward.pc code 301) 0x43 (by kernel_decide) 0 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 83) (InstrInsideOn.exec (n := 83) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 302) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b36 (_π : Placement) : Body LinuxUser.KernelData 84 :=
  .terminate (.br ⟨.local 39, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩)

theorem last_b36 (cm blockCode : CodeMap) :
    InstrLast (n := 84) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 302)
      [0xEB, 0x6B] (t_b36 place_forward) := by
  have r12 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x6B])
    (fun hl => (jmp_rel8_effect_step_data (place_forward.pc code 302) 0x6b (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_forward.pc code 302) 0x6b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 84) r12 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_forward.blockAddr code 39) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b37_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 303) (movssXmmM32Effect (π.pc code 303) 6 0 (.sib 14 (some 13) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 13] []) (.reg (.xmm 0))) #v[14, 13]
    (.letOp (n := 56) (.exec (π.pc code 303) (ForAllInputs (DataLoadPre (π.pc code 303) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 303) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 303) 6 0 (.sib 14 (some 13) 2 .none)) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.nil))

theorem instr_b37_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 37)) (place_forward.pc code 303)
      [0xF3, 0x43, 0x0F, 0x10, 0x04, 0xAE] (o_b37_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 304) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 303) (ForAllInputs (DataLoadPre (place_forward.pc code 303) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((place_forward.pc code 303) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (place_forward.pc code 303) 6 0 (.sib 14 (some 13) 2 .none))
      [.gpr 14, .gpr 13] [] [.xmm 0, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 303) 6 0 (.sib 14 (some 13) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x43, 0x0F, 0x10, 0x04, 0xAE]) f0
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 303) 0x43 (by kernel_decide) 0 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 303) 0x43 (by kernel_decide) 0 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 304) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 304) (movssXmmM32Effect (π.pc code 304) 7 6 (.sib 14 (some 13) 2 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 6)) [.gpr 14, .gpr 13] []) (.reg (.xmm 6))) #v[14, 13]
    (.letOp (n := 58) (.exec (π.pc code 304) (ForAllInputs (DataLoadPre (π.pc code 304) (fun s => AddrMode.addr (.sib 14 (some 13) 2 (.d8 0x4)) s ((π.pc code 304) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 304) 7 6 (.sib 14 (some 13) 2 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.nil))

theorem instr_b37_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 304)
      [0xF3, 0x43, 0x0F, 0x10, 0x74, 0xAE, 0x04] (o_b37_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 305) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 304) (ForAllInputs (DataLoadPre (place_forward.pc code 304) (fun s => AddrMode.addr (.sib 14 (some 13) 2 (.d8 0x4)) s ((place_forward.pc code 304) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (place_forward.pc code 304) 7 6 (.sib 14 (some 13) 2 (.d8 0x4)))
      [.gpr 14, .gpr 13] [] [.xmm 6, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 304) 7 6 (.sib 14 (some 13) 2 (.d8 0x4))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x43, 0x0F, 0x10, 0x74, 0xAE, 0x04]) f1
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 304) 0x43 (by kernel_decide) 6 (.sib 14 (some 13) 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 304) 0x43 (by kernel_decide) 6 (.sib 14 (some 13) 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 305) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 305) (movapsXmmXmmEffect (π.pc code 305) 3 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 5] []) (.reg (.xmm 1))) #v[28]
    (.letOp (n := 60) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (movapsXmmXmmEffect (π.pc code 305) 3 1 5) (Reg.operands [.xmm 5] [])) #v[28]
    (.nil))

theorem instr_b37_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 305)
      [0x0F, 0x28, 0xCD] (o_b37_2 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 306) := by
  have f2 := (spec_0F28CD (place_forward.pc code 305)).facts
  have r2 := (spec_0F28CD (place_forward.pc code 305)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 306) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 306) (movapsXmmXmmEffect (π.pc code 306) 3 7 4) (EffectPart.reads (.reg (.xmm 7)) [.xmm 4] []) (.reg (.xmm 7))) #v[27]
    (.letOp (n := 62) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (movapsXmmXmmEffect (π.pc code 306) 3 7 4) (Reg.operands [.xmm 4] [])) #v[27]
    (.nil))

theorem instr_b37_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 306)
      [0x0F, 0x28, 0xFC] (o_b37_3 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 307) := by
  have f3 := (spec_0F28FC (place_forward.pc code 306)).facts
  have r3 := (spec_0F28FC (place_forward.pc code 306)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 307) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 307) (mulssXmmXmmEffect (π.pc code 307) 4 7 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 307) (mulssXmmXmmEffect (π.pc code 307) 4 7 6) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 6, .mxcsr] []) (.reg (.xmm 7))) #v[61, 57, 39]
    (.letOp (n := 65) (.exec (π.pc code 307) (FpMasked (fun s => s.RIP = (π.pc code 307))) (mulssXmmXmmEffect (π.pc code 307) 4 7 6) (Reg.operands [.xmm 7, .xmm 6, .mxcsr] [])) #v[61, 57, 39]
    (.nil)))

theorem instr_b37_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 61), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 307)
      [0xF3, 0x0F, 0x59, 0xFE] (o_b37_4 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 308) := by
  have f4 := (spec_F30F59FE (place_forward.pc code 307)).facts
  have r4 := (spec_F30F59FE (place_forward.pc code 307)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 308) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 308) (mulssXmmXmmEffect (π.pc code 308) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 55, 63]
    (.letOp (n := 67) (.out (π.pc code 308) (mulssXmmXmmEffect (π.pc code 308) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[59, 55, 63]
    (.letOp (n := 68) (.exec (π.pc code 308) (FpMasked (fun s => s.RIP = (π.pc code 308))) (mulssXmmXmmEffect (π.pc code 308) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[59, 55, 63]
    (.nil)))

theorem instr_b37_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 308)
      [0xF3, 0x0F, 0x59, 0xC8] (o_b37_5 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 309) := by
  have f5 := (spec_F30F59C8 (place_forward.pc code 308)).facts
  have r5 := (spec_F30F59C8 (place_forward.pc code 308)).run cm blockCode
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 309) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 309) (mulssXmmXmmEffect (π.pc code 309) 4 6 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 6, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[57, 28, 66]
    (.letOp (n := 70) (.out (π.pc code 309) (mulssXmmXmmEffect (π.pc code 309) 4 6 5) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 5, .mxcsr] []) (.reg (.xmm 6))) #v[57, 28, 66]
    (.letOp (n := 71) (.exec (π.pc code 309) (FpMasked (fun s => s.RIP = (π.pc code 309))) (mulssXmmXmmEffect (π.pc code 309) 4 6 5) (Reg.operands [.xmm 6, .xmm 5, .mxcsr] [])) #v[57, 28, 66]
    (.nil)))

theorem instr_b37_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 64), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 309)
      [0xF3, 0x0F, 0x59, 0xF5] (o_b37_6 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 310) := by
  have f6 := (spec_F30F59F5 (place_forward.pc code 309)).facts
  have r6 := (spec_F30F59F5 (place_forward.pc code 309)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f6 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 310) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 310) (mulssXmmXmmEffect (π.pc code 310) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[55, 27, 69]
    (.letOp (n := 73) (.out (π.pc code 310) (mulssXmmXmmEffect (π.pc code 310) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[55, 27, 69]
    (.letOp (n := 74) (.exec (π.pc code 310) (FpMasked (fun s => s.RIP = (π.pc code 310))) (mulssXmmXmmEffect (π.pc code 310) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[55, 27, 69]
    (.nil)))

theorem instr_b37_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 310)
      [0xF3, 0x0F, 0x59, 0xC4] (o_b37_7 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 311) := by
  have f7 := (spec_F30F59C4 (place_forward.pc code 310)).facts
  have r7 := (spec_F30F59C4 (place_forward.pc code 310)).run cm blockCode
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f7 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 311) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 311) (subssXmmXmmEffect (π.pc code 311) 4 1 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[67, 64, 72]
    (.letOp (n := 76) (.out (π.pc code 311) (subssXmmXmmEffect (π.pc code 311) 4 1 7) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.xmm 1))) #v[67, 64, 72]
    (.letOp (n := 77) (.exec (π.pc code 311) (FpMasked (fun s => s.RIP = (π.pc code 311))) (subssXmmXmmEffect (π.pc code 311) 4 1 7) (Reg.operands [.xmm 1, .xmm 7, .mxcsr] [])) #v[67, 64, 72]
    (.nil)))

theorem instr_b37_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 311)
      [0xF3, 0x0F, 0x5C, 0xCF] (o_b37_8 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 312) := by
  have f8 := (spec_F30F5CCF (place_forward.pc code 311)).facts
  have r8 := (spec_F30F5CCF (place_forward.pc code 311)).run cm blockCode
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f8 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f8 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 312) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 80 :=
  .letOp (n := 78) (.out (π.pc code 312) (movapsXmmXmmEffect (π.pc code 312) 3 7 4) (EffectPart.reads (.reg (.xmm 7)) [.xmm 4] []) (.reg (.xmm 7))) #v[27]
    (.letOp (n := 79) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (movapsXmmXmmEffect (π.pc code 312) 3 7 4) (Reg.operands [.xmm 4] [])) #v[27]
    (.nil))

theorem instr_b37_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 64), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 312)
      [0x0F, 0x28, 0xFC] (o_b37_9 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 313) := by
  have f9 := (spec_0F28FC (place_forward.pc code 312)).facts
  have r9 := (spec_0F28FC (place_forward.pc code 312)).run cm blockCode
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f9 (.reg (.xmm 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 313) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b37_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 80 83 :=
  .letOp (n := 80) (.out (π.pc code 313) (addssXmmXmmEffect (π.pc code 313) 4 0 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[73, 70, 75]
    (.letOp (n := 81) (.out (π.pc code 313) (addssXmmXmmEffect (π.pc code 313) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.xmm 0))) #v[73, 70, 75]
    (.letOp (n := 82) (.exec (π.pc code 313) (FpMasked (fun s => s.RIP = (π.pc code 313))) (addssXmmXmmEffect (π.pc code 313) 4 0 6) (Reg.operands [.xmm 0, .xmm 6, .mxcsr] [])) #v[73, 70, 75]
    (.nil)))

theorem instr_b37_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 313)
      [0xF3, 0x0F, 0x58, 0xC6] (o_b37_10 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 314) := by
  have f10 := (spec_F30F58C6 (place_forward.pc code 313)).facts
  have r10 := (spec_F30F58C6 (place_forward.pc code 313)).run cm blockCode
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f10 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 81) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 314) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b37 (π : Placement) : Body LinuxUser.KernelData 83 :=
  .letOp (n := 83) (.out (π.pc code 314) (unpcklpsXmmXmmEffect (π.pc code 314) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[76, 81]
    (.letOp (n := 84) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (unpcklpsXmmXmmEffect (π.pc code 314) 3 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[76, 81]
    (.terminate (.br ⟨.local 38, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 83), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))

theorem last_b37 (cm blockCode : CodeMap) :
    InstrLast (n := 83) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 76), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 314)
      [0x0F, 0x14, 0xC8] (t_b37 place_forward) := by
  have f11 := (spec_0F14C8 (place_forward.pc code 314)).facts
  have r11 := (spec_0F14C8 (place_forward.pc code 314)).run cm blockCode
  refine InstrLast.ofInside (n := 83) (InstrLastInside.out (n := 83) f11 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 84) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 83), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_forward.pc code 315)) f11 r11 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 85) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b38_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 315) (ForAllInputs (DataStorePre (π.pc code 315) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 315) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 315) 5 1 (.sib 14 (some 13) 2 .none)) (Reg.operands [.xmm 1, .gpr 14, .gpr 13] [])) #v[24, 14, 13]
    (.nil)

theorem instr_b38_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 38)) (place_forward.pc code 315)
      [0x43, 0x0F, 0x13, 0x0C, 0xAE] (o_b38_0 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 316) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 315) (ForAllInputs (DataStorePre (place_forward.pc code 315) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((place_forward.pc code 315) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (place_forward.pc code 315) 5 1 (.sib 14 (some 13) 2 .none))
      [.xmm 1, .gpr 14, .gpr 13] [] [.rip] :=
    ((movlpsM64XmmEffect_footprint (place_forward.pc code 315) 5 1 (.sib 14 (some 13) 2 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x43, 0x0F, 0x13, 0x0C, 0xAE]) f0
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movlps_m64_xmm_rex_effect_step_data (place_forward.pc code 315) 0x43 (by kernel_decide) 1 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movlps_m64_xmm_rex_effect_exact_data (place_forward.pc code 315) 0x43 (by kernel_decide) 1 (.sib 14 (some 13) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 316) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b38_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 316) (movssXmmM32Effect (π.pc code 316) 7 0 (.sib 5 (some 13) 2 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 5, .gpr 13] []) (.reg (.xmm 0))) #v[5, 13]
    (.letOp (n := 57) (.exec (π.pc code 316) (ForAllInputs (DataLoadPre (π.pc code 316) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x0)) s ((π.pc code 316) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 316) 7 0 (.sib 5 (some 13) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 13] [])) #v[5, 13]
    (.nil))

theorem instr_b38_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 316)
      [0xF3, 0x42, 0x0F, 0x10, 0x44, 0xAD, 0x00] (o_b38_1 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 317) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 316) (ForAllInputs (DataLoadPre (place_forward.pc code 316) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x0)) s ((place_forward.pc code 316) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (place_forward.pc code 316) 7 0 (.sib 5 (some 13) 2 (.d8 0x0)))
      [.gpr 5, .gpr 13] [] [.xmm 0, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 316) 7 0 (.sib 5 (some 13) 2 (.d8 0x0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x42, 0x0F, 0x10, 0x44, 0xAD, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 316) 0x42 (by kernel_decide) 0 (.sib 5 (some 13) 2 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 316) 0x42 (by kernel_decide) 0 (.sib 5 (some 13) 2 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 317) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b38_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 317) (movssXmmM32Effect (π.pc code 317) 7 6 (.sib 5 (some 13) 2 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 6)) [.gpr 5, .gpr 13] []) (.reg (.xmm 6))) #v[5, 13]
    (.letOp (n := 59) (.exec (π.pc code 317) (ForAllInputs (DataLoadPre (π.pc code 317) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x4)) s ((π.pc code 317) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 317) 7 6 (.sib 5 (some 13) 2 (.d8 0x4))) (Reg.operands [.gpr 5, .gpr 13] [])) #v[5, 13]
    (.nil))

theorem instr_b38_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 317)
      [0xF3, 0x42, 0x0F, 0x10, 0x74, 0xAD, 0x04] (o_b38_2 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 318) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 317) (ForAllInputs (DataLoadPre (place_forward.pc code 317) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x4)) s ((place_forward.pc code 317) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (place_forward.pc code 317) 7 6 (.sib 5 (some 13) 2 (.d8 0x4)))
      [.gpr 5, .gpr 13] [] [.xmm 6, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 317) 7 6 (.sib 5 (some 13) 2 (.d8 0x4))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x42, 0x0F, 0x10, 0x74, 0xAD, 0x04]) f2
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_step_data (place_forward.pc code 317) 0x42 (by kernel_decide) 6 (.sib 5 (some 13) 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_rex_effect_exact_data (place_forward.pc code 317) 0x42 (by kernel_decide) 6 (.sib 5 (some 13) 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 318) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b38_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 318) (movapsXmmXmmEffect (π.pc code 318) 3 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 5] []) (.reg (.xmm 1))) #v[28]
    (.letOp (n := 61) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (movapsXmmXmmEffect (π.pc code 318) 3 1 5) (Reg.operands [.xmm 5] [])) #v[28]
    (.nil))

theorem instr_b38_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 318)
      [0x0F, 0x28, 0xCD] (o_b38_3 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 319) := by
  have f3 := (spec_0F28CD (place_forward.pc code 318)).facts
  have r3 := (spec_0F28CD (place_forward.pc code 318)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 319) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b38_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 319) (mulssXmmXmmEffect (π.pc code 319) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 56, 39]
    (.letOp (n := 63) (.out (π.pc code 319) (mulssXmmXmmEffect (π.pc code 319) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 56, 39]
    (.letOp (n := 64) (.exec (π.pc code 319) (FpMasked (fun s => s.RIP = (π.pc code 319))) (mulssXmmXmmEffect (π.pc code 319) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 56, 39]
    (.nil)))

theorem instr_b38_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 319)
      [0xF3, 0x0F, 0x59, 0xC8] (o_b38_4 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 320) := by
  have f4 := (spec_F30F59C8 (place_forward.pc code 319)).facts
  have r4 := (spec_F30F59C8 (place_forward.pc code 319)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f4 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 320) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.forward
