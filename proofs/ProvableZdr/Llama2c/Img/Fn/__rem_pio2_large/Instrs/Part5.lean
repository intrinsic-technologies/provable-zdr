/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvttpd2dq
import X86Proofs.Lift.Generated.Footprints.Cvttsd2si
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomisd
import X86Proofs.Lift.Generated.Footprints.Unpcklpd
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorpd
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_89F7 (p : BitVec 64) :
    EngineSpec p [0x89, 0xF7] (fun s => s.RIP = p) (movR32R32Effect p 2 7 6)
      [.gpr 6] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xf7 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xf7 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 7 6).facts pre_rip)

private theorem spec_660F28C8 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x28, 0xC8] (fun s => s.RIP = p) (movapdXmmXmmEffect p 4 1 0)
      [.xmm 0] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step p 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact p 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapdXmmXmmEffect_footprint p 4 1 0).facts pre_rip)

private theorem spec_660F28C1 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x28, 0xC1] (fun s => s.RIP = p) (movapdXmmXmmEffect p 4 0 1)
      [.xmm 1] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step p 0xc1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact p 0xc1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapdXmmXmmEffect_footprint p 4 0 1).facts pre_rip)

private theorem spec_44894C2418 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x4C, 0x24, 0x18] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 5)) 4)) (movM32R32Effect p 9 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 9, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x4C, 0x24, 0x18]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 9 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_893424 (p : BitVec 64) :
    EngineSpec p [0x89, 0x34, 0x24] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect p 6 (.sib 4 none 0 .none))
      [.gpr 6, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x34, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 6 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_8B3424 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x34, 0x24] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect p 6 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x34, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 6 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448B4C2418 (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x4C, 0x24, 0x18] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 5)) 4)) (movR32M32Effect p 9 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x4C, 0x24, 0x18]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 9 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_660FEFC9 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC9] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 1 1).facts pre_rip)

private theorem spec_4183C501 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xC5, 0x01] (fun s => s.RIP = p) (addR32Imm8Effect p 4 13 0x1)
      [.gpr 13] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC5, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step p 0x41 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact p 0x41 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 4 13 0x1).facts pre_rip)

private theorem spec_F20F5CC1 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x5C, 0xC1] (FpMasked (fun s => s.RIP = p)) (subsdXmmXmmEffect p 4 0 1)
      [.xmm 0, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step p 0xc1 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact p 0xc1 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subsdXmmXmmEffect_footprint p 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_F20F59C1 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x59, 0xC1] (FpMasked (fun s => s.RIP = p)) (mulsdXmmXmmEffect p 4 0 1)
      [.xmm 0, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step p 0xc1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact p 0xc1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((mulsdXmmXmmEffect_footprint p 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_4883E801 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xE8, 0x01] (fun s => s.RIP = p) (subR64Imm8Effect p 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE8, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 0 0x1).facts pre_rip)

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_4883C001 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xC0, 0x01] (fun s => s.RIP = p) (addR64Imm8Effect p 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step p 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact p 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64Imm8Effect_footprint p 0 0x1).facts pre_rip)

private theorem spec_F20F58C8 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x58, 0xC8] (FpMasked (fun s => s.RIP = p)) (addsdXmmXmmEffect p 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step p 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact p 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addsdXmmXmmEffect_footprint p 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_4139C6 (p : BitVec 64) :
    EngineSpec p [0x41, 0x39, 0xC6] (fun s => s.RIP = p) (cmpR32R32Effect p 3 14 0)
      [.gpr 14, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x39, 0xC6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x41 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x41 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 14 0).facts pre_rip)

private theorem spec_4585C0 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 3 8 8)
      [.gpr 8, .gpr 8] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 8 8).facts pre_rip)

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

noncomputable def t_b71 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 70, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 72, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b71 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 320)
      [0x74, 0xEE] (t_b71 place___rem_pio2_large) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xEE])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 320) 4 0xee))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 320) 4 0xee))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 70) (fall := place___rem_pio2_large.blockAddr code 72) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b72_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 321) (movsdXmmM64Effect (π.pc code 321) 8 0 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 321) (ForAllInputs (DataLoadPre (π.pc code 321) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 321) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 321) 8 0 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b72_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 72)) (place___rem_pio2_large.pc code 321)
      [0xF2, 0x0F, 0x10, 0x05, 0xE3, 0x22, 0x00, 0x00] (o_b72_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 322) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 321) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 321) (fun s => AddrMode.addr (.rip (place___rem_pio2_large.rel32 code 17)) s ((place___rem_pio2_large.pc code 321) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2_large.pc code 321) 8 0 (.rip (place___rem_pio2_large.rel32 code 17)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 321) 8 0 (.rip (place___rem_pio2_large.rel32 code 17))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0xE3, 0x22, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2_large.pc code 321) 0 (.rip (place___rem_pio2_large.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2_large.pc code 321) 0 (.rip (place___rem_pio2_large.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 322) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b72_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 322) (movR32R32Effect (π.pc code 322) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (movR32R32Effect (π.pc code 322) 2 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b72_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 322)
      [0x89, 0xF7] (o_b72_1 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 323) := by
  have f1 := (spec_89F7 (place___rem_pio2_large.pc code 322)).facts
  have r1 := (spec_89F7 (place___rem_pio2_large.pc code 322)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 323) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b72_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 323) (ForAllInputs (DataStorePre (π.pc code 323) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 323) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 323) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.nil)

theorem instr_b72_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 323)
      [0x89, 0x4C, 0x24, 0x18] (o_b72_2 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 324) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 323) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 323) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place___rem_pio2_large.pc code 323) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place___rem_pio2_large.pc code 323) 1 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place___rem_pio2_large.pc code 323) 1 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x4C, 0x24, 0x18]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place___rem_pio2_large.pc code 323) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place___rem_pio2_large.pc code 323) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 324) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b72_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 324) (ForAllInputs (DataStorePre (π.pc code 324) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 324) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 324) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.nil)

theorem instr_b72_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 324)
      [0x44, 0x89, 0x0C, 0x24] (o_b72_3 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 325) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 324) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 324) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___rem_pio2_large.pc code 324) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (place___rem_pio2_large.pc code 324) 9 (.sib 4 none 0 .none))
      [.gpr 9, .gpr 4] [] [.rip] :=
    ((movM32R32Effect_footprint (place___rem_pio2_large.pc code 324) 9 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x0C, 0x24]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data (place___rem_pio2_large.pc code 324) 0x44 (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data (place___rem_pio2_large.pc code 324) 0x44 (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 325) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b72 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 325) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 326)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 325) (ForAllInputs (DataPushPre (π.pc code 325))) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 326)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 326⟩) #v[]
    (.terminate (.call ⟨.fn "scalbn", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 73, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b72 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 325)
      [0xE8, 0x7C, 0xD5, 0xFF, 0xFF] (t_b72 place___rem_pio2_large) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 325) (ForAllInputs (DataPushPre (place___rem_pio2_large.pc code 325))) (callEffect (fun _ => (place___rem_pio2_large.sym "scalbn")) (place___rem_pio2_large.pc code 326))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___rem_pio2_large.pc code 325) (place___rem_pio2_large.sym "scalbn") (place___rem_pio2_large.pc code 326)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x7C, 0xD5, 0xFF, 0xFF]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___rem_pio2_large.pc code 325) 0xffffd57c (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___rem_pio2_large.pc code 325) 0xffffd57c (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.sym "scalbn") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b73_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 326) (movsxdR64R32Effect (π.pc code 326) 3 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 326) (fun s => s.RIP = (π.pc code 326)) (movsxdR64R32Effect (π.pc code 326) 3 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b73_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 73)) (place___rem_pio2_large.pc code 326)
      [0x49, 0x63, 0xFD] (o_b73_0 place___rem_pio2_large)
      rmap%[(4, 4), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 327) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 326) (fun s => s.RIP = (place___rem_pio2_large.pc code 326)) (movsxdR64R32Effect (place___rem_pio2_large.pc code 326) 3 7 13)
      [.gpr 13] [] [.reg 7, .rip] :=
    ((movsxdR64R32Effect_footprint (place___rem_pio2_large.pc code 326) 3 7 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xFD]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place___rem_pio2_large.pc code 326) 0x49 (by kernel_decide) 0xfd (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place___rem_pio2_large.pc code 326) 0x49 (by kernel_decide) 0xfd (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 327) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b73_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 327) (movR32M32Effect (π.pc code 327) 9 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 327) (ForAllInputs (DataLoadPre (π.pc code 327) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 327) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 327) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b73_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (7, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 327)
      [0x44, 0x8B, 0x0C, 0x24] (o_b73_1 place___rem_pio2_large)
      rmap%[(4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 328) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 327) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 327) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___rem_pio2_large.pc code 327) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (place___rem_pio2_large.pc code 327) 9 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 9, .rip] :=
    ((movR32M32Effect_footprint (place___rem_pio2_large.pc code 327) 9 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x0C, 0x24]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place___rem_pio2_large.pc code 327) 0x44 (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place___rem_pio2_large.pc code 327) 0x44 (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 328) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b73_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 328) (movR32M32LowEffect (π.pc code 328) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 328) (ForAllInputs (DataLoadPre (π.pc code 328) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 328) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 328) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b73_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 328)
      [0x8B, 0x4C, 0x24, 0x18] (o_b73_2 place___rem_pio2_large)
      rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 329) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 328) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 328) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place___rem_pio2_large.pc code 328) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place___rem_pio2_large.pc code 328) 1 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place___rem_pio2_large.pc code 328) 1 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x4C, 0x24, 0x18]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place___rem_pio2_large.pc code 328) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place___rem_pio2_large.pc code 328) 1 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 329) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b73_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 329) (movsdXmmM64Effect (π.pc code 329) 8 2 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 329) (ForAllInputs (DataLoadPre (π.pc code 329) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 329) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 329) 8 2 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b73_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 329)
      [0xF2, 0x0F, 0x10, 0x15, 0x99, 0x23, 0x00, 0x00] (o_b73_3 place___rem_pio2_large)
      rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 330) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 329) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 329) (fun s => AddrMode.addr (.rip (place___rem_pio2_large.rel32 code 19)) s ((place___rem_pio2_large.pc code 329) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2_large.pc code 329) 8 2 (.rip (place___rem_pio2_large.rel32 code 19)))
      [] [] [.xmm 2, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 329) 8 2 (.rip (place___rem_pio2_large.rel32 code 19))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x15, 0x99, 0x23, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2_large.pc code 329) 2 (.rip (place___rem_pio2_large.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2_large.pc code 329) 2 (.rip (place___rem_pio2_large.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 330) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b73_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 330) (movapdXmmXmmEffect (π.pc code 330) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 64) (.exec (π.pc code 330) (fun s => s.RIP = (π.pc code 330)) (movapdXmmXmmEffect (π.pc code 330) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b73_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 330)
      [0x66, 0x0F, 0x28, 0xC8] (o_b73_4 place___rem_pio2_large)
      rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 331) := by
  have f4 := (spec_660F28C8 (place___rem_pio2_large.pc code 330)).facts
  have r4 := (spec_660F28C8 (place___rem_pio2_large.pc code 330)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 331) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b73_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 331) (movR64R64Effect (π.pc code 331) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (movR64R64Effect (π.pc code 331) 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b73_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 331)
      [0x48, 0x89, 0xF8] (o_b73_5 place___rem_pio2_large)
      rmap%[(0, 65), (1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 332) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 331) (fun s => s.RIP = (place___rem_pio2_large.pc code 331)) (movR64R64Effect (place___rem_pio2_large.pc code 331) 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place___rem_pio2_large.pc code 331) 0 7).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xF8]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___rem_pio2_large.pc code 331) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___rem_pio2_large.pc code 331) 0x48 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 332) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b73 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .terminate (.br ⟨.local 79, RegMap.args [(0, 65), (1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)

theorem last_b73 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 65), (1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 332)
      [0xE9, 0xB9, 0x00, 0x00, 0x00] (t_b73 place___rem_pio2_large) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xB9, 0x00, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2_large.pc code 332) 0xb9 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2_large.pc code 332) 0xb9 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 67) r6 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 79) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b74_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 333) (movR32R32Effect (π.pc code 333) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (movR32R32Effect (π.pc code 333) 2 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b74_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 74)) (place___rem_pio2_large.pc code 333)
      [0x89, 0xF7] (o_b74_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 334) := by
  have f0 := (spec_89F7 (place___rem_pio2_large.pc code 333)).facts
  have r0 := (spec_89F7 (place___rem_pio2_large.pc code 333)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 334) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 334) (movapdXmmXmmEffect (π.pc code 334) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (movapdXmmXmmEffect (π.pc code 334) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b74_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 334)
      [0x66, 0x0F, 0x28, 0xC1] (o_b74_1 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 335) := by
  have f1 := (spec_660F28C1 (place___rem_pio2_large.pc code 334)).facts
  have r1 := (spec_660F28C1 (place___rem_pio2_large.pc code 334)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 335) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 335) (ForAllInputs (DataStorePre (π.pc code 335) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 335) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 335) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.nil)

theorem instr_b74_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 335)
      [0x48, 0x89, 0x54, 0x24, 0x10] (o_b74_2 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 336) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 335) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 335) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place___rem_pio2_large.pc code 335) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place___rem_pio2_large.pc code 335) 2 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place___rem_pio2_large.pc code 335) 2 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x54, 0x24, 0x10]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___rem_pio2_large.pc code 335) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___rem_pio2_large.pc code 335) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 336) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b74_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 336) (negR32Effect (π.pc code 336) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 336) (fun s => s.RIP = (π.pc code 336)) (negR32Effect (π.pc code 336) 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b74_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 336)
      [0xF7, 0xDF] (o_b74_3 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 337) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 336) (fun s => s.RIP = (place___rem_pio2_large.pc code 336)) (negR32Effect (place___rem_pio2_large.pc code 336) 2 7)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((negR32Effect_footprint (place___rem_pio2_large.pc code 336) 2 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xDF]) f3
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step (place___rem_pio2_large.pc code 336) 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact (place___rem_pio2_large.pc code 336) 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 337) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 337) (ForAllInputs (DataStorePre (π.pc code 337) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 337) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 337) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.nil)

theorem instr_b74_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 337)
      [0x89, 0x4C, 0x24, 0x08] (o_b74_4 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 338) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 337) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 337) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place___rem_pio2_large.pc code 337) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place___rem_pio2_large.pc code 337) 1 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 1, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place___rem_pio2_large.pc code 337) 1 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x4C, 0x24, 0x08]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place___rem_pio2_large.pc code 337) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place___rem_pio2_large.pc code 337) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 338) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b74_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 338) (ForAllInputs (DataStorePre (π.pc code 338) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 338) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 338) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.nil)

theorem instr_b74_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 338)
      [0x44, 0x89, 0x4C, 0x24, 0x18] (o_b74_5 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 339) := by
  have f5 := (spec_44894C2418 (place___rem_pio2_large.pc code 338)).facts
  have r5 := (spec_44894C2418 (place___rem_pio2_large.pc code 338)).run cm blockCode
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 339) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b74_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 339) (ForAllInputs (DataStorePre (π.pc code 339) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 339) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 339) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.nil)

theorem instr_b74_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 339)
      [0x89, 0x34, 0x24] (o_b74_6 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 340) := by
  have f6 := (spec_893424 (place___rem_pio2_large.pc code 339)).facts
  have r6 := (spec_893424 (place___rem_pio2_large.pc code 339)).run cm blockCode
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 340) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b74 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 340) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 341)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 340) (ForAllInputs (DataPushPre (π.pc code 340))) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 341)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 341⟩) #v[]
    (.terminate (.call ⟨.fn "scalbn", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 75, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))

theorem last_b74 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 340)
      [0xE8, 0x3F, 0xD5, 0xFF, 0xFF] (t_b74 place___rem_pio2_large) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 340) (ForAllInputs (DataPushPre (place___rem_pio2_large.pc code 340))) (callEffect (fun _ => (place___rem_pio2_large.sym "scalbn")) (place___rem_pio2_large.pc code 341))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___rem_pio2_large.pc code 340) (place___rem_pio2_large.sym "scalbn") (place___rem_pio2_large.pc code 341)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x3F, 0xD5, 0xFF, 0xFF]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___rem_pio2_large.pc code 340) 0xffffd53f (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___rem_pio2_large.pc code 340) 0xffffd53f (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.sym "scalbn") f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 67) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b75_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 341) (movsdXmmM64Effect (π.pc code 341) 8 3 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 341) (ForAllInputs (DataLoadPre (π.pc code 341) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 341) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 341) 8 3 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b75_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 75)) (place___rem_pio2_large.pc code 341)
      [0xF2, 0x0F, 0x10, 0x1D, 0x6F, 0x23, 0x00, 0x00] (o_b75_0 place___rem_pio2_large)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 342) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 341) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 341) (fun s => AddrMode.addr (.rip (place___rem_pio2_large.rel32 code 21)) s ((place___rem_pio2_large.pc code 341) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2_large.pc code 341) 8 3 (.rip (place___rem_pio2_large.rel32 code 21)))
      [] [] [.xmm 3, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 341) 8 3 (.rip (place___rem_pio2_large.rel32 code 21))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x1D, 0x6F, 0x23, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2_large.pc code 341) 3 (.rip (place___rem_pio2_large.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2_large.pc code 341) 3 (.rip (place___rem_pio2_large.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 342) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 342) (movR32M32LowEffect (π.pc code 342) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 342) (ForAllInputs (DataLoadPre (π.pc code 342) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 342) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 342) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b75_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 342)
      [0x8B, 0x34, 0x24] (o_b75_1 place___rem_pio2_large)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 343) := by
  have f1 := (spec_8B3424 (place___rem_pio2_large.pc code 342)).facts
  have r1 := (spec_8B3424 (place___rem_pio2_large.pc code 342)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 343) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 343) (movR32M32Effect (π.pc code 343) 9 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 343) (ForAllInputs (DataLoadPre (π.pc code 343) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 343) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 343) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b75_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 343)
      [0x44, 0x8B, 0x4C, 0x24, 0x18] (o_b75_2 place___rem_pio2_large)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 344) := by
  have f2 := (spec_448B4C2418 (place___rem_pio2_large.pc code 343)).facts
  have r2 := (spec_448B4C2418 (place___rem_pio2_large.pc code 343)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 344) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 344) (movR32M32LowEffect (π.pc code 344) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 344) (ForAllInputs (DataLoadPre (π.pc code 344) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 344) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 344) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b75_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 344)
      [0x8B, 0x4C, 0x24, 0x08] (o_b75_3 place___rem_pio2_large)
      rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 345) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 344) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 344) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place___rem_pio2_large.pc code 344) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place___rem_pio2_large.pc code 344) 1 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place___rem_pio2_large.pc code 344) 1 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x4C, 0x24, 0x08]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place___rem_pio2_large.pc code 344) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place___rem_pio2_large.pc code 344) 1 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 345) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 345) (comisdXmmXmmEffect (π.pc code 345) 4 0 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 64) (.out (π.pc code 345) (comisdXmmXmmEffect (π.pc code 345) 4 0 3) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 3, .mxcsr] []) (.flag .CF)) #v[23, 55, 39]
    (.letOp (n := 65) (.exec (π.pc code 345) (FpMasked (fun s => s.RIP = (π.pc code 345))) (comisdXmmXmmEffect (π.pc code 345) 4 0 3) (Reg.operands [.xmm 0, .xmm 3, .mxcsr] [])) #v[23, 55, 39]
    (.nil)))

theorem instr_b75_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 345)
      [0x66, 0x0F, 0x2F, 0xC3] (o_b75_4 place___rem_pio2_large)
      rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 346) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 345) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 345))) (comisdXmmXmmEffect (place___rem_pio2_large.pc code 345) 4 0 3)
      [.xmm 0, .xmm 3, .mxcsr] [] [.mxcsr, .flags, .rip] :=
    ((comisdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 345) 4 0 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x2F, 0xC3]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (comisd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 345) 0xc3 (by kernel_decide)) comisdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (comisd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 345) 0xc3 (by kernel_decide)) comisdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 346) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 346) (movR64M64Effect (π.pc code 346) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 346) (ForAllInputs (DataLoadPre (π.pc code 346) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 346) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 346) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b75_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(1, 61), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 346)
      [0x48, 0x8B, 0x54, 0x24, 0x10] (o_b75_5 place___rem_pio2_large)
      rmap%[(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 347) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 346) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 346) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place___rem_pio2_large.pc code 346) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place___rem_pio2_large.pc code 346) 2 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place___rem_pio2_large.pc code 346) 2 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x54, 0x24, 0x10]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___rem_pio2_large.pc code 346) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___rem_pio2_large.pc code 346) 0x48 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 347) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b75 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .letOp (n := 68) (.pure (condOp 2)) #v[64]
    (.terminate (.condBr (Fin.last 68) ⟨.local 77, RegMap.args [(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 76, RegMap.args [(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩))

theorem last_b75 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 347)
      [0x72, 0x3A] (t_b75 place___rem_pio2_large) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x72, 0x3A])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 347) 2 0x3a))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 347) 2 0x3a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 68) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 77) (fall := place___rem_pio2_large.blockAddr code 76) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b76_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 348) (movsdXmmM64Effect (π.pc code 348) 8 2 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 348) (ForAllInputs (DataLoadPre (π.pc code 348) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 348) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 348) 8 2 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b76_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 76)) (place___rem_pio2_large.pc code 348)
      [0xF2, 0x0F, 0x10, 0x15, 0x48, 0x23, 0x00, 0x00] (o_b76_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 349) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 348) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 348) (fun s => AddrMode.addr (.rip (place___rem_pio2_large.rel32 code 22)) s ((place___rem_pio2_large.pc code 348) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2_large.pc code 348) 8 2 (.rip (place___rem_pio2_large.rel32 code 22)))
      [] [] [.xmm 2, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 348) 8 2 (.rip (place___rem_pio2_large.rel32 code 22))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x15, 0x48, 0x23, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2_large.pc code 348) 2 (.rip (place___rem_pio2_large.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2_large.pc code 348) 2 (.rip (place___rem_pio2_large.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 349) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 349) (pxorXmmXmmEffect (π.pc code 349) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 349) (fun s => s.RIP = (π.pc code 349)) (pxorXmmXmmEffect (π.pc code 349) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b76_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 349)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b76_1 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 350) := by
  have f1 := (spec_660FEFC9 (place___rem_pio2_large.pc code 349)).facts
  have r1 := (spec_660FEFC9 (place___rem_pio2_large.pc code 349)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 350) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 350) (addR32Imm8Effect (π.pc code 350) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 350) (fun s => s.RIP = (π.pc code 350)) (addR32Imm8Effect (π.pc code 350) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b76_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 350)
      [0x41, 0x83, 0xC5, 0x01] (o_b76_2 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 351) := by
  have f2 := (spec_4183C501 (place___rem_pio2_large.pc code 350)).facts
  have r2 := (spec_4183C501 (place___rem_pio2_large.pc code 350)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 351) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 351) (addR32Imm8Effect (π.pc code 351) 3 6 0x18) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 351) (fun s => s.RIP = (π.pc code 351)) (addR32Imm8Effect (π.pc code 351) 3 6 0x18) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b76_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 351)
      [0x83, 0xC6, 0x18] (o_b76_3 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 352) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 351) (fun s => s.RIP = (place___rem_pio2_large.pc code 351)) (addR32Imm8Effect (place___rem_pio2_large.pc code 351) 3 6 0x18)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place___rem_pio2_large.pc code 351) 3 6 0x18).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC6, 0x18]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place___rem_pio2_large.pc code 351) 0xc6 0x18 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place___rem_pio2_large.pc code 351) 0xc6 0x18 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 352) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 352) (mulsdXmmXmmEffect (π.pc code 352) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 64) (.out (π.pc code 352) (mulsdXmmXmmEffect (π.pc code 352) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[55, 23, 39]
    (.letOp (n := 65) (.exec (π.pc code 352) (FpMasked (fun s => s.RIP = (π.pc code 352))) (mulsdXmmXmmEffect (π.pc code 352) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.nil)))

theorem instr_b76_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 352)
      [0xF2, 0x0F, 0x59, 0xD0] (o_b76_4 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 353) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 352) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 352))) (mulsdXmmXmmEffect (place___rem_pio2_large.pc code 352) 4 2 0)
      [.xmm 2, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 352) 4 2 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD0]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 352) 0xd0 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 352) 0xd0 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 353) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 353) (cvttsd2siR32XmmEffect (π.pc code 353) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[64, 63]
    (.letOp (n := 67) (.out (π.pc code 353) (cvttsd2siR32XmmEffect (π.pc code 353) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.xmm 2, .mxcsr] []) (.reg (.gpr 0))) #v[64, 63]
    (.letOp (n := 68) (.exec (π.pc code 353) (FpMasked (fun s => s.RIP = (π.pc code 353))) (cvttsd2siR32XmmEffect (π.pc code 353) 4 0 2) (Reg.operands [.xmm 2, .mxcsr] [])) #v[64, 63]
    (.nil)))

theorem instr_b76_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 353)
      [0xF2, 0x0F, 0x2C, 0xC2] (o_b76_5 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 354) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 353) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 353))) (cvttsd2siR32XmmEffect (place___rem_pio2_large.pc code 353) 4 0 2)
      [.xmm 2, .mxcsr] [] [.mxcsr, .reg 0, .rip] :=
    ((cvttsd2siR32XmmEffect_footprint (place___rem_pio2_large.pc code 353) 4 0 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2C, 0xC2]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvttsd2si_r32_xmm_effect_step (place___rem_pio2_large.pc code 353) 0xc2 (by kernel_decide)) cvttsd2siR32XmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvttsd2si_r32_xmm_effect_exact (place___rem_pio2_large.pc code 353) 0xc2 (by kernel_decide)) cvttsd2siR32XmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 354) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 354) (cvtsi2sdXmmR32Effect (π.pc code 354) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 67, 66]
    (.letOp (n := 70) (.out (π.pc code 354) (cvtsi2sdXmmR32Effect (π.pc code 354) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 0, .mxcsr] []) (.reg (.xmm 1))) #v[57, 67, 66]
    (.letOp (n := 71) (.exec (π.pc code 354) (FpMasked (fun s => s.RIP = (π.pc code 354))) (cvtsi2sdXmmR32Effect (π.pc code 354) 4 1 0) (Reg.operands [.xmm 1, .gpr 0, .mxcsr] [])) #v[57, 67, 66]
    (.nil)))

theorem instr_b76_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 57), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 354)
      [0xF2, 0x0F, 0x2A, 0xC8] (o_b76_6 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 70), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 355) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 354) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 354))) (cvtsi2sdXmmR32Effect (place___rem_pio2_large.pc code 354) 4 1 0)
      [.xmm 1, .gpr 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((cvtsi2sdXmmR32Effect_footprint (place___rem_pio2_large.pc code 354) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2A, 0xC8]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtsi2sd_xmm_r32_effect_step (place___rem_pio2_large.pc code 354) 0xc8 (by kernel_decide)) cvtsi2sdXmmR32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtsi2sd_xmm_r32_effect_exact (place___rem_pio2_large.pc code 354) 0xc8 (by kernel_decide)) cvtsi2sdXmmR32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f6 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 70), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 355) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 355) (mulsdXmmXmmEffect (π.pc code 355) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[70, 26, 69]
    (.letOp (n := 73) (.out (π.pc code 355) (mulsdXmmXmmEffect (π.pc code 355) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[70, 26, 69]
    (.letOp (n := 74) (.exec (π.pc code 355) (FpMasked (fun s => s.RIP = (π.pc code 355))) (mulsdXmmXmmEffect (π.pc code 355) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[70, 26, 69]
    (.nil)))

theorem instr_b76_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 70), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 355)
      [0xF2, 0x0F, 0x59, 0xCB] (o_b76_7 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 356) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 355) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 355))) (mulsdXmmXmmEffect (place___rem_pio2_large.pc code 355) 4 1 3)
      [.xmm 1, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 355) 4 1 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xCB]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 355) 0xcb (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 355) 0xcb (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f7 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 356) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 356) (subsdXmmXmmEffect (π.pc code 356) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 73, 72]
    (.letOp (n := 76) (.out (π.pc code 356) (subsdXmmXmmEffect (π.pc code 356) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 73, 72]
    (.letOp (n := 77) (.exec (π.pc code 356) (FpMasked (fun s => s.RIP = (π.pc code 356))) (subsdXmmXmmEffect (π.pc code 356) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 73, 72]
    (.nil)))

theorem instr_b76_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 356)
      [0xF2, 0x0F, 0x5C, 0xC1] (o_b76_8 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 76), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 357) := by
  have f8 := (spec_F20F5CC1 (place___rem_pio2_large.pc code 356)).facts
  have r8 := (spec_F20F5CC1 (place___rem_pio2_large.pc code 356)).run cm blockCode
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f8 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 76), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 357) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 80 :=
  .letOp (n := 78) (.out (π.pc code 357) (unpcklpdXmmXmmEffect (π.pc code 357) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2] []) (.reg (.xmm 0))) #v[76, 64]
    (.letOp (n := 79) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (unpcklpdXmmXmmEffect (π.pc code 357) 4 0 2) (Reg.operands [.xmm 0, .xmm 2] [])) #v[76, 64]
    (.nil))

theorem instr_b76_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 76), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 357)
      [0x66, 0x0F, 0x14, 0xC2] (o_b76_9 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 78), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 358) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 357) (fun s => s.RIP = (place___rem_pio2_large.pc code 357)) (unpcklpdXmmXmmEffect (place___rem_pio2_large.pc code 357) 4 0 2)
      [.xmm 0, .xmm 2] [] [.xmm 0, .rip] :=
    ((unpcklpdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 357) 4 0 2).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x14, 0xC2]) f9
    (fun tsc pf => (StepEffectAt.of_sse2 (unpcklpd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 357) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (unpcklpd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 357) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f9 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 78), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 358) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 80 83 :=
  .letOp (n := 80) (.out (π.pc code 358) (cvttpd2dqXmmXmmEffect (π.pc code 358) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[78, 75]
    (.letOp (n := 81) (.out (π.pc code 358) (cvttpd2dqXmmXmmEffect (π.pc code 358) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[78, 75]
    (.letOp (n := 82) (.exec (π.pc code 358) (FpMasked (fun s => s.RIP = (π.pc code 358))) (cvttpd2dqXmmXmmEffect (π.pc code 358) 4 0 0) (Reg.operands [.xmm 0, .mxcsr] [])) #v[78, 75]
    (.nil)))

theorem instr_b76_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) engineMachine cm blockCode rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 78), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 358)
      [0x66, 0x0F, 0xE6, 0xC0] (o_b76_10 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 359) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 358) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 358))) (cvttpd2dqXmmXmmEffect (place___rem_pio2_large.pc code 358) 4 0 0)
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvttpd2dqXmmXmmEffect_footprint (place___rem_pio2_large.pc code 358) 4 0 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xE6, 0xC0]) f10
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvttpd2dq_xmm_xmm_effect_step (place___rem_pio2_large.pc code 358) 0xc0 (by kernel_decide)) cvttpd2dqXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvttpd2dq_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 358) 0xc0 (by kernel_decide)) cvttpd2dqXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f10 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 81) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 359) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b76_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 83 84 :=
  .letOp (n := 83) (.exec (π.pc code 359) (ForAllInputs (DataStorePre (π.pc code 359) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x50)) s ((π.pc code 359) + BitVec.ofNat 64 6)) 8)) (movqM64XmmEffect (π.pc code 359) 6 0 (.sib 4 (some 2) 2 (.d8 0x50))) (Reg.operands [.xmm 0, .gpr 4, .gpr 2] [])) #v[81, 4, 2]
    (.nil)

theorem instr_b76_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 83) engineMachine cm blockCode rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 359)
      [0x66, 0x0F, 0xD6, 0x44, 0x94, 0x50] (o_b76_11 place___rem_pio2_large)
      rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 360) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 359) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 359) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x50)) s ((place___rem_pio2_large.pc code 359) + BitVec.ofNat 64 6)) 8)) (movqM64XmmEffect (place___rem_pio2_large.pc code 359) 6 0 (.sib 4 (some 2) 2 (.d8 0x50)))
      [.xmm 0, .gpr 4, .gpr 2] [] [.rip] :=
    ((movqM64XmmEffect_footprint (place___rem_pio2_large.pc code 359) 6 0 (.sib 4 (some 2) 2 (.d8 0x50))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xD6, 0x44, 0x94, 0x50]) f11
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movq_m64_xmm_effect_step_data (place___rem_pio2_large.pc code 359) 0 (.sib 4 (some 2) 2 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movq_m64_xmm_effect_exact_data (place___rem_pio2_large.pc code 359) 0 (.sib 4 (some 2) 2 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 83) (InstrInsideOn.exec (n := 83) (ρ' := rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 360) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b76 (_π : Placement) : Body LinuxUser.KernelData 84 :=
  .terminate (.br ⟨.local 72, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩)

theorem last_b76 (cm blockCode : CodeMap) :
    InstrLast (n := 84) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 360)
      [0xE9, 0x53, 0xFF, 0xFF, 0xFF] (t_b76 place___rem_pio2_large) := by
  have r12 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x53, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2_large.pc code 360) 0xffffff53 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2_large.pc code 360) 0xffffff53 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 84) r12 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 72) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b77_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 361) (cvttsd2siR32XmmEffect (π.pc code 361) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 361) (cvttsd2siR32XmmEffect (π.pc code 361) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0, .mxcsr] []) (.reg (.gpr 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 361) (FpMasked (fun s => s.RIP = (π.pc code 361))) (cvttsd2siR32XmmEffect (π.pc code 361) 4 0 0) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.nil)))

theorem instr_b77_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 77)) (place___rem_pio2_large.pc code 361)
      [0xF2, 0x0F, 0x2C, 0xC0] (o_b77_0 place___rem_pio2_large)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 362) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 361) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 361))) (cvttsd2siR32XmmEffect (place___rem_pio2_large.pc code 361) 4 0 0)
      [.xmm 0, .mxcsr] [] [.mxcsr, .reg 0, .rip] :=
    ((cvttsd2siR32XmmEffect_footprint (place___rem_pio2_large.pc code 361) 4 0 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2C, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvttsd2si_r32_xmm_effect_step (place___rem_pio2_large.pc code 361) 0xc0 (by kernel_decide)) cvttsd2siR32XmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvttsd2si_r32_xmm_effect_exact (place___rem_pio2_large.pc code 361) 0xc0 (by kernel_decide)) cvttsd2siR32XmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 362) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b77_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 362) (ForAllInputs (DataStorePre (π.pc code 362) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x50)) s ((π.pc code 362) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 362) 0 (.sib 4 (some 2) 2 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 4, .gpr 2] [])) #v[56, 4, 2]
    (.nil)

theorem instr_b77_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 362)
      [0x89, 0x44, 0x94, 0x50] (o_b77_1 place___rem_pio2_large)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 363) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 362) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 362) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x50)) s ((place___rem_pio2_large.pc code 362) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place___rem_pio2_large.pc code 362) 0 (.sib 4 (some 2) 2 (.d8 0x50)))
      [.gpr 0, .gpr 4, .gpr 2] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place___rem_pio2_large.pc code 362) 0 (.sib 4 (some 2) 2 (.d8 0x50))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x94, 0x50]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place___rem_pio2_large.pc code 362) 0 (.sib 4 (some 2) 2 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place___rem_pio2_large.pc code 362) 0 (.sib 4 (some 2) 2 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 363) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b77 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 72, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b77 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 363)
      [0xE9, 0x46, 0xFF, 0xFF, 0xFF] (t_b77 place___rem_pio2_large) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x46, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2_large.pc code 363) 0xffffff46 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2_large.pc code 363) 0xffffff46 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 72) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b78_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 364) (pxorXmmXmmEffect (π.pc code 364) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (pxorXmmXmmEffect (π.pc code 364) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b78_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 78)) (place___rem_pio2_large.pc code 364)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b78_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 365) := by
  have f0 := (spec_660FEFC0 (place___rem_pio2_large.pc code 364)).facts
  have r0 := (spec_660FEFC0 (place___rem_pio2_large.pc code 364)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 365) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b78_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 365) (cvtsi2sdXmmM32Effect (π.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 15, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 15, 0]
    (.letOp (n := 58) (.out (π.pc code 365) (cvtsi2sdXmmM32Effect (π.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 15, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 15, 0]
    (.letOp (n := 59) (.exec (π.pc code 365) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 365) (fun s => AddrMode.addr (.sib 15 (some 0) 2 .none) s ((π.pc code 365) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 15, .gpr 0] [])) #v[55, 39, 15, 0]
    (.nil)))

theorem instr_b78_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 365)
      [0xF2, 0x41, 0x0F, 0x2A, 0x04, 0x87] (o_b78_1 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 366) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 365) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 365) (fun s => AddrMode.addr (.sib 15 (some 0) 2 .none) s ((place___rem_pio2_large.pc code 365) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (place___rem_pio2_large.pc code 365) 6 0 (.sib 15 (some 0) 2 .none))
      [.xmm 0, .mxcsr, .gpr 15, .gpr 0] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvtsi2sdXmmM32Effect_footprint (place___rem_pio2_large.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x41, 0x0F, 0x2A, 0x04, 0x87]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_rex_effect_step_data (place___rem_pio2_large.pc code 365) 0x41 (by kernel_decide) 0 (.sib 15 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_rex_effect_exact_data (place___rem_pio2_large.pc code 365) 0x41 (by kernel_decide) 0 (.sib 15 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 366) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b78_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 63 :=
  .letOp (n := 60) (.out (π.pc code 366) (mulsdXmmXmmEffect (π.pc code 366) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[58, 24, 57]
    (.letOp (n := 61) (.out (π.pc code 366) (mulsdXmmXmmEffect (π.pc code 366) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[58, 24, 57]
    (.letOp (n := 62) (.exec (π.pc code 366) (FpMasked (fun s => s.RIP = (π.pc code 366))) (mulsdXmmXmmEffect (π.pc code 366) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[58, 24, 57]
    (.nil)))

theorem instr_b78_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 366)
      [0xF2, 0x0F, 0x59, 0xC1] (o_b78_2 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 367) := by
  have f2 := (spec_F20F59C1 (place___rem_pio2_large.pc code 366)).facts
  have r2 := (spec_F20F59C1 (place___rem_pio2_large.pc code 366)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 61) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 367) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b78_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 367) (mulsdXmmXmmEffect (π.pc code 367) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 25, 60]
    (.letOp (n := 64) (.out (π.pc code 367) (mulsdXmmXmmEffect (π.pc code 367) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[24, 25, 60]
    (.letOp (n := 65) (.exec (π.pc code 367) (FpMasked (fun s => s.RIP = (π.pc code 367))) (mulsdXmmXmmEffect (π.pc code 367) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 25, 60]
    (.nil)))

theorem instr_b78_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 367)
      [0xF2, 0x0F, 0x59, 0xCA] (o_b78_3 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 368) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 367) (FpMasked (fun s => s.RIP = (place___rem_pio2_large.pc code 367))) (mulsdXmmXmmEffect (place___rem_pio2_large.pc code 367) 4 1 2)
      [.xmm 1, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 367) 4 1 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xCA]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 367) 0xca (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 367) 0xca (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 368) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b78_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 368) (ForAllInputs (DataStorePre (π.pc code 368) (fun s => AddrMode.addr (.sib 12 (some 0) 3 .none) s ((π.pc code 368) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 368) 6 0 (.sib 12 (some 0) 3 .none)) (Reg.operands [.xmm 0, .gpr 12, .gpr 0] [])) #v[61, 12, 0]
    (.nil)

theorem instr_b78_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 368)
      [0xF2, 0x41, 0x0F, 0x11, 0x04, 0xC4] (o_b78_4 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 369) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 368) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 368) (fun s => AddrMode.addr (.sib 12 (some 0) 3 .none) s ((place___rem_pio2_large.pc code 368) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (place___rem_pio2_large.pc code 368) 6 0 (.sib 12 (some 0) 3 .none))
      [.xmm 0, .gpr 12, .gpr 0] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place___rem_pio2_large.pc code 368) 6 0 (.sib 12 (some 0) 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x41, 0x0F, 0x11, 0x04, 0xC4]) f4
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_rex_effect_step_data (place___rem_pio2_large.pc code 368) 0x41 (by kernel_decide) 0 (.sib 12 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_rex_effect_exact_data (place___rem_pio2_large.pc code 368) 0x41 (by kernel_decide) 0 (.sib 12 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 369) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b78 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 369) (subR64Imm8Effect (π.pc code 369) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 68) (.exec (π.pc code 369) (fun s => s.RIP = (π.pc code 369)) (subR64Imm8Effect (π.pc code 369) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 79, RegMap.args [(0, 67), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))

theorem last_b78 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 369)
      [0x48, 0x83, 0xE8, 0x01] (t_b78 place___rem_pio2_large) := by
  have f5 := (spec_4883E801 (place___rem_pio2_large.pc code 369)).facts
  have r5 := (spec_4883E801 (place___rem_pio2_large.pc code 369)).run cm blockCode
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 67), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2_large.pc code 370)) f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 69) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b79_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 370) (testR32R32Effect (π.pc code 370) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (testR32R32Effect (π.pc code 370) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b79_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 79)) (place___rem_pio2_large.pc code 370)
      [0x85, 0xC0] (o_b79_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 371) := by
  have f0 := (spec_85C0 (place___rem_pio2_large.pc code 370)).facts
  have r0 := (spec_85C0 (place___rem_pio2_large.pc code 370)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 371) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b79 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 78, RegMap.args [(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 80, RegMap.args [(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b79 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 371)
      [0x79, 0xE0] (t_b79 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x79, 0xE0])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 371) 9 0xe0))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 371) 9 0xe0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 78) (fall := place___rem_pio2_large.blockAddr code 80) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b80_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 372) (leaR64Effect (π.pc code 372) 10 (.abs (some 7) 3 0x0)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (leaR64Effect (π.pc code 372) 10 (.abs (some 7) 3 0x0)) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b80_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 80)) (place___rem_pio2_large.pc code 372)
      [0x4C, 0x8D, 0x14, 0xFD, 0x00, 0x00, 0x00, 0x00] (o_b80_0 place___rem_pio2_large)
      rmap%[(1, 1), (4, 4), (7, 7), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 373) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 372) (fun s => s.RIP = (place___rem_pio2_large.pc code 372)) (leaR64Effect (place___rem_pio2_large.pc code 372) 10 (.abs (some 7) 3 0x0))
      [.gpr 7] [] [.reg 10, .rip] :=
    ((leaR64Effect_footprint (place___rem_pio2_large.pc code 372) 10 (.abs (some 7) 3 0x0)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x14, 0xFD, 0x00, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___rem_pio2_large.pc code 372) 0x4c (by kernel_decide) 2 (.abs (some 7) 3 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___rem_pio2_large.pc code 372) 0x4c (by kernel_decide) 2 (.abs (some 7) 3 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (4, 4), (7, 7), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 373) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 373) (movR32R32Effect (π.pc code 373) 3 8 13) (EffectPart.reads (.reg (.gpr 8)) [.gpr 13] []) (.reg (.gpr 8))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 373) (fun s => s.RIP = (π.pc code 373)) (movR32R32Effect (π.pc code 373) 3 8 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b80_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (4, 4), (7, 7), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 373)
      [0x45, 0x89, 0xE8] (o_b80_1 place___rem_pio2_large)
      rmap%[(1, 1), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 374) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 373) (fun s => s.RIP = (place___rem_pio2_large.pc code 373)) (movR32R32Effect (place___rem_pio2_large.pc code 373) 3 8 13)
      [.gpr 13] [] [.reg 8, .rip] :=
    ((movR32R32Effect_footprint (place___rem_pio2_large.pc code 373) 3 8 13).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xE8]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___rem_pio2_large.pc code 373) 0x45 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___rem_pio2_large.pc code 373) 0x45 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 374) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 374) (xorR32R32Effect (π.pc code 374) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (xorR32R32Effect (π.pc code 374) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b80_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 374)
      [0x31, 0xD2] (o_b80_2 place___rem_pio2_large)
      rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 375) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 374) (fun s => s.RIP = (place___rem_pio2_large.pc code 374)) (xorR32R32Effect (place___rem_pio2_large.pc code 374) 2 2 2)
      [] [] [.reg 2, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___rem_pio2_large.pc code 374) 2 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) f2
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place___rem_pio2_large.pc code 374) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place___rem_pio2_large.pc code 374) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 375) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 375) (addR64R64Effect (π.pc code 375) 12 10) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 10] []) (.reg (.gpr 12))) #v[12, 55]
    (.letOp (n := 62) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (addR64R64Effect (π.pc code 375) 12 10) (Reg.operands [.gpr 12, .gpr 10] [])) #v[12, 55]
    (.nil))

theorem instr_b80_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 375)
      [0x4D, 0x01, 0xD4] (o_b80_3 place___rem_pio2_large)
      rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 376) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 375) (fun s => s.RIP = (place___rem_pio2_large.pc code 375)) (addR64R64Effect (place___rem_pio2_large.pc code 375) 12 10)
      [.gpr 12, .gpr 10] [] [.reg 12, .flags, .rip] :=
    ((addR64R64Effect_footprint (place___rem_pio2_large.pc code 375) 12 10).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x01, 0xD4]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place___rem_pio2_large.pc code 375) 0x4d 0xd4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place___rem_pio2_large.pc code 375) 0x4d 0xd4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 376) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 376) (leaR64Effect (π.pc code 376) 6 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (leaR64Effect (π.pc code 376) 6 (.rip (π.rel32 code 23))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b80_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (2, 59), (4, 4), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 376)
      [0x48, 0x8D, 0x35, 0xC9, 0x34, 0x00, 0x00] (o_b80_4 place___rem_pio2_large)
      rmap%[(1, 1), (2, 59), (4, 4), (6, 63), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 377) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 376) (fun s => s.RIP = (place___rem_pio2_large.pc code 376)) (leaR64Effect (place___rem_pio2_large.pc code 376) 6 (.rip (place___rem_pio2_large.rel32 code 23)))
      [] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (place___rem_pio2_large.pc code 376) 6 (.rip (place___rem_pio2_large.rel32 code 23))).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x35, 0xC9, 0x34, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___rem_pio2_large.pc code 376) 0x48 (by kernel_decide) 6 (.rip (place___rem_pio2_large.rel32 code 23)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___rem_pio2_large.pc code 376) 0x48 (by kernel_decide) 6 (.rip (place___rem_pio2_large.rel32 code 23)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (2, 59), (4, 4), (6, 63), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 377) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b80 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .terminate (.br ⟨.local 85, RegMap.args [(1, 1), (2, 59), (4, 4), (6, 63), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)

theorem last_b80 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 59), (4, 4), (6, 63), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 377)
      [0xEB, 0x38] (t_b80 place___rem_pio2_large) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x38])
    (fun hl => (jmp_rel8_effect_step_data (place___rem_pio2_large.pc code 377) 0x38 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___rem_pio2_large.pc code 377) 0x38 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 65) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 85) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b81_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 378) (movsdXmmM64Effect (π.pc code 378) 5 0 (.sib 6 (some 0) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 6, .gpr 0] []) (.reg (.xmm 0))) #v[6, 0]
    (.letOp (n := 56) (.exec (π.pc code 378) (ForAllInputs (DataLoadPre (π.pc code 378) (fun s => AddrMode.addr (.sib 6 (some 0) 3 .none) s ((π.pc code 378) + BitVec.ofNat 64 5)) 8)) (movsdXmmM64Effect (π.pc code 378) 5 0 (.sib 6 (some 0) 3 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.nil))

theorem instr_b81_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 81)) (place___rem_pio2_large.pc code 378)
      [0xF2, 0x0F, 0x10, 0x04, 0xC6] (o_b81_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 379) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 378) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 378) (fun s => AddrMode.addr (.sib 6 (some 0) 3 .none) s ((place___rem_pio2_large.pc code 378) + BitVec.ofNat 64 5)) 8)) (movsdXmmM64Effect (place___rem_pio2_large.pc code 378) 5 0 (.sib 6 (some 0) 3 .none))
      [.gpr 6, .gpr 0] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 378) 5 0 (.sib 6 (some 0) 3 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x04, 0xC6]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2_large.pc code 378) 0 (.sib 6 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2_large.pc code 378) 0 (.sib 6 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 379) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b81_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 379) (mulsdXmmM64Effect (π.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 12, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 12, 0]
    (.letOp (n := 58) (.out (π.pc code 379) (mulsdXmmM64Effect (π.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 12, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 12, 0]
    (.letOp (n := 59) (.exec (π.pc code 379) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.sib 12 (some 0) 3 .none) s ((π.pc code 379) + BitVec.ofNat 64 6)) 8))) (mulsdXmmM64Effect (π.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 12, .gpr 0] [])) #v[55, 39, 12, 0]
    (.nil)))

theorem instr_b81_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 379)
      [0xF2, 0x41, 0x0F, 0x59, 0x04, 0xC4] (o_b81_1 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 380) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 379) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 379) (fun s => AddrMode.addr (.sib 12 (some 0) 3 .none) s ((place___rem_pio2_large.pc code 379) + BitVec.ofNat 64 6)) 8))) (mulsdXmmM64Effect (place___rem_pio2_large.pc code 379) 6 0 (.sib 12 (some 0) 3 .none))
      [.xmm 0, .mxcsr, .gpr 12, .gpr 0] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x41, 0x0F, 0x59, 0x04, 0xC4]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_rex_effect_step_data (place___rem_pio2_large.pc code 379) 0x41 (by kernel_decide) 0 (.sib 12 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_rex_effect_exact_data (place___rem_pio2_large.pc code 379) 0x41 (by kernel_decide) 0 (.sib 12 (some 0) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 380) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b81_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 380) (addR64Imm8Effect (π.pc code 380) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 380) (fun s => s.RIP = (π.pc code 380)) (addR64Imm8Effect (π.pc code 380) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b81_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 380)
      [0x48, 0x83, 0xC0, 0x01] (o_b81_2 place___rem_pio2_large)
      rmap%[(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 381) := by
  have f2 := (spec_4883C001 (place___rem_pio2_large.pc code 380)).facts
  have r2 := (spec_4883C001 (place___rem_pio2_large.pc code 380)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 381) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b81 (π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.out (π.pc code 381) (addsdXmmXmmEffect (π.pc code 381) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 58, 57]
    (.letOp (n := 63) (.out (π.pc code 381) (addsdXmmXmmEffect (π.pc code 381) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 58, 57]
    (.letOp (n := 64) (.exec (π.pc code 381) (FpMasked (fun s => s.RIP = (π.pc code 381))) (addsdXmmXmmEffect (π.pc code 381) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 58, 57]
    (.terminate (.br ⟨.local 82, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))))

theorem last_b81 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 381)
      [0xF2, 0x0F, 0x58, 0xC8] (t_b81 place___rem_pio2_large) := by
  have f3 := (spec_F20F58C8 (place___rem_pio2_large.pc code 381)).facts
  have r3 := (spec_F20F58C8 (place___rem_pio2_large.pc code 381)).run cm blockCode
  refine InstrLast.ofInside (n := 62) (InstrLastInside.out (n := 62) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 63) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2_large.pc code 382)) f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 65) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b82_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 382) (cmpR32R32Effect (π.pc code 382) 3 14 0) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 0] []) (.flag .SF)) #v[14, 0]
    (.letOp (n := 56) (.out (π.pc code 382) (cmpR32R32Effect (π.pc code 382) 3 14 0) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 0] []) (.flag .OF)) #v[14, 0]
    (.letOp (n := 57) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (cmpR32R32Effect (π.pc code 382) 3 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.nil)))

theorem instr_b82_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 82)) (place___rem_pio2_large.pc code 382)
      [0x41, 0x39, 0xC6] (o_b82_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 383) := by
  have f0 := (spec_4139C6 (place___rem_pio2_large.pc code 382)).facts
  have r0 := (spec_4139C6 (place___rem_pio2_large.pc code 382)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 383) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b82 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 84, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 83, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b82 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 383)
      [0x7C, 0x04] (t_b82 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7C, 0x04])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 383) 12 0x4))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 383) 12 0x4))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 84) (fall := place___rem_pio2_large.blockAddr code 83) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b83_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 384) (cmpR32R32Effect (π.pc code 384) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 2]
    (.letOp (n := 56) (.out (π.pc code 384) (cmpR32R32Effect (π.pc code 384) 2 0 2) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 2] []) (.flag .SF)) #v[0, 2]
    (.letOp (n := 57) (.out (π.pc code 384) (cmpR32R32Effect (π.pc code 384) 2 0 2) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 2] []) (.flag .OF)) #v[0, 2]
    (.letOp (n := 58) (.exec (π.pc code 384) (fun s => s.RIP = (π.pc code 384)) (cmpR32R32Effect (π.pc code 384) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.nil))))

theorem instr_b83_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 83)) (place___rem_pio2_large.pc code 384)
      [0x39, 0xD0] (o_b83_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 385) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 384) (fun s => s.RIP = (place___rem_pio2_large.pc code 384)) (cmpR32R32Effect (place___rem_pio2_large.pc code 384) 2 0 2)
      [.gpr 0, .gpr 2] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place___rem_pio2_large.pc code 384) 2 0 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xD0]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place___rem_pio2_large.pc code 384) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place___rem_pio2_large.pc code 384) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 385) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b83 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 81, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 84, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b83 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 385)
      [0x7E, 0xE4] (t_b83 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0xE4])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 385) 14 0xe4))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 385) 14 0xe4))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 81) (fall := place___rem_pio2_large.blockAddr code 84) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b84_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 386) (ForAllInputs (DataStorePre (π.pc code 386) (fun s => AddrMode.addr (.sib 4 (some 2) 3 (.d32 0x140)) s ((π.pc code 386) + BitVec.ofNat 64 9)) 8)) (movsdM64XmmEffect (π.pc code 386) 9 1 (.sib 4 (some 2) 3 (.d32 0x140))) (Reg.operands [.xmm 1, .gpr 4, .gpr 2] [])) #v[24, 4, 2]
    (.nil)

theorem instr_b84_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 84)) (place___rem_pio2_large.pc code 386)
      [0xF2, 0x0F, 0x11, 0x8C, 0xD4, 0x40, 0x01, 0x00, 0x00] (o_b84_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 387) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 386) (ForAllInputs (DataStorePre (place___rem_pio2_large.pc code 386) (fun s => AddrMode.addr (.sib 4 (some 2) 3 (.d32 0x140)) s ((place___rem_pio2_large.pc code 386) + BitVec.ofNat 64 9)) 8)) (movsdM64XmmEffect (place___rem_pio2_large.pc code 386) 9 1 (.sib 4 (some 2) 3 (.d32 0x140)))
      [.xmm 1, .gpr 4, .gpr 2] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place___rem_pio2_large.pc code 386) 9 1 (.sib 4 (some 2) 3 (.d32 0x140))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x8C, 0xD4, 0x40, 0x01, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data (place___rem_pio2_large.pc code 386) 1 (.sib 4 (some 2) 3 (.d32 0x140)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data (place___rem_pio2_large.pc code 386) 1 (.sib 4 (some 2) 3 (.d32 0x140)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 387) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b84_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 387) (subR32Imm8Effect (π.pc code 387) 4 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 57) (.exec (π.pc code 387) (fun s => s.RIP = (π.pc code 387)) (subR32Imm8Effect (π.pc code 387) 4 8 0x1) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b84_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 387)
      [0x41, 0x83, 0xE8, 0x01] (o_b84_1 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 388) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 387) (fun s => s.RIP = (place___rem_pio2_large.pc code 387)) (subR32Imm8Effect (place___rem_pio2_large.pc code 387) 4 8 0x1)
      [.gpr 8] [] [.reg 8, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place___rem_pio2_large.pc code 387) 4 8 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xE8, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_rex_effect_step (place___rem_pio2_large.pc code 387) 0x41 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_rex_effect_exact (place___rem_pio2_large.pc code 387) 0x41 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 388) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b84_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 388) (addR64Imm8Effect (π.pc code 388) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 388) (fun s => s.RIP = (π.pc code 388)) (addR64Imm8Effect (π.pc code 388) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b84_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 388)
      [0x48, 0x83, 0xC2, 0x01] (o_b84_2 place___rem_pio2_large)
      rmap%[(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 389) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 388) (fun s => s.RIP = (place___rem_pio2_large.pc code 388)) (addR64Imm8Effect (place___rem_pio2_large.pc code 388) 2 0x1)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___rem_pio2_large.pc code 388) 2 0x1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC2, 0x01]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___rem_pio2_large.pc code 388) 0x48 0xc2 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___rem_pio2_large.pc code 388) 0x48 0xc2 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 389) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b84 (π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.out (π.pc code 389) (subR64Imm8Effect (π.pc code 389) 12 0x8) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 389) (fun s => s.RIP = (π.pc code 389)) (subR64Imm8Effect (π.pc code 389) 12 0x8) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 85, RegMap.args [(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 60), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩)))

theorem last_b84 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 389)
      [0x49, 0x83, 0xEC, 0x08] (t_b84 place___rem_pio2_large) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 389) (fun s => s.RIP = (place___rem_pio2_large.pc code 389)) (subR64Imm8Effect (place___rem_pio2_large.pc code 389) 12 0x8)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___rem_pio2_large.pc code 389) 12 0x8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEC, 0x08]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___rem_pio2_large.pc code 389) 0x49 0xec 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___rem_pio2_large.pc code 389) 0x49 0xec 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 60) (InstrLastInside.out (n := 60) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 61) (ρ' := rmap%[(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 60), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2_large.pc code 390)) f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 62) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b85_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 390) (testR32R32Effect (π.pc code 390) 3 8 8) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 8] []) (.flag .SF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (testR32R32Effect (π.pc code 390) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.nil))

theorem instr_b85_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 85)) (place___rem_pio2_large.pc code 390)
      [0x45, 0x85, 0xC0] (o_b85_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 391) := by
  have f0 := (spec_4585C0 (place___rem_pio2_large.pc code 390)).facts
  have r0 := (spec_4585C0 (place___rem_pio2_large.pc code 390)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 391) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b85 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 87, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 86, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b85 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 391)
      [0x78, 0x08] (t_b85 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x08])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 391) 8 0x8))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 391) 8 0x8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 87) (fall := place___rem_pio2_large.blockAddr code 86) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b86_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 392) (xorR32R32Effect (π.pc code 392) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (xorR32R32Effect (π.pc code 392) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b86_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 86)) (place___rem_pio2_large.pc code 392)
      [0x31, 0xC0] (o_b86_0 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 393) := by
  have f0 := (spec_31C0 (place___rem_pio2_large.pc code 392)).facts
  have r0 := (spec_31C0 (place___rem_pio2_large.pc code 392)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 393) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b86_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 393) (pxorXmmXmmEffect (π.pc code 393) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 393) (fun s => s.RIP = (π.pc code 393)) (pxorXmmXmmEffect (π.pc code 393) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b86_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 393)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b86_1 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 394) := by
  have f1 := (spec_660FEFC9 (place___rem_pio2_large.pc code 393)).facts
  have r1 := (spec_660FEFC9 (place___rem_pio2_large.pc code 393)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 394) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b86 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 82, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b86 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 394)
      [0xEB, 0xD5] (t_b86 place___rem_pio2_large) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xD5])
    (fun hl => (jmp_rel8_effect_step_data (place___rem_pio2_large.pc code 394) 0xd5 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___rem_pio2_large.pc code 394) 0xd5 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 82) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b87_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 395) (movR32M32LowEffect (π.pc code 395) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 395) (ForAllInputs (DataLoadPre (π.pc code 395) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 395) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 395) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b87_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 87)) (place___rem_pio2_large.pc code 395)
      [0x8B, 0x44, 0x24, 0x40] (o_b87_0 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 396) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 395) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 395) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place___rem_pio2_large.pc code 395) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place___rem_pio2_large.pc code 395) 0 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (place___rem_pio2_large.pc code 395) 0 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x44, 0x24, 0x40]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place___rem_pio2_large.pc code 395) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place___rem_pio2_large.pc code 395) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 396) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b87_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 61 :=
  .letOp (n := 57) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))))

theorem instr_b87_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 396)
      [0x83, 0xF8, 0x02] (o_b87_1 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 397) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 396) (fun s => s.RIP = (place___rem_pio2_large.pc code 396)) (cmpR32Imm8Effect (place___rem_pio2_large.pc code 396) 3 0 0x2)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___rem_pio2_large.pc code 396) 3 0 0x2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___rem_pio2_large.pc code 396) 0xf8 0x2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___rem_pio2_large.pc code 396) 0xf8 0x2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 59) f1 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 397) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b87 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 91, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 88, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b87 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 397)
      [0x7F, 0x18] (t_b87 place___rem_pio2_large) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x18])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 397) 15 0x18))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 397) 15 0x18))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 91) (fall := place___rem_pio2_large.blockAddr code 88) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b88_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 398) (testR32R32Effect (π.pc code 398) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 398) (testR32R32Effect (π.pc code 398) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 398) (testR32R32Effect (π.pc code 398) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (testR32R32Effect (π.pc code 398) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))))

theorem instr_b88_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 88)) (place___rem_pio2_large.pc code 398)
      [0x85, 0xC0] (o_b88_0 place___rem_pio2_large)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 399) := by
  have f0 := (spec_85C0 (place___rem_pio2_large.pc code 398)).facts
  have r0 := (spec_85C0 (place___rem_pio2_large.pc code 398)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 399) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b88 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 104, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b88 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 399)
      [0x0F, 0x8F, 0xA7, 0x00, 0x00, 0x00] (t_b88 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xA7, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___rem_pio2_large.pc code 399) 15 0xa7))
    (fun _ => (jcc_rel32_effect_exact (place___rem_pio2_large.pc code 399) 15 0xa7))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 104) (fall := place___rem_pio2_large.blockAddr code 89) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
