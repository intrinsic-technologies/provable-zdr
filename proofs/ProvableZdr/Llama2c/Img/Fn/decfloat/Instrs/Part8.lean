/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.decfloat
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.decfloat

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4531C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xC9] (fun s => s.RIP = p) (xorR32R32Effect p 3 9 9)
      [] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 9).facts pre_rip)

private theorem spec_418D45FF (p : BitVec 64) :
    EngineSpec p [0x41, 0x8D, 0x45, 0xFF] (fun s => s.RIP = p) (leaR32Effect p 4 0 (.base 13 (.d8 0xff)))
      [.gpr 13] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x45, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x41 (by kernel_decide) 0 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x41 (by kernel_decide) 0 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 4 0 (.base 13 (.d8 0xff))).facts pre_rip)

private theorem spec_25FF070000 (p : BitVec 64) :
    EngineSpec p [0x25, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andEaxImm32Effect p 0x7ff)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step p 0x7ff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact p 0x7ff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andEaxImm32Effect_footprint p 0x7ff).facts pre_rip)

private theorem spec_C7042401000000 (p : BitVec 64) :
    EngineSpec p [0xC7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect p 7 (.sib 4 none 0 .none) 0x1)
      [.gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data p (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data p (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32Imm32Effect_footprint p 7 (.sib 4 none 0 .none) 0x1).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_BF7F000000 (p : BitVec 64) :
    EngineSpec p [0xBF, 0x7F, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 7 0x7f)
      [] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x7F, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbf (by kernel_decide) 0x7f) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbf (by kernel_decide) 0x7f) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 7 0x7f).facts pre_rip)

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_F20F2A442454 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54] (FpMasked (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s (p + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect p 6 0 (.sib 4 none 0 (.d8 0x54)))
      [.xmm 0, .mxcsr, .gpr 4] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_effect_step_data p 0 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_effect_exact_data p 0 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cvtsi2sdXmmM32Effect_footprint p 6 0 (.sib 4 none 0 (.d8 0x54))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))

private theorem spec_F20F11442410 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s (p + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect p 6 0 (.sib 4 none 0 (.d8 0x10)))
      [.xmm 0, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data p 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data p 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsdM64XmmEffect_footprint p 6 0 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_418D442404 (p : BitVec 64) :
    EngineSpec p [0x41, 0x8D, 0x44, 0x24, 0x04] (fun s => s.RIP = p) (leaR32Effect p 5 0 (.sib 12 none 0 (.d8 0x4)))
      [.gpr 12] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x44, 0x24, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 5 0 (.sib 12 none 0 (.d8 0x4))).facts pre_rip)

private theorem spec_4439E8 (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xE8] (fun s => s.RIP = p) (cmpR32R32Effect p 3 0 13)
      [.gpr 0, .gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xE8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 0 13).facts pre_rip)

private theorem spec_85C9 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC9] (fun s => s.RIP = p) (testR32R32Effect p 2 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 1 1).facts pre_rip)

private theorem spec_4585ED (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xED] (fun s => s.RIP = p) (testR32R32Effect p 3 13 13)
      [.gpr 13, .gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xED]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 13 13).facts pre_rip)

private theorem spec_4983BC24C000000000 (p : BitVec 64) :
    EngineSpec p [0x49, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xc0)) s (p + BitVec.ofNat 64 9)) 8)) (cmpMImm8Effect p 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0)
      [.gpr 12] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_imm8_effect_step_data p 0x49 (by kernel_decide) (.sib 12 none 0 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_imm8_effect_exact_data p 0x49 (by kernel_decide) (.sib 12 none 0 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpMImm8Effect64_footprint p 9 (.sib 12 none 0 (.d32 0xc0)) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_49836C240801 (p : BitVec 64) :
    EngineSpec p [0x49, 0x83, 0x6C, 0x24, 0x08, 0x01] (ForAllInputs (DataRmwPre p (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s (p + BitVec.ofNat 64 6)) 8)) (subMImm8Effect p 6 64 (.sib 12 none 0 (.d8 0x8)) 0x1)
      [.gpr 12] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0x6C, 0x24, 0x08, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (sub_m64_imm8_effect_step_data p 0x49 (by kernel_decide) (.sib 12 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (sub_m64_imm8_effect_exact_data p 0x49 (by kernel_decide) (.sib 12 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subMImm8Effect64_footprint p 6 (.sib 12 none 0 (.d8 0x8)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))

noncomputable def t_b174 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 560) (movR32Imm32Effect (π.pc code 560) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 560) (fun s => s.RIP = (π.pc code 560)) (movR32Imm32Effect (π.pc code 560) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 175, RegMap.args [(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] 61⟩)))

theorem last_b174 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 560)
      [0xB9, 0x01, 0x00, 0x00, 0x00] (t_b174 place_decfloat) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 560) (fun s => s.RIP = (place_decfloat.pc code 560)) (movR32Imm32Effect (place_decfloat.pc code 560) 5 1 0x1)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 560) 5 1 0x1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x01, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_decfloat.pc code 560) 0xb9 (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_decfloat.pc code 560) 0xb9 (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)]) (p' := (place_decfloat.pc code 561)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b175_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 561) (addR32R32Effect (π.pc code 561) 2 5 1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 1] []) (.reg (.gpr 5))) #v[5, 1]
    (.letOp (n := 56) (.exec (π.pc code 561) (fun s => s.RIP = (π.pc code 561)) (addR32R32Effect (π.pc code 561) 2 5 1) (Reg.operands [.gpr 5, .gpr 1] [])) #v[5, 1]
    (.nil))

theorem instr_b175_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 175)) (place_decfloat.pc code 561)
      [0x01, 0xCD] (o_b175_0 place_decfloat)
      rmap%[(1, 1), (4, 4), (5, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 562) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 561) (fun s => s.RIP = (place_decfloat.pc code 561)) (addR32R32Effect (place_decfloat.pc code 561) 2 5 1)
      [.gpr 5, .gpr 1] [] [.reg 5, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_decfloat.pc code 561) 2 5 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xCD]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step (place_decfloat.pc code 561) 0xcd (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact (place_decfloat.pc code 561) 0xcd (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (4, 4), (5, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 562) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b175_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 562) (movR32R32Effect (π.pc code 562) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 562) (fun s => s.RIP = (π.pc code 562)) (movR32R32Effect (π.pc code 562) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b175_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (4, 4), (5, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 562)
      [0x44, 0x89, 0xE0] (o_b175_1 place_decfloat)
      rmap%[(0, 57), (1, 1), (4, 4), (5, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 563) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 562) (fun s => s.RIP = (place_decfloat.pc code 562)) (movR32R32Effect (place_decfloat.pc code 562) 3 0 12)
      [.gpr 12] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 562) 3 0 12).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xE0]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 562) 0x44 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 562) 0x44 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (4, 4), (5, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 563) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b175_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 563) (xorR32R32Effect (π.pc code 563) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 563) (fun s => s.RIP = (π.pc code 563)) (xorR32R32Effect (π.pc code 563) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b175_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (4, 4), (5, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 563)
      [0x45, 0x31, 0xC9] (o_b175_2 place_decfloat)
      rmap%[(0, 57), (1, 1), (4, 4), (5, 55), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 564) := by
  have f2 := (spec_4531C9 (place_decfloat.pc code 563)).facts
  have r2 := (spec_4531C9 (place_decfloat.pc code 563)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (4, 4), (5, 55), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 564) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b175 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 157, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 55), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] 61⟩)

theorem last_b175 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (1, 1), (4, 4), (5, 55), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 564)
      [0xE9, 0x20, 0xFF, 0xFF, 0xFF] (t_b175 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x20, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 564) 0xffffff20 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 564) 0xffffff20 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 157) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b176_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 565) (leaR32Effect (π.pc code 565) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 565) (fun s => s.RIP = (π.pc code 565)) (leaR32Effect (π.pc code 565) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b176_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 176)) (place_decfloat.pc code 565)
      [0x41, 0x8D, 0x45, 0xFF] (o_b176_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 566) := by
  have f0 := (spec_418D45FF (place_decfloat.pc code 565)).facts
  have r0 := (spec_418D45FF (place_decfloat.pc code 565)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 566) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b176_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 566) (andEaxImm32Effect (π.pc code 566) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 566) (fun s => s.RIP = (π.pc code 566)) (andEaxImm32Effect (π.pc code 566) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b176_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 566)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b176_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 567) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 566)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 566)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 567) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b176_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 567) (ForAllInputs (DataRmwPre (π.pc code 567) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 567) + BitVec.ofNat 64 5)) 4)) (orMImm8Effect (π.pc code 567) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x1) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.nil)

theorem instr_b176_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 567)
      [0x83, 0x4C, 0x84, 0x60, 0x01] (o_b176_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 568) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 567) (ForAllInputs (DataRmwPre (place_decfloat.pc code 567) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((place_decfloat.pc code 567) + BitVec.ofNat 64 5)) 4)) (orMImm8Effect (place_decfloat.pc code 567) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x1)
      [.gpr 4, .gpr 0] [] [.flags, .rip] :=
    ((orMImm8Effect32_footprint (place_decfloat.pc code 567) 5 (.sib 4 (some 0) 2 (.d8 0x60)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x4C, 0x84, 0x60, 0x01]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (or_m32_imm8_effect_step_data (place_decfloat.pc code 567) (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (or_m32_imm8_effect_exact_data (place_decfloat.pc code 567) (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 568) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b176 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 164, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] 60⟩)

theorem last_b176 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 568)
      [0xE9, 0x6D, 0xFF, 0xFF, 0xFF] (t_b176 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x6D, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 568) 0xffffff6d (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 568) 0xffffff6d (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 164) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b177_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 569) (testR32R32Effect (π.pc code 569) 3 14 14) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 14] []) (.flag .SF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 569) (fun s => s.RIP = (π.pc code 569)) (testR32R32Effect (π.pc code 569) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.nil))

theorem instr_b177_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 177)) (place_decfloat.pc code 569)
      [0x45, 0x85, 0xF6] (o_b177_0 place_decfloat)
      rmap%[(4, 4), (14, 14), (20, 55)] (place_decfloat.pc code 570) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 569) (fun s => s.RIP = (place_decfloat.pc code 569)) (testR32R32Effect (place_decfloat.pc code 569) 3 14 14)
      [.gpr 14, .gpr 14] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_decfloat.pc code 569) 3 14 14).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xF6]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step (place_decfloat.pc code 569) 0x45 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact (place_decfloat.pc code 569) 0x45 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (14, 14), (20, 55)]) (p' := place_decfloat.pc code 570) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b177 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 179, RegMap.args [(4, 4), (14, 14), (20, 55)] 58⟩ ⟨.local 178, RegMap.args [(4, 4), (14, 14), (20, 55)] 58⟩))

theorem last_b177 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (14, 14), (20, 55)] (place_decfloat.pc code 570)
      [0x78, 0x0F] (t_b177 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x0F])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 570) 8 0xf))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 570) 8 0xf))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 179) (fall := place_decfloat.blockAddr code 178) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b178_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 571) (ForAllInputs (DataStorePre (π.pc code 571) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 571) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 571) 7 (.sib 4 none 0 .none) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b178_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 178)) (place_decfloat.pc code 571)
      [0xC7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00] (o_b178_0 place_decfloat)
      rmap%[(4, 4), (14, 14)] (place_decfloat.pc code 572) := by
  have f0 := (spec_C7042401000000 (place_decfloat.pc code 571)).facts
  have r0 := (spec_C7042401000000 (place_decfloat.pc code 571)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4), (14, 14)]) (p' := place_decfloat.pc code 572) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b178_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 572) (movR32R32Effect (π.pc code 572) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 572) (fun s => s.RIP = (π.pc code 572)) (movR32R32Effect (π.pc code 572) 3 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b178_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(4, 4), (14, 14)] (place_decfloat.pc code 572)
      [0x44, 0x89, 0xF1] (o_b178_1 place_decfloat)
      rmap%[(1, 56), (4, 4), (14, 14)] (place_decfloat.pc code 573) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 572) (fun s => s.RIP = (place_decfloat.pc code 572)) (movR32R32Effect (place_decfloat.pc code 572) 3 1 14)
      [.gpr 14] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 572) 3 1 14).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xF1]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 572) 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 572) 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 56), (4, 4), (14, 14)]) (p' := place_decfloat.pc code 573) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b178 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 128, RegMap.args [(1, 56), (4, 4), (14, 14)] 58⟩)

theorem last_b178 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 56), (4, 4), (14, 14)] (place_decfloat.pc code 573)
      [0xE9, 0x1F, 0xFD, 0xFF, 0xFF] (t_b178 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x1F, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 573) 0xfffffd1f (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 573) 0xfffffd1f (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 128) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b179_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 574) (ForAllInputs (DataStorePre (π.pc code 574) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 574) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 574) 7 (.sib 4 none 0 .none) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b179_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 179)) (place_decfloat.pc code 574)
      [0xC7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00] (o_b179_0 place_decfloat)
      rmap%[(4, 4)] (place_decfloat.pc code 575) := by
  have f0 := (spec_C7042401000000 (place_decfloat.pc code 574)).facts
  have r0 := (spec_C7042401000000 (place_decfloat.pc code 574)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4)]) (p' := place_decfloat.pc code 575) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b179_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 575) (fun s => s.RIP = (π.pc code 575)) (movR32Imm32Effect (π.pc code 575) 5 3 0x40) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b179_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(4, 4)] (place_decfloat.pc code 575)
      [0xBB, 0x40, 0x00, 0x00, 0x00] (o_b179_1 place_decfloat)
      rmap%[(4, 4)] (place_decfloat.pc code 576) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 575) (fun s => s.RIP = (place_decfloat.pc code 575)) (movR32Imm32Effect (place_decfloat.pc code 575) 5 3 0x40)
      [] [] [.reg 3, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 575) 5 3 0x40).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBB, 0x40, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_decfloat.pc code 575) 0xbb (by kernel_decide) 0x40) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_decfloat.pc code 575) 0xbb (by kernel_decide) 0x40) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4)]) (p' := place_decfloat.pc code 576) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b179_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 576) (fun s => s.RIP = (π.pc code 576)) (movR32Imm32Effect (π.pc code 576) 5 7 0x7f) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b179_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4)] (place_decfloat.pc code 576)
      [0xBF, 0x7F, 0x00, 0x00, 0x00] (o_b179_2 place_decfloat)
      rmap%[(4, 4)] (place_decfloat.pc code 577) := by
  have f2 := (spec_BF7F000000 (place_decfloat.pc code 576)).facts
  have r2 := (spec_BF7F000000 (place_decfloat.pc code 576)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(4, 4)]) (p' := place_decfloat.pc code 577) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b179_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 577) (xorR32R32Effect (π.pc code 577) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 577) (fun s => s.RIP = (π.pc code 577)) (xorR32R32Effect (π.pc code 577) 2 1 1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b179_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(4, 4)] (place_decfloat.pc code 577)
      [0x31, 0xC9] (o_b179_3 place_decfloat)
      rmap%[(1, 58), (4, 4)] (place_decfloat.pc code 578) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 577) (fun s => s.RIP = (place_decfloat.pc code 577)) (xorR32R32Effect (place_decfloat.pc code 577) 2 1 1)
      [] [] [.reg 1, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place_decfloat.pc code 577) 2 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC9]) f3
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place_decfloat.pc code 577) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place_decfloat.pc code 577) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(1, 58), (4, 4)]) (p' := place_decfloat.pc code 578) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b179 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 130, RegMap.args [(1, 58), (4, 4)] 60⟩)

theorem last_b179 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 58), (4, 4)] (place_decfloat.pc code 578)
      [0xE9, 0x20, 0xFD, 0xFF, 0xFF] (t_b179 place_decfloat) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x20, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 578) 0xfffffd20 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 578) 0xfffffd20 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 130) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b180 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 579)

theorem last_b180 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 180)) (place_decfloat.pc code 579)
      [0xD9, 0xEE] (t_b180 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b181_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 580) (pxorXmmXmmEffect (π.pc code 580) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 580) (fun s => s.RIP = (π.pc code 580)) (pxorXmmXmmEffect (π.pc code 580) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b181_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 181)) (place_decfloat.pc code 580)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b181_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (12, 12), (13, 13), (23, 55), (39, 39)] (place_decfloat.pc code 581) := by
  have f0 := (spec_660FEFC0 (place_decfloat.pc code 580)).facts
  have r0 := (spec_660FEFC0 (place_decfloat.pc code 580)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (12, 12), (13, 13), (23, 55), (39, 39)]) (p' := place_decfloat.pc code 581) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b181_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 581) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 581) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 581) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 581) 6 0 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.nil)

theorem instr_b181_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (4, 4), (12, 12), (13, 13), (23, 55), (39, 39)] (place_decfloat.pc code 581)
      [0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54] (o_b181_1 place_decfloat)
      rmap%[(0, 0), (4, 4), (12, 12), (13, 13)] (place_decfloat.pc code 582) := by
  have f1 := (spec_F20F2A442454 (place_decfloat.pc code 581)).facts
  have r1 := (spec_F20F2A442454 (place_decfloat.pc code 581)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (4, 4), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 582) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b181_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 582) (cmpEaxImm32Effect (π.pc code 582) 0x1dcd6500) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 582) (fun s => s.RIP = (π.pc code 582)) (cmpEaxImm32Effect (π.pc code 582) 0x1dcd6500) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b181_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (4, 4), (12, 12), (13, 13)] (place_decfloat.pc code 582)
      [0x3D, 0x00, 0x65, 0xCD, 0x1D] (o_b181_2 place_decfloat)
      rmap%[(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)] (place_decfloat.pc code 583) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 582) (fun s => s.RIP = (place_decfloat.pc code 582)) (cmpEaxImm32Effect (place_decfloat.pc code 582) 0x1dcd6500)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpEaxImm32Effect_footprint (place_decfloat.pc code 582) 0x1dcd6500).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x3D, 0x00, 0x65, 0xCD, 0x1D]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step (place_decfloat.pc code 582) 0x1dcd6500) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact (place_decfloat.pc code 582) 0x1dcd6500) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)]) (p' := place_decfloat.pc code 583) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b181 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 185, RegMap.args [(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)] 61⟩ ⟨.local 182, RegMap.args [(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)] 61⟩))

theorem last_b181 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)] (place_decfloat.pc code 583)
      [0x74, 0x1D] (t_b181 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1D])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 583) 4 0x1d))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 583) 4 0x1d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 185) (fall := place_decfloat.blockAddr code 182) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b182 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 584)

theorem last_b182 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 182)) (place_decfloat.pc code 584)
      [0xD9, 0xC9] (t_b182 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b183 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 585)

theorem last_b183 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 183)) (place_decfloat.pc code 585)
      [0xD9, 0xC9] (t_b183 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b184_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 586) (mulsdXmmM64Effect (π.pc code 586) 8 0 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 56) (.exec (π.pc code 586) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 586) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 586) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 586) 8 0 (.rip (π.rel32 code 15))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.nil))

theorem instr_b184_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 184)) (place_decfloat.pc code 586)
      [0xF2, 0x0F, 0x59, 0x05, 0xE9, 0x60, 0x00, 0x00] (o_b184_0 place_decfloat)
      rmap%[(4, 4), (23, 55)] (place_decfloat.pc code 587) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 586) (FpMasked (ForAllInputs (DataLoadPre (place_decfloat.pc code 586) (fun s => AddrMode.addr (.rip (place_decfloat.rel32 code 15)) s ((place_decfloat.pc code 586) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (place_decfloat.pc code 586) 8 0 (.rip (place_decfloat.rel32 code 15)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulsdXmmM64Effect_footprint (place_decfloat.pc code 586) 8 0 (.rip (place_decfloat.rel32 code 15))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0x05, 0xE9, 0x60, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_step_data (place_decfloat.pc code 586) 0 (.rip (place_decfloat.rel32 code 15)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_exact_data (place_decfloat.pc code 586) 0 (.rip (place_decfloat.rel32 code 15)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (23, 55)]) (p' := place_decfloat.pc code 587) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b184_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 587) (ForAllInputs (DataStorePre (π.pc code 587) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 587) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 587) 6 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b184_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (23, 55)] (place_decfloat.pc code 587)
      [0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10] (o_b184_1 place_decfloat)
      rmap%[(4, 4), (23, 55)] (place_decfloat.pc code 588) := by
  have f1 := (spec_F20F11442410 (place_decfloat.pc code 587)).facts
  have r1 := (spec_F20F11442410 (place_decfloat.pc code 587)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(4, 4), (23, 55)]) (p' := place_decfloat.pc code 588) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b184 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 588)

theorem last_b184 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (23, 55)] (place_decfloat.pc code 588)
      [0xDC, 0x44, 0x24, 0x10] (t_b184 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b185_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 589) (leaR32Effect (π.pc code 589) 5 0 (.sib 12 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 589) (fun s => s.RIP = (π.pc code 589)) (leaR32Effect (π.pc code 589) 5 0 (.sib 12 none 0 (.d8 0x4))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b185_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 185)) (place_decfloat.pc code 589)
      [0x41, 0x8D, 0x44, 0x24, 0x04] (o_b185_0 place_decfloat)
      rmap%[(0, 55), (12, 12), (13, 13)] (place_decfloat.pc code 590) := by
  have f0 := (spec_418D442404 (place_decfloat.pc code 589)).facts
  have r0 := (spec_418D442404 (place_decfloat.pc code 589)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 590) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b185_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 590) (andEaxImm32Effect (π.pc code 590) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 590) (fun s => s.RIP = (π.pc code 590)) (andEaxImm32Effect (π.pc code 590) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b185_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (12, 12), (13, 13)] (place_decfloat.pc code 590)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b185_1 place_decfloat)
      rmap%[(0, 57), (12, 12), (13, 13)] (place_decfloat.pc code 591) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 590)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 590)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (12, 12), (13, 13)]) (p' := place_decfloat.pc code 591) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b185_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 591) (cmpR32R32Effect (π.pc code 591) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 591) (fun s => s.RIP = (π.pc code 591)) (cmpR32R32Effect (π.pc code 591) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.nil))

theorem instr_b185_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (12, 12), (13, 13)] (place_decfloat.pc code 591)
      [0x44, 0x39, 0xE8] (o_b185_2 place_decfloat)
      rmap%[(0, 57), (12, 12), (13, 13), (19, 59)] (place_decfloat.pc code 592) := by
  have f2 := (spec_4439E8 (place_decfloat.pc code 591)).facts
  have r2 := (spec_4439E8 (place_decfloat.pc code 591)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (12, 12), (13, 13), (19, 59)]) (p' := place_decfloat.pc code 592) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b185 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 183, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩ ⟨.local 186, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩))

theorem last_b185 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (12, 12), (13, 13), (19, 59)] (place_decfloat.pc code 592)
      [0x75, 0xD8] (t_b185 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xD8])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 592) 5 0xd8))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 592) 5 0xd8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 183) (fall := place_decfloat.blockAddr code 186) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b186 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 593)

theorem last_b186 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 186)) (place_decfloat.pc code 593)
      [0xD9, 0xC9] (t_b186 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b187 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 594)

theorem last_b187 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 187)) (place_decfloat.pc code 594)
      [0xD9, 0xC9] (t_b187 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b188_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 595) (addR64Imm8Effect (π.pc code 595) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 595) (fun s => s.RIP = (π.pc code 595)) (addR64Imm8Effect (π.pc code 595) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b188_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 188)) (place_decfloat.pc code 595)
      [0x48, 0x83, 0xC4, 0x20] (o_b188_0 place_decfloat)
      rmap%[(4, 55)] (place_decfloat.pc code 596) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 595) (fun s => s.RIP = (place_decfloat.pc code 595)) (addR64Imm8Effect (place_decfloat.pc code 595) 4 0x20)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_decfloat.pc code 595) 4 0x20).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC4, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_decfloat.pc code 595) 0x48 0xc4 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_decfloat.pc code 595) 0x48 0xc4 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 55)]) (p' := place_decfloat.pc code 596) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b188_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 596) (ForAllInputs (DataLoadPre (π.pc code 596) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 596) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 596) 1 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil)

theorem instr_b188_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 55)] (place_decfloat.pc code 596)
      [0x8B, 0x4C, 0x24, 0x54] (o_b188_1 place_decfloat)
      rmap%[(4, 55)] (place_decfloat.pc code 597) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 596) (ForAllInputs (DataLoadPre (place_decfloat.pc code 596) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((place_decfloat.pc code 596) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 596) 1 (.sib 4 none 0 (.d8 0x54)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 596) 1 (.sib 4 none 0 (.d8 0x54))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x4C, 0x24, 0x54]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 596) 1 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 596) 1 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(4, 55)]) (p' := place_decfloat.pc code 597) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b188 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 597)

theorem last_b188 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 55)] (place_decfloat.pc code 597)
      [0xD9, 0xEE] (t_b188 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b189 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 147, RegMap.args (entryMap (live 189)) 56⟩ ⟨.local 190, RegMap.args (entryMap (live 189)) 56⟩))

theorem last_b189 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 189)) (place_decfloat.pc code 598)
      [0x0F, 0x85, 0x6E, 0xFD, 0xFF, 0xFF] (t_b189 place_decfloat) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x6E, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 598) 5 0xfffffd6e))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 598) 5 0xfffffd6e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 147) (fall := place_decfloat.blockAddr code 190) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b190 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 599)

theorem last_b190 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 190)) (place_decfloat.pc code 599)
      [0xD9, 0xE8] (t_b190 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b191 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 600)

theorem last_b191 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 191)) (place_decfloat.pc code 600)
      [0xD9, 0xC9] (t_b191 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b192_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 601) (popR64Effect (π.pc code 601) 1 7) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 601) (ForAllInputs (DataPopPre (π.pc code 601))) (popR64Effect (π.pc code 601) 1 7) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b192_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 192)) (place_decfloat.pc code 601)
      [0x5F] (o_b192_0 place_decfloat)
      rmap%[(4, 55)] (place_decfloat.pc code 602) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 601) (ForAllInputs (DataPopPre (place_decfloat.pc code 601))) (popR64Effect (place_decfloat.pc code 601) 1 7)
      [.gpr 4] [] [.reg 7, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 601) 1 7).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5F]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_decfloat.pc code 601) 0x5f (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_decfloat.pc code 601) 0x5f (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 55)]) (p' := place_decfloat.pc code 602) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b192_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 602) (ForAllInputs (DataPopPre (π.pc code 602))) (popR64Effect (π.pc code 602) 2 8) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil)

theorem instr_b192_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 55)] (place_decfloat.pc code 602)
      [0x41, 0x58] (o_b192_1 place_decfloat)
      rmap%[] (place_decfloat.pc code 603) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 602) (ForAllInputs (DataPopPre (place_decfloat.pc code 602))) (popR64Effect (place_decfloat.pc code 602) 2 8)
      [.gpr 4] [] [.reg 8, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 602) 2 8).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x58]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_decfloat.pc code 602) 0x41 0x58 (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_decfloat.pc code 602) 0x41 0x58 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[]) (p' := place_decfloat.pc code 603) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b192 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 603)

theorem last_b192 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[] (place_decfloat.pc code 603)
      [0xD9, 0x05, 0xA9, 0x5F, 0x00, 0x00] (t_b192 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b193 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 604) (leaR32Effect (π.pc code 604) 4 15 (.base 5 (.d8 0x3f))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 5] []) (.reg (.gpr 15))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 604) (fun s => s.RIP = (π.pc code 604)) (leaR32Effect (π.pc code 604) 4 15 (.base 5 (.d8 0x3f))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 194, RegMap.args [(3, 3), (5, 5), (15, 55)] 57⟩)))

theorem last_b193 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 193)) (place_decfloat.pc code 604)
      [0x44, 0x8D, 0x7D, 0x3F] (t_b193 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 604) (fun s => s.RIP = (place_decfloat.pc code 604)) (leaR32Effect (place_decfloat.pc code 604) 4 15 (.base 5 (.d8 0x3f)))
      [.gpr 5] [] [.reg 15, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 604) 4 15 (.base 5 (.d8 0x3f))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x7D, 0x3F]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 604) 0x44 (by kernel_decide) 7 (.base 5 (.d8 0x3f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 604) 0x44 (by kernel_decide) 7 (.base 5 (.d8 0x3f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(3, 3), (5, 5), (15, 55)]) (p' := (place_decfloat.pc code 605)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b194_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 605) (cmpR32R32Effect (π.pc code 605) 3 3 15) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 15] []) (.flag .ZF)) #v[3, 15]
    (.letOp (n := 56) (.out (π.pc code 605) (cmpR32R32Effect (π.pc code 605) 3 3 15) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 15] []) (.flag .SF)) #v[3, 15]
    (.letOp (n := 57) (.out (π.pc code 605) (cmpR32R32Effect (π.pc code 605) 3 3 15) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 15] []) (.flag .OF)) #v[3, 15]
    (.letOp (n := 58) (.exec (π.pc code 605) (fun s => s.RIP = (π.pc code 605)) (cmpR32R32Effect (π.pc code 605) 3 3 15) (Reg.operands [.gpr 3, .gpr 15] [])) #v[3, 15]
    (.nil))))

theorem instr_b194_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 194)) (place_decfloat.pc code 605)
      [0x44, 0x39, 0xFB] (o_b194_0 place_decfloat)
      rmap%[(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 606) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 605) (fun s => s.RIP = (place_decfloat.pc code 605)) (cmpR32R32Effect (place_decfloat.pc code 605) 3 3 15)
      [.gpr 3, .gpr 15] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 605) 3 3 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xFB]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 605) 0x44 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 605) 0x44 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 606) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b194 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 198, RegMap.args [(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 195, RegMap.args [(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b194 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 606)
      [0x7E, 0x26] (t_b194 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x26])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 606) 14 0x26))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 606) 14 0x26))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 198) (fall := place_decfloat.blockAddr code 195) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b195 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 607)

theorem last_b195 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 195)) (place_decfloat.pc code 607)
      [0xD9, 0xEE] (t_b195 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b196_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 608) (movR32M32LowEffect (π.pc code 608) 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 608) (ForAllInputs (DataLoadPre (π.pc code 608) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 608) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 608) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b196_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 196)) (place_decfloat.pc code 608)
      [0x8B, 0x0C, 0x24] (o_b196_0 place_decfloat)
      rmap%[(1, 55), (4, 4), (5, 5)] (place_decfloat.pc code 609) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 608) (ForAllInputs (DataLoadPre (place_decfloat.pc code 608) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_decfloat.pc code 608) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_decfloat.pc code 608) 1 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 608) 1 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x0C, 0x24]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 608) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 608) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (4, 4), (5, 5)]) (p' := place_decfloat.pc code 609) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b196_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 609) (testR32R32Effect (π.pc code 609) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 609) (fun s => s.RIP = (π.pc code 609)) (testR32R32Effect (π.pc code 609) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.nil))

theorem instr_b196_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 55), (4, 4), (5, 5)] (place_decfloat.pc code 609)
      [0x85, 0xC9] (o_b196_1 place_decfloat)
      rmap%[(1, 55), (4, 4), (5, 5), (19, 57)] (place_decfloat.pc code 610) := by
  have f1 := (spec_85C9 (place_decfloat.pc code 609)).facts
  have r1 := (spec_85C9 (place_decfloat.pc code 609)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 55), (4, 4), (5, 5), (19, 57)]) (p' := place_decfloat.pc code 610) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b196 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 150, RegMap.args [(1, 55), (4, 4), (5, 5), (19, 57)] 60⟩ ⟨.local 197, RegMap.args [(1, 55), (4, 4), (5, 5), (19, 57)] 60⟩))

theorem last_b196 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 55), (4, 4), (5, 5), (19, 57)] (place_decfloat.pc code 610)
      [0x0F, 0x84, 0x23, 0xFD, 0xFF, 0xFF] (t_b196 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x23, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 610) 4 0xfffffd23))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 610) 4 0xfffffd23))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 150) (fall := place_decfloat.blockAddr code 197) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b197 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 199, RegMap.args (entryMap (live 197)) 55⟩)

theorem last_b197 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 197)) (place_decfloat.pc code 611)
      [0xEB, 0x02] (t_b197 place_decfloat) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x02])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 611) 0x2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 611) 0x2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 199) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b198 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 612)

theorem last_b198 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 198)) (place_decfloat.pc code 612)
      [0xDD, 0xD8] (t_b198 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b199 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 613)

theorem last_b199 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 199)) (place_decfloat.pc code 613)
      [0xDB, 0x3C, 0x24] (t_b199 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b200 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 614)

theorem last_b200 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 200)) (place_decfloat.pc code 614)
      [0xDB, 0x2C, 0x24] (t_b200 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b201 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 615)

theorem last_b201 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 201)) (place_decfloat.pc code 615)
      [0xD9, 0xC9] (t_b201 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b202_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 616) (cmpR32R32Effect (π.pc code 616) 3 1 14) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 14] []) (.flag .ZF)) #v[1, 14]
    (.letOp (n := 56) (.exec (π.pc code 616) (fun s => s.RIP = (π.pc code 616)) (cmpR32R32Effect (π.pc code 616) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.nil))

theorem instr_b202_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 202)) (place_decfloat.pc code 616)
      [0x44, 0x39, 0xF1] (o_b202_0 place_decfloat)
      rmap%[(1, 1), (14, 14), (19, 55)] (place_decfloat.pc code 617) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 616) (fun s => s.RIP = (place_decfloat.pc code 616)) (cmpR32R32Effect (place_decfloat.pc code 616) 3 1 14)
      [.gpr 1, .gpr 14] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 616) 3 1 14).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xF1]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 616) 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 616) 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (14, 14), (19, 55)]) (p' := place_decfloat.pc code 617) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b202 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 207, RegMap.args [(1, 1), (14, 14), (19, 55)] 58⟩ ⟨.local 203, RegMap.args [(1, 1), (14, 14), (19, 55)] 58⟩))

theorem last_b202 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 1), (14, 14), (19, 55)] (place_decfloat.pc code 617)
      [0x75, 0x10] (t_b202 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x10])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 617) 5 0x10))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 617) 5 0x10))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 207) (fall := place_decfloat.blockAddr code 203) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b203 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 618)

theorem last_b203 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 203)) (place_decfloat.pc code 618)
      [0xDD, 0xD9] (t_b203 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b204 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 619)

theorem last_b204 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 204)) (place_decfloat.pc code 619)
      [0xDD, 0xD9] (t_b204 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b205_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 620) (cmpR32R32Effect (π.pc code 620) 3 15 3) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 3] []) (.flag .SF)) #v[15, 3]
    (.letOp (n := 56) (.out (π.pc code 620) (cmpR32R32Effect (π.pc code 620) 3 15 3) (EffectPart.reads (.flag .OF) [.gpr 15, .gpr 3] []) (.flag .OF)) #v[15, 3]
    (.letOp (n := 57) (.exec (π.pc code 620) (fun s => s.RIP = (π.pc code 620)) (cmpR32R32Effect (π.pc code 620) 3 15 3) (Reg.operands [.gpr 15, .gpr 3] [])) #v[15, 3]
    (.nil)))

theorem instr_b205_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 205)) (place_decfloat.pc code 620)
      [0x41, 0x39, 0xDF] (o_b205_0 place_decfloat)
      rmap%[(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)] (place_decfloat.pc code 621) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 620) (fun s => s.RIP = (place_decfloat.pc code 620)) (cmpR32R32Effect (place_decfloat.pc code 620) 3 15 3)
      [.gpr 15, .gpr 3] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 620) 3 15 3).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x39, 0xDF]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 620) 0x41 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 620) 0x41 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)]) (p' := place_decfloat.pc code 621) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b205 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 199, RegMap.args [(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)] 59⟩ ⟨.local 206, RegMap.args [(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)] 59⟩))

theorem last_b205 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)] (place_decfloat.pc code 621)
      [0x7D, 0xC8] (t_b205 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7D, 0xC8])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 621) 13 0xc8))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 621) 13 0xc8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 199) (fall := place_decfloat.blockAddr code 206) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b206 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 150, RegMap.args (entryMap (live 206)) 55⟩)

theorem last_b206 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 206)) (place_decfloat.pc code 622)
      [0xE9, 0xE2, 0xFC, 0xFF, 0xFF] (t_b206 place_decfloat) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xE2, 0xFC, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 622) 0xfffffce2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 622) 0xfffffce2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 150) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b207 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 623)

theorem last_b207 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 207)) (place_decfloat.pc code 623)
      [0xD9, 0xC9] (t_b207 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b208_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 624) (testR32R32Effect (π.pc code 624) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 624) (fun s => s.RIP = (π.pc code 624)) (testR32R32Effect (π.pc code 624) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.nil))

theorem instr_b208_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 208)) (place_decfloat.pc code 624)
      [0x45, 0x85, 0xED] (o_b208_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 625) := by
  have f0 := (spec_4585ED (place_decfloat.pc code 624)).facts
  have r0 := (spec_4585ED (place_decfloat.pc code 624)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 625) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b208 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 209, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b208 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 625)
      [0x0F, 0x85, 0x6C, 0xF6, 0xFF, 0xFF] (t_b208 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x6C, 0xF6, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 625) 5 0xfffff66c))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 625) 5 0xfffff66c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 38) (fall := place_decfloat.blockAddr code 209) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b209_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 626) (cmpMImm8Effect (π.pc code 626) 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 626) (ForAllInputs (DataLoadPre (π.pc code 626) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xc0)) s ((π.pc code 626) + BitVec.ofNat 64 9)) 8)) (cmpMImm8Effect (π.pc code 626) 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b209_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 209)) (place_decfloat.pc code 626)
      [0x49, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b209_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 627) := by
  have f0 := (spec_4983BC24C000000000 (place_decfloat.pc code 626)).facts
  have r0 := (spec_4983BC24C000000000 (place_decfloat.pc code 626)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 627) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b209 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 210, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b209 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 627)
      [0x0F, 0x88, 0xFD, 0xF7, 0xFF, 0xFF] (t_b209 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x88, 0xFD, 0xF7, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 627) 8 0xfffff7fd))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 627) 8 0xfffff7fd))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 70) (fall := place_decfloat.blockAddr code 210) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b210_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 628) (ForAllInputs (DataRmwPre (π.pc code 628) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 628) + BitVec.ofNat 64 6)) 8)) (subMImm8Effect (π.pc code 628) 6 64 (.sib 12 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil)

theorem instr_b210_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 210)) (place_decfloat.pc code 628)
      [0x49, 0x83, 0x6C, 0x24, 0x08, 0x01] (o_b210_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 629) := by
  have f0 := (spec_49836C240801 (place_decfloat.pc code 628)).facts
  have r0 := (spec_49836C240801 (place_decfloat.pc code 628)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 629) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b210 (_π : Placement) : Body LinuxUser.KernelData 56 :=
  .terminate (.br ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩)

theorem last_b210 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 629)
      [0xE9, 0xF2, 0xF7, 0xFF, 0xFF] (t_b210 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xF2, 0xF7, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 629) 0xfffff7f2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 629) 0xfffff7f2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 56) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 70) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.decfloat
