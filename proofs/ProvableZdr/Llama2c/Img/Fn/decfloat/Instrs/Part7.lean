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

private theorem spec_418D45FF (p : BitVec 64) :
    EngineSpec p [0x41, 0x8D, 0x45, 0xFF] (fun s => s.RIP = p) (leaR32Effect p 4 0 (.base 13 (.d8 0xff)))
      [.gpr 13] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x45, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x41 (by kernel_decide) 0 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x41 (by kernel_decide) 0 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 4 0 (.base 13 (.d8 0xff))).facts pre_rip)

private theorem spec_4898 (p : BitVec 64) :
    EngineSpec p [0x48, 0x98] (fun s => s.RIP = p) (cdqeEffect p 2)
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step p 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact p 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqeEffect_footprint p 2).facts pre_rip)

private theorem spec_C744846000000000 (p : BitVec 64) :
    EngineSpec p [0xC7, 0x44, 0x84, 0x60, 0x00, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect p 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x0)
      [.gpr 4, .gpr 0] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x44, 0x84, 0x60, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data p (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data p (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32Imm32Effect_footprint p 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4183C501 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xC5, 0x01] (fun s => s.RIP = p) (addR32Imm8Effect p 4 13 0x1)
      [.gpr 13] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC5, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step p 0x41 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact p 0x41 0xc5 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 4 13 0x1).facts pre_rip)

private theorem spec_4181E5FF070000 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 7 13 0x7ff)
      [.gpr 13] [] [.reg 13, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step p 0x41 0xe5 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact p 0x41 0xe5 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 7 13 0x7ff).facts pre_rip)

private theorem spec_25FF070000 (p : BitVec 64) :
    EngineSpec p [0x25, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andEaxImm32Effect p 0x7ff)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step p 0x7ff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact p 0x7ff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andEaxImm32Effect_footprint p 0x7ff).facts pre_rip)

private theorem spec_4439E8 (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xE8] (fun s => s.RIP = p) (cmpR32R32Effect p 3 0 13)
      [.gpr 0, .gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xE8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xe8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 0 13).facts pre_rip)

private theorem spec_D3EE (p : BitVec 64) :
    EngineSpec p [0xD3, 0xEE] (fun s => s.RIP = p) (shrR32ClEffect p 2 6)
      [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xD3, 0xEE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_cl_effect_step p 0xee (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_cl_effect_exact p 0xee (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shrR32ClEffect_footprint p 2 6).facts pre_rip)

private theorem spec_4439E0 (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xE0] (fun s => s.RIP = p) (cmpR32R32Effect p 3 0 12)
      [.gpr 0, .gpr 12] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xE0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 0 12).facts pre_rip)

private theorem spec_85F6 (p : BitVec 64) :
    EngineSpec p [0x85, 0xF6] (fun s => s.RIP = p) (testR32R32Effect p 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 6 6).facts pre_rip)

private theorem spec_4181E7FF070000 (p : BitVec 64) :
    EngineSpec p [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (fun s => s.RIP = p) (andR32Imm32Effect p 7 15 0x7ff)
      [.gpr 15] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_rex_effect_step p 0x41 0xe7 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_rex_effect_exact p 0x41 0xe7 0x7ff (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR32Imm32Effect_footprint p 7 15 0x7ff).facts pre_rip)

private theorem spec_4183EA09 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xEA, 0x09] (fun s => s.RIP = p) (subR32Imm8Effect p 4 10 0x9)
      [.gpr 10] [] [.reg 10, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xEA, 0x09]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_rex_effect_step p 0x41 0xea 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_rex_effect_exact p 0x41 0xea 0x9 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR32Imm8Effect_footprint p 4 10 0x9).facts pre_rip)

private theorem spec_4589FC (p : BitVec 64) :
    EngineSpec p [0x45, 0x89, 0xFC] (fun s => s.RIP = p) (movR32R32Effect p 3 12 15)
      [.gpr 15] [] [.reg 12, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xFC]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x45 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x45 0xfc (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 12 15).facts pre_rip)

private theorem spec_4585C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xC9] (fun s => s.RIP = p) (testR32R32Effect p 3 9 9)
      [.gpr 9, .gpr 9] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 9 9).facts pre_rip)

private theorem spec_4539EC (p : BitVec 64) :
    EngineSpec p [0x45, 0x39, 0xEC] (fun s => s.RIP = p) (cmpR32R32Effect p 3 12 13)
      [.gpr 12, .gpr 13] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xEC]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x45 0xec (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x45 0xec (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 12 13).facts pre_rip)

private theorem spec_4963C4 (p : BitVec 64) :
    EngineSpec p [0x49, 0x63, 0xC4] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 0 12)
      [.gpr 12] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x49 (by kernel_decide) 0xc4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x49 (by kernel_decide) 0xc4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 0 12).facts pre_rip)

private theorem spec_8B448460 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x44, 0x84, 0x60] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect p 0 (.sib 4 (some 0) 2 (.d8 0x60)))
      [.gpr 4, .gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x44, 0x84, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.sib 4 (some 0) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4139C5 (p : BitVec 64) :
    EngineSpec p [0x41, 0x39, 0xC5] (fun s => s.RIP = p) (cmpR32R32Effect p 3 13 0)
      [.gpr 13, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x39, 0xC5]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x41 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x41 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 13 0).facts pre_rip)

private theorem spec_4183FA1B (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xFA, 0x1B] (fun s => s.RIP = p) (cmpR32Imm8Effect p 4 10 0x1b)
      [.gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFA, 0x1B]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step p 0x41 0xfa 0x1b (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact p 0x41 0xfa 0x1b (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 4 10 0x1b).facts pre_rip)

noncomputable def o_b152_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 480) (leaR32Effect (π.pc code 480) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 480) (fun s => s.RIP = (π.pc code 480)) (leaR32Effect (π.pc code 480) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[57]
    (.nil))

theorem instr_b152_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 480)
      [0x41, 0x8D, 0x45, 0xFF] (o_b152_2 place_decfloat)
      rmap%[(0, 59), (4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 481) := by
  have f2 := (spec_418D45FF (place_decfloat.pc code 480)).facts
  have r2 := (spec_418D45FF (place_decfloat.pc code 480)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (4, 4), (12, 12), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 481) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b152_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 481) (cdqeEffect (π.pc code 481) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 481) (fun s => s.RIP = (π.pc code 481)) (cdqeEffect (π.pc code 481) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil))

theorem instr_b152_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 481)
      [0x48, 0x98] (o_b152_3 place_decfloat)
      rmap%[(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 482) := by
  have f3 := (spec_4898 (place_decfloat.pc code 481)).facts
  have r3 := (spec_4898 (place_decfloat.pc code 481)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 482) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b152_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 482) (ForAllInputs (DataStorePre (π.pc code 482) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 482) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 482) 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 61]
    (.nil)

theorem instr_b152_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 482)
      [0xC7, 0x44, 0x84, 0x60, 0x00, 0x00, 0x00, 0x00] (o_b152_4 place_decfloat)
      rmap%[(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 483) := by
  have f4 := (spec_C744846000000000 (place_decfloat.pc code 482)).facts
  have r4 := (spec_C744846000000000 (place_decfloat.pc code 482)).run cm blockCode
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 483) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b152 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .terminate (.br ⟨.local 124, RegMap.args [(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)] 64⟩)

theorem last_b152 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)] (place_decfloat.pc code 483)
      [0xE9, 0x09, 0xFE, 0xFF, 0xFF] (t_b152 place_decfloat) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x09, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 483) 0xfffffe09 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 483) 0xfffffe09 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 64) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 124) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b153_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 484) (addR32Imm8Effect (π.pc code 484) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 484) (fun s => s.RIP = (π.pc code 484)) (addR32Imm8Effect (π.pc code 484) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b153_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 153)) (place_decfloat.pc code 484)
      [0x41, 0x83, 0xC5, 0x01] (o_b153_0 place_decfloat)
      rmap%[(4, 4), (13, 55), (15, 15)] (place_decfloat.pc code 485) := by
  have f0 := (spec_4183C501 (place_decfloat.pc code 484)).facts
  have r0 := (spec_4183C501 (place_decfloat.pc code 484)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (13, 55), (15, 15)]) (p' := place_decfloat.pc code 485) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b153_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 485) (andR32Imm32Effect (π.pc code 485) 7 13 0x7ff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 485) (fun s => s.RIP = (π.pc code 485)) (andR32Imm32Effect (π.pc code 485) 7 13 0x7ff) (Reg.operands [.gpr 13] [])) #v[55]
    (.nil))

theorem instr_b153_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (13, 55), (15, 15)] (place_decfloat.pc code 485)
      [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00] (o_b153_1 place_decfloat)
      rmap%[(4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 486) := by
  have f1 := (spec_4181E5FF070000 (place_decfloat.pc code 485)).facts
  have r1 := (spec_4181E5FF070000 (place_decfloat.pc code 485)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 486) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b153_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 486) (leaR32Effect (π.pc code 486) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (leaR32Effect (π.pc code 486) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[57]
    (.nil))

theorem instr_b153_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 486)
      [0x41, 0x8D, 0x45, 0xFF] (o_b153_2 place_decfloat)
      rmap%[(0, 59), (4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 487) := by
  have f2 := (spec_418D45FF (place_decfloat.pc code 486)).facts
  have r2 := (spec_418D45FF (place_decfloat.pc code 486)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (4, 4), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 487) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b153_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 487) (cdqeEffect (π.pc code 487) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 487) (fun s => s.RIP = (π.pc code 487)) (cdqeEffect (π.pc code 487) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil))

theorem instr_b153_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 487)
      [0x48, 0x98] (o_b153_3 place_decfloat)
      rmap%[(0, 61), (4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 488) := by
  have f3 := (spec_4898 (place_decfloat.pc code 487)).facts
  have r3 := (spec_4898 (place_decfloat.pc code 487)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (4, 4), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 488) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b153_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 488) (ForAllInputs (DataStorePre (π.pc code 488) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 488) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 488) 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 61]
    (.nil)

theorem instr_b153_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 488)
      [0xC7, 0x44, 0x84, 0x60, 0x00, 0x00, 0x00, 0x00] (o_b153_4 place_decfloat)
      rmap%[(0, 61), (4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 489) := by
  have f4 := (spec_C744846000000000 (place_decfloat.pc code 488)).facts
  have r4 := (spec_C744846000000000 (place_decfloat.pc code 488)).run cm blockCode
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (4, 4), (13, 57), (15, 15)]) (p' := place_decfloat.pc code 489) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b153 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .terminate (.br ⟨.local 125, RegMap.args [(0, 61), (4, 4), (13, 57), (15, 15)] 64⟩)

theorem last_b153 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 61), (4, 4), (13, 57), (15, 15)] (place_decfloat.pc code 489)
      [0xE9, 0x0D, 0xFE, 0xFF, 0xFF] (t_b153 place_decfloat) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x0D, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 489) 0xfffffe0d (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 489) 0xfffffe0d (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 64) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 125) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b154_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 490) (addR32Imm8Effect (π.pc code 490) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 490) (fun s => s.RIP = (π.pc code 490)) (addR32Imm8Effect (π.pc code 490) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b154_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 154)) (place_decfloat.pc code 490)
      [0x41, 0x83, 0xC5, 0x01] (o_b154_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (13, 55)] (place_decfloat.pc code 491) := by
  have f0 := (spec_4183C501 (place_decfloat.pc code 490)).facts
  have r0 := (spec_4183C501 (place_decfloat.pc code 490)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (13, 55)]) (p' := place_decfloat.pc code 491) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b154_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 491) (andR32Imm32Effect (π.pc code 491) 7 13 0x7ff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 491) (fun s => s.RIP = (π.pc code 491)) (andR32Imm32Effect (π.pc code 491) 7 13 0x7ff) (Reg.operands [.gpr 13] [])) #v[55]
    (.nil))

theorem instr_b154_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (4, 4), (13, 55)] (place_decfloat.pc code 491)
      [0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00] (o_b154_1 place_decfloat)
      rmap%[(0, 0), (4, 4), (13, 57)] (place_decfloat.pc code 492) := by
  have f1 := (spec_4181E5FF070000 (place_decfloat.pc code 491)).facts
  have r1 := (spec_4181E5FF070000 (place_decfloat.pc code 491)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (4, 4), (13, 57)]) (p' := place_decfloat.pc code 492) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b154_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 492) (leaR32Effect (π.pc code 492) 4 2 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 492) (fun s => s.RIP = (π.pc code 492)) (leaR32Effect (π.pc code 492) 4 2 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[57]
    (.nil))

theorem instr_b154_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (4, 4), (13, 57)] (place_decfloat.pc code 492)
      [0x41, 0x8D, 0x55, 0xFF] (o_b154_2 place_decfloat)
      rmap%[(0, 0), (2, 59), (4, 4), (13, 57)] (place_decfloat.pc code 493) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 492) (fun s => s.RIP = (place_decfloat.pc code 492)) (leaR32Effect (place_decfloat.pc code 492) 4 2 (.base 13 (.d8 0xff)))
      [.gpr 13] [] [.reg 2, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 492) 4 2 (.base 13 (.d8 0xff))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x55, 0xFF]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 492) 0x41 (by kernel_decide) 2 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 492) 0x41 (by kernel_decide) 2 (.base 13 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 59), (4, 4), (13, 57)]) (p' := place_decfloat.pc code 493) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b154_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 493) (movsxdR64R32Effect (π.pc code 493) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 493) (fun s => s.RIP = (π.pc code 493)) (movsxdR64R32Effect (π.pc code 493) 3 2 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.nil))

theorem instr_b154_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 59), (4, 4), (13, 57)] (place_decfloat.pc code 493)
      [0x48, 0x63, 0xD2] (o_b154_3 place_decfloat)
      rmap%[(0, 0), (2, 61), (4, 4), (13, 57)] (place_decfloat.pc code 494) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 493) (fun s => s.RIP = (place_decfloat.pc code 493)) (movsxdR64R32Effect (place_decfloat.pc code 493) 3 2 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 493) 3 2 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xD2]) f3
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 493) 0x48 (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 493) 0x48 (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 61), (4, 4), (13, 57)]) (p' := place_decfloat.pc code 494) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b154_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 494) (ForAllInputs (DataStorePre (π.pc code 494) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x60)) s ((π.pc code 494) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 494) 8 (.sib 4 (some 2) 2 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4, .gpr 2] [])) #v[4, 61]
    (.nil)

theorem instr_b154_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (4, 4), (13, 57)] (place_decfloat.pc code 494)
      [0xC7, 0x44, 0x94, 0x60, 0x00, 0x00, 0x00, 0x00] (o_b154_4 place_decfloat)
      rmap%[(0, 0), (2, 61), (4, 4), (13, 57)] (place_decfloat.pc code 495) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 494) (ForAllInputs (DataStorePre (place_decfloat.pc code 494) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x60)) s ((place_decfloat.pc code 494) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (place_decfloat.pc code 494) 8 (.sib 4 (some 2) 2 (.d8 0x60)) 0x0)
      [.gpr 4, .gpr 2] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_decfloat.pc code 494) 8 (.sib 4 (some 2) 2 (.d8 0x60)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x44, 0x94, 0x60, 0x00, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_decfloat.pc code 494) (.sib 4 (some 2) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_decfloat.pc code 494) (.sib 4 (some 2) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (2, 61), (4, 4), (13, 57)]) (p' := place_decfloat.pc code 495) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b154 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .terminate (.br ⟨.local 126, RegMap.args [(0, 0), (2, 61), (4, 4), (13, 57)] 64⟩)

theorem last_b154 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (2, 61), (4, 4), (13, 57)] (place_decfloat.pc code 495)
      [0xE9, 0x15, 0xFE, 0xFF, 0xFF] (t_b154 place_decfloat) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x15, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 495) 0xfffffe15 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 495) 0xfffffe15 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 64) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 126) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b155_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 496) (movR32Imm32Effect (π.pc code 496) 6 14 0x1dcd65) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 496) (fun s => s.RIP = (π.pc code 496)) (movR32Imm32Effect (π.pc code 496) 6 14 0x1dcd65) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b155_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 155)) (place_decfloat.pc code 496)
      [0x41, 0xBE, 0x65, 0xCD, 0x1D, 0x00] (o_b155_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 497) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 496) (fun s => s.RIP = (place_decfloat.pc code 496)) (movR32Imm32Effect (place_decfloat.pc code 496) 6 14 0x1dcd65)
      [] [] [.reg 14, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 496) 6 14 0x1dcd65).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBE, 0x65, 0xCD, 0x1D, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place_decfloat.pc code 496) 0x41 0xbe (by kernel_decide) (by kernel_decide) 0x1dcd65) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place_decfloat.pc code 496) 0x41 0xbe (by kernel_decide) (by kernel_decide) 0x1dcd65) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (14, 55), (15, 15)]) (p' := place_decfloat.pc code 497) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b155_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 497) (movR32Imm32Effect (π.pc code 497) 6 11 0x1ff) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (movR32Imm32Effect (π.pc code 497) 6 11 0x1ff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b155_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 497)
      [0x41, 0xBB, 0xFF, 0x01, 0x00, 0x00] (o_b155_1 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 498) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 497) (fun s => s.RIP = (place_decfloat.pc code 497)) (movR32Imm32Effect (place_decfloat.pc code 497) 6 11 0x1ff)
      [] [] [.reg 11, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 497) 6 11 0x1ff).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBB, 0xFF, 0x01, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place_decfloat.pc code 497) 0x41 0xbb (by kernel_decide) (by kernel_decide) 0x1ff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place_decfloat.pc code 497) 0x41 0xbb (by kernel_decide) (by kernel_decide) 0x1ff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)]) (p' := place_decfloat.pc code 498) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b155_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 498) (movR32Imm32Effect (π.pc code 498) 5 1 0x9) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 498) (fun s => s.RIP = (π.pc code 498)) (movR32Imm32Effect (π.pc code 498) 5 1 0x9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b155_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 498)
      [0xB9, 0x09, 0x00, 0x00, 0x00] (o_b155_2 place_decfloat)
      rmap%[(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 499) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 498) (fun s => s.RIP = (place_decfloat.pc code 498)) (movR32Imm32Effect (place_decfloat.pc code 498) 5 1 0x9)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 498) 5 1 0x9).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x09, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_decfloat.pc code 498) 0xb9 (by kernel_decide) 0x9) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_decfloat.pc code 498) 0xb9 (by kernel_decide) 0x9) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)]) (p' := place_decfloat.pc code 499) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b155 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 175, RegMap.args [(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] 61⟩)

theorem last_b155 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 499)
      [0xE9, 0xE7, 0x00, 0x00, 0x00] (t_b155 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xE7, 0x00, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 499) 0xe7 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 499) 0xe7 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 175) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b156_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 500) (addR32Imm8Effect (π.pc code 500) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 500) (fun s => s.RIP = (π.pc code 500)) (addR32Imm8Effect (π.pc code 500) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b156_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 156)) (place_decfloat.pc code 500)
      [0x83, 0xC0, 0x01] (o_b156_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 501) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 500) (fun s => s.RIP = (place_decfloat.pc code 500)) (addR32Imm8Effect (place_decfloat.pc code 500) 3 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_decfloat.pc code 500) 3 0 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC0, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place_decfloat.pc code 500) 0xc0 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place_decfloat.pc code 500) 0xc0 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 501) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b156 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 501) (andEaxImm32Effect (π.pc code 501) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 501) (fun s => s.RIP = (π.pc code 501)) (andEaxImm32Effect (π.pc code 501) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 157, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] 59⟩)))

theorem last_b156 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 501)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (t_b156 place_decfloat) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 501)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 501)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := (place_decfloat.pc code 502)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b157_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 502) (cmpR32R32Effect (π.pc code 502) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[0, 13]
    (.letOp (n := 56) (.exec (π.pc code 502) (fun s => s.RIP = (π.pc code 502)) (cmpR32R32Effect (π.pc code 502) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[0, 13]
    (.nil))

theorem instr_b157_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 157)) (place_decfloat.pc code 502)
      [0x44, 0x39, 0xE8] (o_b157_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] (place_decfloat.pc code 503) := by
  have f0 := (spec_4439E8 (place_decfloat.pc code 502)).facts
  have r0 := (spec_4439E8 (place_decfloat.pc code 502)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 503) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b157 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 161, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 158, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b157 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] (place_decfloat.pc code 503)
      [0x74, 0x39] (t_b157 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x39])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 503) 4 0x39))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 503) 4 0x39))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 161) (fall := place_decfloat.blockAddr code 158) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b158_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 504) (movsxdR64R32Effect (π.pc code 504) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 504) (fun s => s.RIP = (π.pc code 504)) (movsxdR64R32Effect (π.pc code 504) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b158_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 158)) (place_decfloat.pc code 504)
      [0x48, 0x63, 0xF8] (o_b158_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 505) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 504) (fun s => s.RIP = (place_decfloat.pc code 504)) (movsxdR64R32Effect (place_decfloat.pc code 504) 3 7 0)
      [.gpr 0] [] [.reg 7, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 504) 3 7 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 504) 0x48 (by kernel_decide) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 504) 0x48 (by kernel_decide) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 505) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 505) (movR32M32LowEffect (π.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4, .gpr 7] []) (.reg (.gpr 2))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 505) (ForAllInputs (DataLoadPre (π.pc code 505) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((π.pc code 505) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 7] [])) #v[4, 55]
    (.nil))

theorem instr_b158_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 505)
      [0x8B, 0x54, 0xBC, 0x60] (o_b158_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 506) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 505) (ForAllInputs (DataLoadPre (place_decfloat.pc code 505) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((place_decfloat.pc code 505) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60)))
      [.gpr 4, .gpr 7] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x54, 0xBC, 0x60]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 506) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 506) (movR32R32Effect (π.pc code 506) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 506) (fun s => s.RIP = (π.pc code 506)) (movR32R32Effect (π.pc code 506) 2 6 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b158_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 506)
      [0x89, 0xD6] (o_b158_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 507) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 506) (fun s => s.RIP = (place_decfloat.pc code 506)) (movR32R32Effect (place_decfloat.pc code 506) 2 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 506) 2 6 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD6]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_decfloat.pc code 506) 0xd6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_decfloat.pc code 506) 0xd6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 507) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 507) (andR32R32Effect (π.pc code 507) 3 2 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 11] []) (.reg (.gpr 2))) #v[57, 11]
    (.letOp (n := 62) (.exec (π.pc code 507) (fun s => s.RIP = (π.pc code 507)) (andR32R32Effect (π.pc code 507) 3 2 11) (Reg.operands [.gpr 2, .gpr 11] [])) #v[57, 11]
    (.nil))

theorem instr_b158_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 507)
      [0x44, 0x21, 0xDA] (o_b158_3 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 61), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 508) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 507) (fun s => s.RIP = (place_decfloat.pc code 507)) (andR32R32Effect (place_decfloat.pc code 507) 3 2 11)
      [.gpr 2, .gpr 11] [] [.reg 2, .flags, .rip] :=
    ((andR32R32Effect_footprint (place_decfloat.pc code 507) 3 2 11).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x21, 0xDA]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r32_r32_rex_effect_step (place_decfloat.pc code 507) 0x44 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_r32_rex_effect_exact (place_decfloat.pc code 507) 0x44 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 508) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 508) (imulR32R32Effect (π.pc code 508) 4 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 14] []) (.reg (.gpr 2))) #v[61, 14]
    (.letOp (n := 64) (.exec (π.pc code 508) (fun s => s.RIP = (π.pc code 508)) (imulR32R32Effect (π.pc code 508) 4 2 14) (Reg.operands [.gpr 2, .gpr 14] [])) #v[61, 14]
    (.nil))

theorem instr_b158_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 61), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 508)
      [0x41, 0x0F, 0xAF, 0xD6] (o_b158_4 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 509) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 508) (fun s => s.RIP = (place_decfloat.pc code 508)) (imulR32R32Effect (place_decfloat.pc code 508) 4 2 14)
      [.gpr 2, .gpr 14] [] [.reg 2, .flags, .rip] :=
    ((imulR32R32Effect_footprint (place_decfloat.pc code 508) 4 2 14).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0xAF, 0xD6]) f4
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_rex_effect_step (place_decfloat.pc code 508) 0x41 (by kernel_decide) 0xd6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_rex_effect_exact (place_decfloat.pc code 508) 0x41 (by kernel_decide) 0xd6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 509) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 509) (shrR32ClEffect (π.pc code 509) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[59, 1]
    (.letOp (n := 66) (.exec (π.pc code 509) (fun s => s.RIP = (π.pc code 509)) (shrR32ClEffect (π.pc code 509) 2 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 1]
    (.nil))

theorem instr_b158_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 59), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 509)
      [0xD3, 0xEE] (o_b158_5 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 65), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 510) := by
  have f5 := (spec_D3EE (place_decfloat.pc code 509)).facts
  have r5 := (spec_D3EE (place_decfloat.pc code 509)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 65), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 510) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 510) (addR32R32Effect (π.pc code 510) 3 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 9] []) (.reg (.gpr 6))) #v[65, 9]
    (.letOp (n := 68) (.exec (π.pc code 510) (fun s => s.RIP = (π.pc code 510)) (addR32R32Effect (π.pc code 510) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[65, 9]
    (.nil))

theorem instr_b158_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 65), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 510)
      [0x44, 0x01, 0xCE] (o_b158_6 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 511) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 510) (fun s => s.RIP = (place_decfloat.pc code 510)) (addR32R32Effect (place_decfloat.pc code 510) 3 6 9)
      [.gpr 6, .gpr 9] [] [.reg 6, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_decfloat.pc code 510) 3 6 9).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x01, 0xCE]) f6
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step (place_decfloat.pc code 510) 0x44 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact (place_decfloat.pc code 510) 0x44 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 511) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 511) (ForAllInputs (DataStorePre (π.pc code 511) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((π.pc code 511) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 511) 6 (.sib 4 (some 7) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 7] [])) #v[67, 4, 55]
    (.nil)

theorem instr_b158_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 511)
      [0x89, 0x74, 0xBC, 0x60] (o_b158_7 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 512) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 511) (ForAllInputs (DataStorePre (place_decfloat.pc code 511) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((place_decfloat.pc code 511) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_decfloat.pc code 511) 6 (.sib 4 (some 7) 2 (.d8 0x60)))
      [.gpr 6, .gpr 4, .gpr 7] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_decfloat.pc code 511) 6 (.sib 4 (some 7) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x74, 0xBC, 0x60]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_decfloat.pc code 511) 6 (.sib 4 (some 7) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_decfloat.pc code 511) 6 (.sib 4 (some 7) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 512) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b158_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 512) (movR32R32Effect (π.pc code 512) 3 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[63]
    (.letOp (n := 71) (.exec (π.pc code 512) (fun s => s.RIP = (π.pc code 512)) (movR32R32Effect (π.pc code 512) 3 9 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b158_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 512)
      [0x41, 0x89, 0xD1] (o_b158_8 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 513) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 512) (fun s => s.RIP = (place_decfloat.pc code 512)) (movR32R32Effect (place_decfloat.pc code 512) 3 9 2)
      [.gpr 2] [] [.reg 9, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 512) 3 9 2).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xD1]) f8
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 512) 0x41 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 512) 0x41 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f8 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)]) (p' := place_decfloat.pc code 513) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b158_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 513) (cmpR32R32Effect (π.pc code 513) 3 0 12) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[0, 12]
    (.letOp (n := 73) (.exec (π.pc code 513) (fun s => s.RIP = (π.pc code 513)) (cmpR32R32Effect (π.pc code 513) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.nil))

theorem instr_b158_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] (place_decfloat.pc code 513)
      [0x44, 0x39, 0xE0] (o_b158_9 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)] (place_decfloat.pc code 514) := by
  have f9 := (spec_4439E0 (place_decfloat.pc code 513)).facts
  have r9 := (spec_4439E0 (place_decfloat.pc code 513)).run cm blockCode
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)]) (p' := place_decfloat.pc code 514) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b158 (_π : Placement) : Body LinuxUser.KernelData 74 :=
  .letOp (n := 74) (.pure (condOp 5)) #v[72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 156, RegMap.args [(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)] 75⟩ ⟨.local 159, RegMap.args [(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)] 75⟩))

theorem last_b158 (cm blockCode : CodeMap) :
    InstrLast (n := 74) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)] (place_decfloat.pc code 514)
      [0x75, 0xD2] (t_b158 place_decfloat) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xD2])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 514) 5 0xd2))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 514) 5 0xd2))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 74) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 156) (fall := place_decfloat.blockAddr code 159) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b159_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 515) (testR32R32Effect (π.pc code 515) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 515) (fun s => s.RIP = (π.pc code 515)) (testR32R32Effect (π.pc code 515) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.nil))

theorem instr_b159_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 159)) (place_decfloat.pc code 515)
      [0x85, 0xF6] (o_b159_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] (place_decfloat.pc code 516) := by
  have f0 := (spec_85F6 (place_decfloat.pc code 515)).facts
  have r0 := (spec_85F6 (place_decfloat.pc code 515)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 516) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b159 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 156, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 160, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b159 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] (place_decfloat.pc code 516)
      [0x75, 0xCE] (t_b159 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xCE])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 516) 5 0xce))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 516) 5 0xce))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 156) (fall := place_decfloat.blockAddr code 160) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b160_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 517) (andR32Imm32Effect (π.pc code 517) 7 15 0x7ff) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 517) (fun s => s.RIP = (π.pc code 517)) (andR32Imm32Effect (π.pc code 517) 7 15 0x7ff) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b160_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 160)) (place_decfloat.pc code 517)
      [0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00] (o_b160_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 55)] (place_decfloat.pc code 518) := by
  have f0 := (spec_4181E7FF070000 (place_decfloat.pc code 517)).facts
  have r0 := (spec_4181E7FF070000 (place_decfloat.pc code 517)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 55)]) (p' := place_decfloat.pc code 518) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b160_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 518) (subR32Imm8Effect (π.pc code 518) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 518) (fun s => s.RIP = (π.pc code 518)) (subR32Imm8Effect (π.pc code 518) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b160_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 55)] (place_decfloat.pc code 518)
      [0x41, 0x83, 0xEA, 0x09] (o_b160_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (13, 13), (14, 14), (15, 55)] (place_decfloat.pc code 519) := by
  have f1 := (spec_4183EA09 (place_decfloat.pc code 518)).facts
  have r1 := (spec_4183EA09 (place_decfloat.pc code 518)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (13, 13), (14, 14), (15, 55)]) (p' := place_decfloat.pc code 519) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b160_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 519) (movR32R32Effect (π.pc code 519) 3 12 15) (EffectPart.reads (.reg (.gpr 12)) [.gpr 15] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 519) (fun s => s.RIP = (π.pc code 519)) (movR32R32Effect (π.pc code 519) 3 12 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.nil))

theorem instr_b160_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (13, 13), (14, 14), (15, 55)] (place_decfloat.pc code 519)
      [0x45, 0x89, 0xFC] (o_b160_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 55)] (place_decfloat.pc code 520) := by
  have f2 := (spec_4589FC (place_decfloat.pc code 519)).facts
  have r2 := (spec_4589FC (place_decfloat.pc code 519)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 55)]) (p' := place_decfloat.pc code 520) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b160_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 520) (leaR32Effect (π.pc code 520) 4 15 (.base 15 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 520) (fun s => s.RIP = (π.pc code 520)) (leaR32Effect (π.pc code 520) 4 15 (.base 15 (.d8 0x1))) (Reg.operands [.gpr 15] [])) #v[55]
    (.nil))

theorem instr_b160_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 55)] (place_decfloat.pc code 520)
      [0x45, 0x8D, 0x7F, 0x01] (o_b160_3 place_decfloat)
      rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 61)] (place_decfloat.pc code 521) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 520) (fun s => s.RIP = (place_decfloat.pc code 520)) (leaR32Effect (place_decfloat.pc code 520) 4 15 (.base 15 (.d8 0x1)))
      [.gpr 15] [] [.reg 15, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 520) 4 15 (.base 15 (.d8 0x1))).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x7F, 0x01]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 520) 0x45 (by kernel_decide) 7 (.base 15 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 520) 0x45 (by kernel_decide) 7 (.base 15 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 61)]) (p' := place_decfloat.pc code 521) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b160 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 156, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 61)] 63⟩)

theorem last_b160 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 61)] (place_decfloat.pc code 521)
      [0xEB, 0xBA] (t_b160 place_decfloat) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xBA])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 521) 0xba (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 521) 0xba (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 156) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b161_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 522) (testR32R32Effect (π.pc code 522) 3 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 56) (.exec (π.pc code 522) (fun s => s.RIP = (π.pc code 522)) (testR32R32Effect (π.pc code 522) 3 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.nil))

theorem instr_b161_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 161)) (place_decfloat.pc code 522)
      [0x45, 0x85, 0xC9] (o_b161_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 523) := by
  have f0 := (spec_4585C9 (place_decfloat.pc code 522)).facts
  have r0 := (spec_4585C9 (place_decfloat.pc code 522)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 523) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b161 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 164, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 162, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b161 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 523)
      [0x74, 0x1D] (t_b161 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1D])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 523) 4 0x1d))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 523) 4 0x1d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 164) (fall := place_decfloat.blockAddr code 162) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b162_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 524) (leaR32Effect (π.pc code 524) 4 0 (.base 13 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 524) (fun s => s.RIP = (π.pc code 524)) (leaR32Effect (π.pc code 524) 4 0 (.base 13 (.d8 0x1))) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b162_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 162)) (place_decfloat.pc code 524)
      [0x41, 0x8D, 0x45, 0x01] (o_b162_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 525) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 524) (fun s => s.RIP = (place_decfloat.pc code 524)) (leaR32Effect (place_decfloat.pc code 524) 4 0 (.base 13 (.d8 0x1)))
      [.gpr 13] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 524) 4 0 (.base 13 (.d8 0x1))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x45, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 524) 0x41 (by kernel_decide) 0 (.base 13 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 524) 0x41 (by kernel_decide) 0 (.base 13 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 525) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b162_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 525) (andEaxImm32Effect (π.pc code 525) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 525) (fun s => s.RIP = (π.pc code 525)) (andEaxImm32Effect (π.pc code 525) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b162_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 525)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b162_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 526) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 525)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 525)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 526) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b162_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 526) (cmpR32R32Effect (π.pc code 526) 3 0 12) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[57, 12]
    (.letOp (n := 60) (.exec (π.pc code 526) (fun s => s.RIP = (π.pc code 526)) (cmpR32R32Effect (π.pc code 526) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[57, 12]
    (.nil))

theorem instr_b162_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 526)
      [0x44, 0x39, 0xE0] (o_b162_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] (place_decfloat.pc code 527) := by
  have f2 := (spec_4439E0 (place_decfloat.pc code 526)).facts
  have r2 := (spec_4439E0 (place_decfloat.pc code 526)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)]) (p' := place_decfloat.pc code 527) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b162 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 176, RegMap.args [(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩ ⟨.local 163, RegMap.args [(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩))

theorem last_b162 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] (place_decfloat.pc code 527)
      [0x0F, 0x84, 0x8B, 0x00, 0x00, 0x00] (t_b162 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x8B, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 527) 4 0x8b))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 527) 4 0x8b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 176) (fall := place_decfloat.blockAddr code 163) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b163_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 528) (movsxdR64R32Effect (π.pc code 528) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 528) (fun s => s.RIP = (π.pc code 528)) (movsxdR64R32Effect (π.pc code 528) 3 13 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b163_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 163)) (place_decfloat.pc code 528)
      [0x4D, 0x63, 0xED] (o_b163_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 55), (15, 15)] (place_decfloat.pc code 529) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 528) (fun s => s.RIP = (place_decfloat.pc code 528)) (movsxdR64R32Effect (place_decfloat.pc code 528) 3 13 13)
      [.gpr 13] [] [.reg 13, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 528) 3 13 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xED]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 528) 0x4d (by kernel_decide) 0xed (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 528) 0x4d (by kernel_decide) 0xed (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 55), (15, 15)]) (p' := place_decfloat.pc code 529) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b163_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 529) (ForAllInputs (DataStorePre (π.pc code 529) (fun s => AddrMode.addr (.sib 4 (some 13) 2 (.d8 0x60)) s ((π.pc code 529) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 529) 9 (.sib 4 (some 13) 2 (.d8 0x60))) (Reg.operands [.gpr 9, .gpr 4, .gpr 13] [])) #v[9, 4, 55]
    (.nil)

theorem instr_b163_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 55), (15, 15)] (place_decfloat.pc code 529)
      [0x46, 0x89, 0x4C, 0xAC, 0x60] (o_b163_1 place_decfloat)
      rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 55), (15, 15)] (place_decfloat.pc code 530) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 529) (ForAllInputs (DataStorePre (place_decfloat.pc code 529) (fun s => AddrMode.addr (.sib 4 (some 13) 2 (.d8 0x60)) s ((place_decfloat.pc code 529) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (place_decfloat.pc code 529) 9 (.sib 4 (some 13) 2 (.d8 0x60)))
      [.gpr 9, .gpr 4, .gpr 13] [] [.rip] :=
    ((movM32R32Effect_footprint (place_decfloat.pc code 529) 9 (.sib 4 (some 13) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x46, 0x89, 0x4C, 0xAC, 0x60]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data (place_decfloat.pc code 529) 0x46 (by kernel_decide) 1 (.sib 4 (some 13) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data (place_decfloat.pc code 529) 0x46 (by kernel_decide) 1 (.sib 4 (some 13) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 55), (15, 15)]) (p' := place_decfloat.pc code 530) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b163 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 530) (movR32R32Effect (π.pc code 530) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 530) (fun s => s.RIP = (π.pc code 530)) (movR32R32Effect (π.pc code 530) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 164, RegMap.args [(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 58), (15, 15)] 60⟩)))

theorem last_b163 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 55), (15, 15)] (place_decfloat.pc code 530)
      [0x41, 0x89, 0xC5] (t_b163 place_decfloat) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 530) (fun s => s.RIP = (place_decfloat.pc code 530)) (movR32R32Effect (place_decfloat.pc code 530) 3 13 0)
      [.gpr 0] [] [.reg 13, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 530) 3 13 0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xC5]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 530) 0x41 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 530) 0x41 0xc5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 58), (15, 15)]) (p' := (place_decfloat.pc code 531)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b164_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 531) (cmpR32R32Effect (π.pc code 531) 3 12 13) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 13] []) (.flag .ZF)) #v[12, 13]
    (.letOp (n := 56) (.exec (π.pc code 531) (fun s => s.RIP = (π.pc code 531)) (cmpR32R32Effect (π.pc code 531) 3 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[12, 13]
    (.nil))

theorem instr_b164_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 164)) (place_decfloat.pc code 531)
      [0x45, 0x39, 0xEC] (o_b164_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 532) := by
  have f0 := (spec_4539EC (place_decfloat.pc code 531)).facts
  have r0 := (spec_4539EC (place_decfloat.pc code 531)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 532) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b164 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 172, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 165, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b164 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 532)
      [0x74, 0x49] (t_b164 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x49])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 532) 4 0x49))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 532) 4 0x49))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 172) (fall := place_decfloat.blockAddr code 165) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b165_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 533) (movsxdR64R32Effect (π.pc code 533) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 533) (fun s => s.RIP = (π.pc code 533)) (movsxdR64R32Effect (π.pc code 533) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b165_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 165)) (place_decfloat.pc code 533)
      [0x49, 0x63, 0xC4] (o_b165_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 534) := by
  have f0 := (spec_4963C4 (place_decfloat.pc code 533)).facts
  have r0 := (spec_4963C4 (place_decfloat.pc code 533)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 534) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b165_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 534) (movR32M32LowEffect (π.pc code 534) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 534) (ForAllInputs (DataLoadPre (π.pc code 534) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 534) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 534) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 55]
    (.nil))

theorem instr_b165_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 534)
      [0x8B, 0x44, 0x84, 0x60] (o_b165_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 535) := by
  have f1 := (spec_8B448460 (place_decfloat.pc code 534)).facts
  have r1 := (spec_8B448460 (place_decfloat.pc code 534)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 535) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b165_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 535) (cmpR32Imm8Effect (π.pc code 535) 3 0 0x11) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 535) (cmpR32Imm8Effect (π.pc code 535) 3 0 0x11) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 535) (fun s => s.RIP = (π.pc code 535)) (cmpR32Imm8Effect (π.pc code 535) 3 0 0x11) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil)))

theorem instr_b165_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 535)
      [0x83, 0xF8, 0x11] (o_b165_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)] (place_decfloat.pc code 536) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 535) (fun s => s.RIP = (place_decfloat.pc code 535)) (cmpR32Imm8Effect (place_decfloat.pc code 535) 3 0 0x11)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 535) 3 0 0x11).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x11]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 535) 0xf8 0x11 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 535) 0xf8 0x11 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)]) (p' := place_decfloat.pc code 536) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b165 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 172, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)] 63⟩ ⟨.local 166, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)] 63⟩))

theorem last_b165 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)] (place_decfloat.pc code 536)
      [0x76, 0x3D] (t_b165 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x3D])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 536) 6 0x3d))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 536) 6 0x3d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 172) (fall := place_decfloat.blockAddr code 166) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b166_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 537) (cmpR32Imm8Effect (π.pc code 537) 3 0 0x12) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 537) (fun s => s.RIP = (π.pc code 537)) (cmpR32Imm8Effect (π.pc code 537) 3 0 0x12) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b166_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 166)) (place_decfloat.pc code 537)
      [0x83, 0xF8, 0x12] (o_b166_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 538) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 537) (fun s => s.RIP = (place_decfloat.pc code 537)) (cmpR32Imm8Effect (place_decfloat.pc code 537) 3 0 0x12)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 537) 3 0 0x12).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x12]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 537) 0xf8 0x12 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 537) 0xf8 0x12 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 538) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b166 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 173, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 167, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b166 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 538)
      [0x75, 0x42] (t_b166 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x42])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 538) 5 0x42))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 538) 5 0x42))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 173) (fall := place_decfloat.blockAddr code 167) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b167_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 539) (movR32R32Effect (π.pc code 539) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 539) (fun s => s.RIP = (π.pc code 539)) (movR32R32Effect (π.pc code 539) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b167_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 167)) (place_decfloat.pc code 539)
      [0x44, 0x89, 0xF8] (o_b167_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 540) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 539) (fun s => s.RIP = (place_decfloat.pc code 539)) (movR32R32Effect (place_decfloat.pc code 539) 3 0 15)
      [.gpr 15] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 539) 3 0 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 539) 0x44 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 539) 0x44 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 540) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b167_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 540) (andEaxImm32Effect (π.pc code 540) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 540) (fun s => s.RIP = (π.pc code 540)) (andEaxImm32Effect (π.pc code 540) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b167_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 540)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b167_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 541) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 540)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 540)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 541) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b167_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 541) (cmpR32R32Effect (π.pc code 541) 3 13 0) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 0] []) (.flag .ZF)) #v[13, 57]
    (.letOp (n := 60) (.exec (π.pc code 541) (fun s => s.RIP = (π.pc code 541)) (cmpR32R32Effect (π.pc code 541) 3 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 57]
    (.nil))

theorem instr_b167_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 541)
      [0x41, 0x39, 0xC5] (o_b167_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] (place_decfloat.pc code 542) := by
  have f2 := (spec_4139C5 (place_decfloat.pc code 541)).facts
  have r2 := (spec_4139C5 (place_decfloat.pc code 541)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)]) (p' := place_decfloat.pc code 542) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b167 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 172, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩ ⟨.local 168, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩))

theorem last_b167 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] (place_decfloat.pc code 542)
      [0x74, 0x2B] (t_b167 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x2B])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 542) 4 0x2b))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 542) 4 0x2b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 172) (fall := place_decfloat.blockAddr code 168) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b168_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 543) (movR32M32LowEffect (π.pc code 543) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 0]
    (.letOp (n := 56) (.exec (π.pc code 543) (ForAllInputs (DataLoadPre (π.pc code 543) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 543) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 543) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.nil))

theorem instr_b168_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 168)) (place_decfloat.pc code 543)
      [0x8B, 0x44, 0x84, 0x60] (o_b168_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 544) := by
  have f0 := (spec_8B448460 (place_decfloat.pc code 543)).facts
  have r0 := (spec_8B448460 (place_decfloat.pc code 543)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 544) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b168_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 544) (cmpEaxImm32Effect (π.pc code 544) 0x1aa0c608) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 544) (cmpEaxImm32Effect (π.pc code 544) 0x1aa0c608) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 544) (fun s => s.RIP = (π.pc code 544)) (cmpEaxImm32Effect (π.pc code 544) 0x1aa0c608) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil)))

theorem instr_b168_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 544)
      [0x3D, 0x08, 0xC6, 0xA0, 0x1A] (o_b168_1 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)] (place_decfloat.pc code 545) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 544) (fun s => s.RIP = (place_decfloat.pc code 544)) (cmpEaxImm32Effect (place_decfloat.pc code 544) 0x1aa0c608)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpEaxImm32Effect_footprint (place_decfloat.pc code 544) 0x1aa0c608).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x3D, 0x08, 0xC6, 0xA0, 0x1A]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step (place_decfloat.pc code 544) 0x1aa0c608) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact (place_decfloat.pc code 544) 0x1aa0c608) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)]) (p' := place_decfloat.pc code 545) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b168 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 172, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)] 61⟩ ⟨.local 169, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)] 61⟩))

theorem last_b168 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)] (place_decfloat.pc code 545)
      [0x76, 0x20] (t_b168 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x20])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 545) 6 0x20))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 545) 6 0x20))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 172) (fall := place_decfloat.blockAddr code 169) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b169_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 546) (cmpEaxImm32Effect (π.pc code 546) 0x1aa0c609) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 546) (fun s => s.RIP = (π.pc code 546)) (cmpEaxImm32Effect (π.pc code 546) 0x1aa0c609) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b169_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 169)) (place_decfloat.pc code 546)
      [0x3D, 0x09, 0xC6, 0xA0, 0x1A] (o_b169_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 547) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 546) (fun s => s.RIP = (place_decfloat.pc code 546)) (cmpEaxImm32Effect (place_decfloat.pc code 546) 0x1aa0c609)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpEaxImm32Effect_footprint (place_decfloat.pc code 546) 0x1aa0c609).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x3D, 0x09, 0xC6, 0xA0, 0x1A]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step (place_decfloat.pc code 546) 0x1aa0c609) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact (place_decfloat.pc code 546) 0x1aa0c609) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 547) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b169 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 173, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 170, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b169 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 547)
      [0x75, 0x23] (t_b169 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x23])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 547) 5 0x23))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 547) 5 0x23))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 173) (fall := place_decfloat.blockAddr code 170) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b170_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 548) (leaR32Effect (π.pc code 548) 5 0 (.sib 12 none 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 548) (fun s => s.RIP = (π.pc code 548)) (leaR32Effect (π.pc code 548) 5 0 (.sib 12 none 0 (.d8 0x2))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b170_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 170)) (place_decfloat.pc code 548)
      [0x41, 0x8D, 0x44, 0x24, 0x02] (o_b170_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 549) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 548) (fun s => s.RIP = (place_decfloat.pc code 548)) (leaR32Effect (place_decfloat.pc code 548) 5 0 (.sib 12 none 0 (.d8 0x2)))
      [.gpr 12] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 548) 5 0 (.sib 12 none 0 (.d8 0x2))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x44, 0x24, 0x02]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 548) 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 548) 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 549) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b170_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 549) (andEaxImm32Effect (π.pc code 549) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 549) (fun s => s.RIP = (π.pc code 549)) (andEaxImm32Effect (π.pc code 549) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b170_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 549)
      [0x25, 0xFF, 0x07, 0x00, 0x00] (o_b170_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 550) := by
  have f1 := (spec_25FF070000 (place_decfloat.pc code 549)).facts
  have r1 := (spec_25FF070000 (place_decfloat.pc code 549)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 550) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b170_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 550) (cmpR32R32Effect (π.pc code 550) 3 13 0) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 0] []) (.flag .ZF)) #v[13, 57]
    (.letOp (n := 60) (.exec (π.pc code 550) (fun s => s.RIP = (π.pc code 550)) (cmpR32R32Effect (π.pc code 550) 3 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 57]
    (.nil))

theorem instr_b170_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 550)
      [0x41, 0x39, 0xC5] (o_b170_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] (place_decfloat.pc code 551) := by
  have f2 := (spec_4139C5 (place_decfloat.pc code 550)).facts
  have r2 := (spec_4139C5 (place_decfloat.pc code 550)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)]) (p' := place_decfloat.pc code 551) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b170 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 172, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩ ⟨.local 171, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩))

theorem last_b170 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] (place_decfloat.pc code 551)
      [0x74, 0x0A] (t_b170 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x0A])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 551) 4 0xa))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 551) 4 0xa))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 172) (fall := place_decfloat.blockAddr code 171) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b171_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 552) (cmpMImm32Effect (π.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff) (EffectPart.reads (.flag .CF) [.gpr 4, .gpr 0] []) (.flag .CF)) #v[4, 0]
    (.letOp (n := 56) (.out (π.pc code 552) (cmpMImm32Effect (π.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 0] []) (.flag .ZF)) #v[4, 0]
    (.letOp (n := 57) (.exec (π.pc code 552) (ForAllInputs (DataLoadPre (π.pc code 552) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 552) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.nil)))

theorem instr_b171_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 171)) (place_decfloat.pc code 552)
      [0x81, 0x7C, 0x84, 0x60, 0xFF, 0xE5, 0x4A, 0x2A] (o_b171_0 place_decfloat)
      rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)] (place_decfloat.pc code 553) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 552) (ForAllInputs (DataLoadPre (place_decfloat.pc code 552) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((place_decfloat.pc code 552) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (place_decfloat.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff)
      [.gpr 4, .gpr 0] [] [.flags, .rip] :=
    ((cmpMImm32Effect32_footprint (place_decfloat.pc code 552) 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0x7C, 0x84, 0x60, 0xFF, 0xE5, 0x4A, 0x2A]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data (place_decfloat.pc code 552) (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2a4ae5ff)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data (place_decfloat.pc code 552) (.sib 4 (some 0) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2a4ae5ff)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)]) (p' := place_decfloat.pc code 553) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b171 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 173, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)] 59⟩ ⟨.local 172, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)] 59⟩))

theorem last_b171 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)] (place_decfloat.pc code 553)
      [0x77, 0x0A] (t_b171 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x0A])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 553) 7 0xa))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 553) 7 0xa))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 173) (fall := place_decfloat.blockAddr code 172) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b172_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 554) (cmpR32Imm8Effect (π.pc code 554) 4 10 0x1b) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 554) (fun s => s.RIP = (π.pc code 554)) (cmpR32Imm8Effect (π.pc code 554) 4 10 0x1b) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b172_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 172)) (place_decfloat.pc code 554)
      [0x41, 0x83, 0xFA, 0x1B] (o_b172_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 555) := by
  have f0 := (spec_4183FA1B (place_decfloat.pc code 554)).facts
  have r0 := (spec_4183FA1B (place_decfloat.pc code 554)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 555) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b172 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 123, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 173, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b172 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 555)
      [0x0F, 0x84, 0xE1, 0xFC, 0xFF, 0xFF] (t_b172 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xE1, 0xFC, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 555) 4 0xfffffce1))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 555) 4 0xfffffce1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 123) (fall := place_decfloat.blockAddr code 173) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b173_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 556) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 556) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 556) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 556) (fun s => s.RIP = (π.pc code 556)) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))))

theorem instr_b173_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 173)) (place_decfloat.pc code 556)
      [0x41, 0x83, 0xFA, 0x24] (o_b173_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 557) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 556) (fun s => s.RIP = (place_decfloat.pc code 556)) (cmpR32Imm8Effect (place_decfloat.pc code 556) 4 10 0x24)
      [.gpr 10] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 556) 4 10 0x24).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFA, 0x24]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place_decfloat.pc code 556) 0x41 0xfa 0x24 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place_decfloat.pc code 556) 0x41 0xfa 0x24 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 557) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b173 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 155, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 174, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b173 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 557)
      [0x0F, 0x8F, 0x14, 0xFF, 0xFF, 0xFF] (t_b173 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0x14, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 557) 15 0xffffff14))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 557) 15 0xffffff14))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 155) (fall := place_decfloat.blockAddr code 174) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b174_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 558) (movR32Imm32Effect (π.pc code 558) 6 14 0x1dcd6500) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 558) (fun s => s.RIP = (π.pc code 558)) (movR32Imm32Effect (π.pc code 558) 6 14 0x1dcd6500) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b174_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 174)) (place_decfloat.pc code 558)
      [0x41, 0xBE, 0x00, 0x65, 0xCD, 0x1D] (o_b174_0 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 559) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 558) (fun s => s.RIP = (place_decfloat.pc code 558)) (movR32Imm32Effect (place_decfloat.pc code 558) 6 14 0x1dcd6500)
      [] [] [.reg 14, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 558) 6 14 0x1dcd6500).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBE, 0x00, 0x65, 0xCD, 0x1D]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place_decfloat.pc code 558) 0x41 0xbe (by kernel_decide) (by kernel_decide) 0x1dcd6500) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place_decfloat.pc code 558) 0x41 0xbe (by kernel_decide) (by kernel_decide) 0x1dcd6500) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (14, 55), (15, 15)]) (p' := place_decfloat.pc code 559) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b174_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 559) (movR32Imm32Effect (π.pc code 559) 6 11 0x1) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 559) (fun s => s.RIP = (π.pc code 559)) (movR32Imm32Effect (π.pc code 559) 6 11 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b174_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 559)
      [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00] (o_b174_1 place_decfloat)
      rmap%[(4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] (place_decfloat.pc code 560) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 559) (fun s => s.RIP = (place_decfloat.pc code 559)) (movR32Imm32Effect (place_decfloat.pc code 559) 6 11 0x1)
      [] [] [.reg 11, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 559) 6 11 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place_decfloat.pc code 559) 0x41 0xbb (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place_decfloat.pc code 559) 0x41 0xbb (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)]) (p' := place_decfloat.pc code 560) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.decfloat
