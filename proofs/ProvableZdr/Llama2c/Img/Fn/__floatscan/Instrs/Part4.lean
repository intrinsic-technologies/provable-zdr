/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__floatscan

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_83F830 (p : BitVec 64) :
    EngineSpec p [0x83, 0xF8, 0x30] (fun s => s.RIP = p) (cmpR32Imm8Effect p 3 0 0x30)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x30]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step p 0xf8 0x30 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact p 0xf8 0x30 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 3 0 0x30).facts pre_rip)

private theorem spec_488B4308 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x43, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x43, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_483B83B8000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s (p + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect p 0 (.base 3 (.d32 0xb8)))
      [.gpr 0, .gpr 3] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64M64Effect_footprint p 0 (.base 3 (.d32 0xb8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488D5001 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x50, 0x01] (fun s => s.RIP = p) (leaR64Effect p 2 (.base 0 (.d8 0x1)))
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x50, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 2 (.base 0 (.d8 0x1))).facts pre_rip)

private theorem spec_48895308 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x53, 0x08] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movM64R64Effect p 2 (.base 3 (.d8 0x8)))
      [.gpr 2, .gpr 3] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x53, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 2 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 2 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 2 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_0FB600 (p : BitVec 64) :
    EngineSpec p [0x0F, 0xB6, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect p 3 0 (.base 0 .none))
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data p 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data p 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movzxR32M8Effect_footprint p 3 0 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4531C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xC9] (fun s => s.RIP = p) (xorR32R32Effect p 3 9 9)
      [] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 9).facts pre_rip)

private theorem spec_83F82E (p : BitVec 64) :
    EngineSpec p [0x83, 0xF8, 0x2E] (fun s => s.RIP = p) (cmpR32Imm8Effect p 3 0 0x2e)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x2E]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step p 0xf8 0x2e (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact p 0xf8 0x2e (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 3 0 0x2e).facts pre_rip)

private theorem spec_4889DF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDF] (fun s => s.RIP = p) (movR64R64Effect p 7 3)
      [.gpr 3] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 3).facts pre_rip)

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

private theorem spec_BE01000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x1)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x1).facts pre_rip)

private theorem spec_41BA01000000 (p : BitVec 64) :
    EngineSpec p [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 6 10 0x1)
      [] [] [.reg 10, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step p 0x41 0xba (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact p 0x41 0xba (by kernel_decide) (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 6 10 0x1).facts pre_rip)

private theorem spec_83F839 (p : BitVec 64) :
    EngineSpec p [0x83, 0xF8, 0x39] (fun s => s.RIP = p) (cmpR32Imm8Effect p 3 0 0x39)
      [.gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x39]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step p 0xf8 0x39 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact p 0xf8 0x39 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 3 0 0x39).facts pre_rip)

private theorem spec_4883F907 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xF9, 0x07] (fun s => s.RIP = p) (cmpR64Imm8Effect p 1 0x7)
      [.gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF9, 0x07]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step p 0x48 0xf9 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact p 0x48 0xf9 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64Imm8Effect_footprint p 1 0x7).facts pre_rip)

private theorem spec_41C1E704 (p : BitVec 64) :
    EngineSpec p [0x41, 0xC1, 0xE7, 0x04] (fun s => s.RIP = p) (shlR32Effect p 4 15 4)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE7, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step p 0x41 0xe7 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact p 0x41 0xe7 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shlR32Effect_footprint p 4 15 4).facts pre_rip)

private theorem spec_4585D2 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xD2] (fun s => s.RIP = p) (testR32R32Effect p 3 10 10)
      [.gpr 10, .gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 10 10).facts pre_rip)

noncomputable def o_b89_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 240) (cmpR32Imm8Effect (π.pc code 240) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (cmpR32Imm8Effect (π.pc code 240) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b89_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 89)) (place___floatscan.pc code 240)
      [0x83, 0xF8, 0x30] (o_b89_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 241) := by
  have f0 := (spec_83F830 (place___floatscan.pc code 240)).facts
  have r0 := (spec_83F830 (place___floatscan.pc code 240)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 241) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b89 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 92, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b89 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 241)
      [0x75, 0x1A] (t_b89 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x1A])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 241) 5 0x1a))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 241) 5 0x1a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 92) (fall := place___floatscan.blockAddr code 90) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b90_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 242) (movR64M64Effect (π.pc code 242) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 242) (ForAllInputs (DataLoadPre (π.pc code 242) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 242) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 242) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b90_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 90)) (place___floatscan.pc code 242)
      [0x48, 0x8B, 0x43, 0x08] (o_b90_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 243) := by
  have f0 := (spec_488B4308 (place___floatscan.pc code 242)).facts
  have r0 := (spec_488B4308 (place___floatscan.pc code 242)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 243) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b90_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 243) (cmpR64M64Effect (π.pc code 243) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 243) (ForAllInputs (DataLoadPre (π.pc code 243) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 243) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 243) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b90_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 243)
      [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (o_b90_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 244) := by
  have f1 := (spec_483B83B8000000 (place___floatscan.pc code 243)).facts
  have r1 := (spec_483B83B8000000 (place___floatscan.pc code 243)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 244) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b90 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 87, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 91, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b90 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 244)
      [0x74, 0xE1] (t_b90 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xE1])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 244) 4 0xe1))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 244) 4 0xe1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 87) (fall := place___floatscan.blockAddr code 91) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b91_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 245) (leaR64Effect (π.pc code 245) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (leaR64Effect (π.pc code 245) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b91_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 91)) (place___floatscan.pc code 245)
      [0x48, 0x8D, 0x50, 0x01] (o_b91_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 246) := by
  have f0 := (spec_488D5001 (place___floatscan.pc code 245)).facts
  have r0 := (spec_488D5001 (place___floatscan.pc code 245)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 246) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b91_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 246) (ForAllInputs (DataStorePre (π.pc code 246) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 246) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 246) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b91_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 246)
      [0x48, 0x89, 0x53, 0x08] (o_b91_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 247) := by
  have f1 := (spec_48895308 (place___floatscan.pc code 246)).facts
  have r1 := (spec_48895308 (place___floatscan.pc code 246)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 247) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b91_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 247) (movzxR32M8Effect (π.pc code 247) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 247) (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 247) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 247) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b91_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 247)
      [0x0F, 0xB6, 0x00] (o_b91_2 place___floatscan)
      rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 248) := by
  have f2 := (spec_0FB600 (place___floatscan.pc code 247)).facts
  have r2 := (spec_0FB600 (place___floatscan.pc code 247)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 248) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b91 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 88, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)

theorem last_b91 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 248)
      [0xEB, 0xDC] (t_b91 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xDC])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 248) 0xdc (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 248) 0xdc (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 88) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b92_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 249) (xorR32R32Effect (π.pc code 249) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (xorR32R32Effect (π.pc code 249) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b92_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 92)) (place___floatscan.pc code 249)
      [0x45, 0x31, 0xC9] (o_b92_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 250) := by
  have f0 := (spec_4531C9 (place___floatscan.pc code 249)).facts
  have r0 := (spec_4531C9 (place___floatscan.pc code 249)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 250) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b92_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 250) (xorR32R32Effect (π.pc code 250) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (xorR32R32Effect (π.pc code 250) 3 10 10) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b92_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 250)
      [0x45, 0x31, 0xD2] (o_b92_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 251) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 250) (fun s => s.RIP = (place___floatscan.pc code 250)) (xorR32R32Effect (place___floatscan.pc code 250) 3 10 10)
      [] [] [.reg 10, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___floatscan.pc code 250) 3 10).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place___floatscan.pc code 250) 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place___floatscan.pc code 250) 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 251) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b92_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 251) (cmpR32Imm8Effect (π.pc code 251) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (cmpR32Imm8Effect (π.pc code 251) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b92_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 251)
      [0x83, 0xF8, 0x2E] (o_b92_2 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 252) := by
  have f2 := (spec_83F82E (place___floatscan.pc code 251)).facts
  have r2 := (spec_83F82E (place___floatscan.pc code 251)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 252) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b92 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b92 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 252)
      [0x74, 0x16] (t_b92 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x16])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 252) 4 0x16))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 252) 4 0x16))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 94) (fall := place___floatscan.blockAddr code 93) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b93 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 253)

theorem last_b93 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 93)) (place___floatscan.pc code 253)
      [0xD9, 0xE8] (t_b93 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b94_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 254) (movR64M64Effect (π.pc code 254) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 254) (ForAllInputs (DataLoadPre (π.pc code 254) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 254) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 254) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b94_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 94)) (place___floatscan.pc code 254)
      [0x48, 0x8B, 0x43, 0x08] (o_b94_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 255) := by
  have f0 := (spec_488B4308 (place___floatscan.pc code 254)).facts
  have r0 := (spec_488B4308 (place___floatscan.pc code 254)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 255) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b94_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 255) (cmpR64M64Effect (π.pc code 255) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 255) (ForAllInputs (DataLoadPre (π.pc code 255) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 255) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 255) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b94_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 255)
      [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (o_b94_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 256) := by
  have f1 := (spec_483B83B8000000 (place___floatscan.pc code 255)).facts
  have r1 := (spec_483B83B8000000 (place___floatscan.pc code 255)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 256) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b94 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 97, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 95, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b94 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 256)
      [0x74, 0x10] (t_b94 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x10])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 256) 4 0x10))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 256) 4 0x10))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 97) (fall := place___floatscan.blockAddr code 95) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b95_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 257) (leaR64Effect (π.pc code 257) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (leaR64Effect (π.pc code 257) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b95_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 95)) (place___floatscan.pc code 257)
      [0x48, 0x8D, 0x50, 0x01] (o_b95_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 258) := by
  have f0 := (spec_488D5001 (place___floatscan.pc code 257)).facts
  have r0 := (spec_488D5001 (place___floatscan.pc code 257)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 258) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b95_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 258) (ForAllInputs (DataStorePre (π.pc code 258) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 258) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 258) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b95_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 258)
      [0x48, 0x89, 0x53, 0x08] (o_b95_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 259) := by
  have f1 := (spec_48895308 (place___floatscan.pc code 258)).facts
  have r1 := (spec_48895308 (place___floatscan.pc code 258)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 259) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b95 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 259) (movzxR32M8Effect (π.pc code 259) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 259) (ForAllInputs (DataLoadPre (π.pc code 259) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 259) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 259) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 96, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)))

theorem last_b95 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 259)
      [0x0F, 0xB6, 0x00] (t_b95 place___floatscan) := by
  have f2 := (spec_0FB600 (place___floatscan.pc code 259)).facts
  have r2 := (spec_0FB600 (place___floatscan.pc code 259)).run cm blockCode
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___floatscan.pc code 260)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b96_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 260) (xorR32R32Effect (π.pc code 260) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (xorR32R32Effect (π.pc code 260) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b96_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 96)) (place___floatscan.pc code 260)
      [0x45, 0x31, 0xC9] (o_b96_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 261) := by
  have f0 := (spec_4531C9 (place___floatscan.pc code 260)).facts
  have r0 := (spec_4531C9 (place___floatscan.pc code 260)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 261) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b96 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 102, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b96 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 261)
      [0xEB, 0x29] (t_b96 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x29])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 261) 0x29 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 261) 0x29 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 102) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b97_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 262) (movR64R64Effect (π.pc code 262) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64R64Effect (π.pc code 262) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b97_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 97)) (place___floatscan.pc code 262)
      [0x48, 0x89, 0xDF] (o_b97_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 263) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 262)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 262)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 263) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b97_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 263) (ForAllInputs (DataStorePre (π.pc code 263) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 263) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 263) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.nil)

theorem instr_b97_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 263)
      [0x89, 0x34, 0x24] (o_b97_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 264) := by
  have f1 := (spec_893424 (place___floatscan.pc code 263)).facts
  have r1 := (spec_893424 (place___floatscan.pc code 263)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 264) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b97 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 264) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 265)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 264) (ForAllInputs (DataPushPre (π.pc code 264))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 265)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 265⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 98, kept := #v[], arity := rfl, guard := some (Fin.last 60) }))))

theorem last_b97 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 264)
      [0xE8, 0x8B, 0x06, 0x00, 0x00] (t_b97 place___floatscan) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 264) (ForAllInputs (DataPushPre (place___floatscan.pc code 264))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 265))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 264) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 265)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x8B, 0x06, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 264) 0x68b (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 264) 0x68b (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 60) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b98_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 265) (movR32M32LowEffect (π.pc code 265) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 265) (ForAllInputs (DataLoadPre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 265) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 265) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b98_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 98)) (place___floatscan.pc code 265)
      [0x8B, 0x34, 0x24] (o_b98_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 266) := by
  have f0 := (spec_8B3424 (place___floatscan.pc code 265)).facts
  have r0 := (spec_8B3424 (place___floatscan.pc code 265)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 266) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b98 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 96, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b98 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 266)
      [0xEB, 0xEB] (t_b98 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xEB])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 266) 0xeb (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 266) 0xeb (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 96) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b99_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 267) (movR64R64Effect (π.pc code 267) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (movR64R64Effect (π.pc code 267) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b99_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 99)) (place___floatscan.pc code 267)
      [0x48, 0x89, 0xDF] (o_b99_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 268) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 267)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 267)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 268) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b99_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 268) (ForAllInputs (DataStorePre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 268) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 268) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.nil)

theorem instr_b99_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 268)
      [0x4C, 0x89, 0x0C, 0x24] (o_b99_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 269) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 268) (ForAllInputs (DataStorePre (place___floatscan.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___floatscan.pc code 268) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___floatscan.pc code 268) 9 (.sib 4 none 0 .none))
      [.gpr 9, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place___floatscan.pc code 268) 9 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x0C, 0x24]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___floatscan.pc code 268) 0x4c (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___floatscan.pc code 268) 0x4c (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 269) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b99 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 269) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 270)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 269) (ForAllInputs (DataPushPre (π.pc code 269))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 270)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 270⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 100, kept := #v[], arity := rfl, guard := some (Fin.last 60) }))))

theorem last_b99 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 269)
      [0xE8, 0x7A, 0x06, 0x00, 0x00] (t_b99 place___floatscan) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 269) (ForAllInputs (DataPushPre (place___floatscan.pc code 269))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 270))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 269) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 270)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x7A, 0x06, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 269) 0x67a (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 269) 0x67a (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 60) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b100 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 270) (movR64M64Effect (π.pc code 270) 9 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 270) (ForAllInputs (DataLoadPre (π.pc code 270) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 270) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 270) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 101, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b100 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 100)) (place___floatscan.pc code 270)
      [0x4C, 0x8B, 0x0C, 0x24] (t_b100 place___floatscan) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 270) (ForAllInputs (DataLoadPre (place___floatscan.pc code 270) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___floatscan.pc code 270) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___floatscan.pc code 270) 9 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 9, .rip] :=
    ((movR64M64Effect_footprint (place___floatscan.pc code 270) 9 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x0C, 0x24]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___floatscan.pc code 270) 0x4c (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___floatscan.pc code 270) 0x4c (by kernel_decide) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___floatscan.pc code 271)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b101_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 271) (subR64Imm8Effect (π.pc code 271) 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (subR64Imm8Effect (π.pc code 271) 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b101_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 101)) (place___floatscan.pc code 271)
      [0x49, 0x83, 0xE9, 0x01] (o_b101_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 272) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 271) (fun s => s.RIP = (place___floatscan.pc code 271)) (subR64Imm8Effect (place___floatscan.pc code 271) 9 0x1)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___floatscan.pc code 271) 9 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xE9, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___floatscan.pc code 271) 0x49 0xe9 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___floatscan.pc code 271) 0x49 0xe9 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 272) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b101 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 272) (movR32Imm32Effect (π.pc code 272) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 272) (fun s => s.RIP = (π.pc code 272)) (movR32Imm32Effect (π.pc code 272) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 102, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b101 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 272)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (t_b101 place___floatscan) := by
  have f1 := (spec_BE01000000 (place___floatscan.pc code 272)).facts
  have r1 := (spec_BE01000000 (place___floatscan.pc code 272)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___floatscan.pc code 273)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b102_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 273) (cmpR32Imm8Effect (π.pc code 273) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (cmpR32Imm8Effect (π.pc code 273) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b102_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 102)) (place___floatscan.pc code 273)
      [0x83, 0xF8, 0x30] (o_b102_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 274) := by
  have f0 := (spec_83F830 (place___floatscan.pc code 273)).facts
  have r0 := (spec_83F830 (place___floatscan.pc code 273)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 274) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b102 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 105, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 103, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b102 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 274)
      [0x75, 0x1A] (t_b102 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x1A])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 274) 5 0x1a))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 274) 5 0x1a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 105) (fall := place___floatscan.blockAddr code 103) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b103_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 275) (movR64M64Effect (π.pc code 275) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 275) (ForAllInputs (DataLoadPre (π.pc code 275) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 275) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 275) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b103_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 103)) (place___floatscan.pc code 275)
      [0x48, 0x8B, 0x43, 0x08] (o_b103_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 276) := by
  have f0 := (spec_488B4308 (place___floatscan.pc code 275)).facts
  have r0 := (spec_488B4308 (place___floatscan.pc code 275)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 276) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b103_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 276) (cmpR64M64Effect (π.pc code 276) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 276) (ForAllInputs (DataLoadPre (π.pc code 276) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 276) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 276) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b103_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 276)
      [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (o_b103_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 277) := by
  have f1 := (spec_483B83B8000000 (place___floatscan.pc code 276)).facts
  have r1 := (spec_483B83B8000000 (place___floatscan.pc code 276)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 277) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b103 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 99, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 104, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b103 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 277)
      [0x74, 0xD5] (t_b103 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xD5])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 277) 4 0xd5))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 277) 4 0xd5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 99) (fall := place___floatscan.blockAddr code 104) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b104_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 278) (leaR64Effect (π.pc code 278) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (leaR64Effect (π.pc code 278) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b104_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 104)) (place___floatscan.pc code 278)
      [0x48, 0x8D, 0x50, 0x01] (o_b104_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 279) := by
  have f0 := (spec_488D5001 (place___floatscan.pc code 278)).facts
  have r0 := (spec_488D5001 (place___floatscan.pc code 278)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 279) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b104_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 279) (ForAllInputs (DataStorePre (π.pc code 279) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 279) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 279) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b104_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 279)
      [0x48, 0x89, 0x53, 0x08] (o_b104_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 280) := by
  have f1 := (spec_48895308 (place___floatscan.pc code 279)).facts
  have r1 := (spec_48895308 (place___floatscan.pc code 279)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 280) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b104_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 280) (movzxR32M8Effect (π.pc code 280) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 280) (ForAllInputs (DataLoadPre (π.pc code 280) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 280) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 280) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b104_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 280)
      [0x0F, 0xB6, 0x00] (o_b104_2 place___floatscan)
      rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 281) := by
  have f2 := (spec_0FB600 (place___floatscan.pc code 280)).facts
  have r2 := (spec_0FB600 (place___floatscan.pc code 280)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 281) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b104 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 101, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)

theorem last_b104 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 281)
      [0xEB, 0xD8] (t_b104 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xD8])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 281) 0xd8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 281) 0xd8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 101) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b105_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 282) (fun s => s.RIP = (π.pc code 282)) (movR32Imm32Effect (π.pc code 282) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b105_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 105)) (place___floatscan.pc code 282)
      [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b105_0 place___floatscan)
      rmap%[] (place___floatscan.pc code 283) := by
  have f0 := (spec_41BA01000000 (place___floatscan.pc code 282)).facts
  have r0 := (spec_41BA01000000 (place___floatscan.pc code 282)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[]) (p' := place___floatscan.pc code 283) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b105 (_π : Placement) : Body LinuxUser.KernelData 56 :=
  .terminate (.br ⟨.local 93, RegMap.args [] 56⟩)

theorem last_b105 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[] (place___floatscan.pc code 283)
      [0xE9, 0x7A, 0xFF, 0xFF, 0xFF] (t_b105 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x7A, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 283) 0xffffff7a (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 283) 0xffffff7a (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 56) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 93) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b106_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 284) (cmpR32Imm8Effect (π.pc code 284) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 284) (fun s => s.RIP = (π.pc code 284)) (cmpR32Imm8Effect (π.pc code 284) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b106_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 106)) (place___floatscan.pc code 284)
      [0x83, 0xF8, 0x2E] (o_b106_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 285) := by
  have f0 := (spec_83F82E (place___floatscan.pc code 284)).facts
  have r0 := (spec_83F82E (place___floatscan.pc code 284)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 285) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b106 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 116, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 107, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)] 58⟩))

theorem last_b106 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 285)
      [0x74, 0x58] (t_b106 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x58])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 285) 4 0x58))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 285) 4 0x58))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 116) (fall := place___floatscan.blockAddr code 107) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b107_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 286) (subR32Imm8Effect (π.pc code 286) 3 7 0x57) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (subR32Imm8Effect (π.pc code 286) 3 7 0x57) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b107_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 107)) (place___floatscan.pc code 286)
      [0x83, 0xEF, 0x57] (o_b107_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15)] (place___floatscan.pc code 287) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 286) (fun s => s.RIP = (place___floatscan.pc code 286)) (subR32Imm8Effect (place___floatscan.pc code 286) 3 7 0x57)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place___floatscan.pc code 286) 3 7 0x57).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xEF, 0x57]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place___floatscan.pc code 286) 0xef 0x57 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place___floatscan.pc code 286) 0xef 0x57 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 287) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b107_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 61 :=
  .letOp (n := 57) (.out (π.pc code 287) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 287) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 59) (.out (π.pc code 287) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))))

theorem instr_b107_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15)] (place___floatscan.pc code 287)
      [0x83, 0xF8, 0x39] (o_b107_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15), (19, 57), (20, 58), (21, 59)] (place___floatscan.pc code 288) := by
  have f1 := (spec_83F839 (place___floatscan.pc code 287)).facts
  have r1 := (spec_83F839 (place___floatscan.pc code 287)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 59) f1 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15), (19, 57), (20, 58), (21, 59)]) (p' := place___floatscan.pc code 288) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b107 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 288) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 288) 3 2 7)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 2))) #v[2, 55, 57, 58, 59]
    (.letOp (n := 62) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 288) 3 2 7)) (Reg.operands [.gpr 2, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[2, 55, 57, 58, 59]
    (.terminate (.br ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15), (19, 57), (20, 58), (21, 59)] 63⟩)))

theorem last_b107 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15), (19, 57), (20, 58), (21, 59)] (place___floatscan.pc code 288)
      [0x0F, 0x4F, 0xD7] (t_b107 place___floatscan) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 288) (fun s => s.RIP = (place___floatscan.pc code 288)) (atFlags (condHolds 15) (cmovR32R32Effect (place___floatscan.pc code 288) 3 2 7))
      [.gpr 2, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF] [.reg 2, .rip] :=
    ((cmovR32R32Effect_footprint (place___floatscan.pc code 288) 3 2 7 15).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x4F, 0xD7]) f2
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step (place___floatscan.pc code 288) 15 0xd7 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact (place___floatscan.pc code 288) 15 0xd7 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15), (19, 57), (20, 58), (21, 59)]) (p' := (place___floatscan.pc code 289)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 63) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b108_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 289) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 289) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 289) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))))

theorem instr_b108_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 108)) (place___floatscan.pc code 289)
      [0x48, 0x83, 0xF9, 0x07] (o_b108_0 place___floatscan)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 290) := by
  have f0 := (spec_4883F907 (place___floatscan.pc code 289)).facts
  have r0 := (spec_4883F907 (place___floatscan.pc code 289)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place___floatscan.pc code 290) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b108 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 118, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 109, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b108 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 290)
      [0x7F, 0x5D] (t_b108 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x5D])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 290) 15 0x5d))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 290) 15 0x5d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 118) (fall := place___floatscan.blockAddr code 109) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b109_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 291) (shlR32Effect (π.pc code 291) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (shlR32Effect (π.pc code 291) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b109_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 109)) (place___floatscan.pc code 291)
      [0x41, 0xC1, 0xE7, 0x04] (o_b109_0 place___floatscan)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 55)] (place___floatscan.pc code 292) := by
  have f0 := (spec_41C1E704 (place___floatscan.pc code 291)).facts
  have r0 := (spec_41C1E704 (place___floatscan.pc code 291)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 55)]) (p' := place___floatscan.pc code 292) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b109 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 292) (leaR32Effect (π.pc code 292) 4 15 (.sib 2 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 2, .gpr 15] []) (.reg (.gpr 15))) #v[2, 55]
    (.letOp (n := 58) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (leaR32Effect (π.pc code 292) 4 15 (.sib 2 (some 15) 0 .none)) (Reg.operands [.gpr 2, .gpr 15] [])) #v[2, 55]
    (.terminate (.br ⟨.local 110, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 57)] 59⟩)))

theorem last_b109 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 55)] (place___floatscan.pc code 292)
      [0x46, 0x8D, 0x3C, 0x3A] (t_b109 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 292) (fun s => s.RIP = (place___floatscan.pc code 292)) (leaR32Effect (place___floatscan.pc code 292) 4 15 (.sib 2 (some 15) 0 .none))
      [.gpr 2, .gpr 15] [] [.reg 15, .rip] :=
    ((leaR32Effect_footprint (place___floatscan.pc code 292) 4 15 (.sib 2 (some 15) 0 .none)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x46, 0x8D, 0x3C, 0x3A]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___floatscan.pc code 292) 0x46 (by kernel_decide) 7 (.sib 2 (some 15) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___floatscan.pc code 292) 0x46 (by kernel_decide) 7 (.sib 2 (some 15) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 57)]) (p' := (place___floatscan.pc code 293)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b110_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 293) (addR64Imm8Effect (π.pc code 293) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (addR64Imm8Effect (π.pc code 293) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b110_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 110)) (place___floatscan.pc code 293)
      [0x48, 0x83, 0xC1, 0x01] (o_b110_0 place___floatscan)
      rmap%[(1, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 294) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 293) (fun s => s.RIP = (place___floatscan.pc code 293)) (addR64Imm8Effect (place___floatscan.pc code 293) 1 0x1)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___floatscan.pc code 293) 1 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC1, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___floatscan.pc code 293) 0x48 0xc1 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___floatscan.pc code 293) 0x48 0xc1 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 294) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b110 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR32Imm32Effect (π.pc code 294) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 111, RegMap.args [(1, 55), (3, 3), (4, 4), (10, 10), (15, 15)] 58⟩))

theorem last_b110 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 294)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (t_b110 place___floatscan) := by
  have f1 := (spec_BE01000000 (place___floatscan.pc code 294)).facts
  have r1 := (spec_BE01000000 (place___floatscan.pc code 294)).run cm blockCode
  exact InstrLast.ofInside (n := 57) (InstrLastInside.exec (n := 57) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := (place___floatscan.pc code 295)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b111_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 295) (movR64M64Effect (π.pc code 295) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 295) (ForAllInputs (DataLoadPre (π.pc code 295) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 295) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 295) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b111_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 111)) (place___floatscan.pc code 295)
      [0x48, 0x8B, 0x43, 0x08] (o_b111_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 296) := by
  have f0 := (spec_488B4308 (place___floatscan.pc code 295)).facts
  have r0 := (spec_488B4308 (place___floatscan.pc code 295)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 296) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b111_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 296) (cmpR64M64Effect (π.pc code 296) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 296) (ForAllInputs (DataLoadPre (π.pc code 296) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 296) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 296) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b111_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 296)
      [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (o_b111_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] (place___floatscan.pc code 297) := by
  have f1 := (spec_483B83B8000000 (place___floatscan.pc code 296)).facts
  have r1 := (spec_483B83B8000000 (place___floatscan.pc code 296)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)]) (p' := place___floatscan.pc code 297) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b111 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 123, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩ ⟨.local 112, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩))

theorem last_b111 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] (place___floatscan.pc code 297)
      [0x74, 0x7E] (t_b111 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x7E])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 297) 4 0x7e))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 297) 4 0x7e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 123) (fall := place___floatscan.blockAddr code 112) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b112_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 298) (leaR64Effect (π.pc code 298) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 298) (fun s => s.RIP = (π.pc code 298)) (leaR64Effect (π.pc code 298) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b112_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 112)) (place___floatscan.pc code 298)
      [0x48, 0x8D, 0x50, 0x01] (o_b112_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 299) := by
  have f0 := (spec_488D5001 (place___floatscan.pc code 298)).facts
  have r0 := (spec_488D5001 (place___floatscan.pc code 298)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 299) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b112_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 299) (ForAllInputs (DataStorePre (π.pc code 299) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 299) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 299) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b112_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 299)
      [0x48, 0x89, 0x53, 0x08] (o_b112_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 300) := by
  have f1 := (spec_48895308 (place___floatscan.pc code 299)).facts
  have r1 := (spec_48895308 (place___floatscan.pc code 299)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 300) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b112 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 300) (movzxR32M8Effect (π.pc code 300) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 300) (ForAllInputs (DataLoadPre (π.pc code 300) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 300) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 300) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 113, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] 60⟩)))

theorem last_b112 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 300)
      [0x0F, 0xB6, 0x00] (t_b112 place___floatscan) := by
  have f2 := (spec_0FB600 (place___floatscan.pc code 300)).facts
  have r2 := (spec_0FB600 (place___floatscan.pc code 300)).run cm blockCode
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := (place___floatscan.pc code 301)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b113_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 301) (leaR32Effect (π.pc code 301) 3 2 (.base 0 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (leaR32Effect (π.pc code 301) 3 2 (.base 0 (.d8 0xd0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b113_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 113)) (place___floatscan.pc code 301)
      [0x8D, 0x50, 0xD0] (o_b113_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 302) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 301) (fun s => s.RIP = (place___floatscan.pc code 301)) (leaR32Effect (place___floatscan.pc code 301) 3 2 (.base 0 (.d8 0xd0)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((leaR32Effect_footprint (place___floatscan.pc code 301) 3 2 (.base 0 (.d8 0xd0))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x50, 0xD0]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place___floatscan.pc code 301) 2 (.base 0 (.d8 0xd0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place___floatscan.pc code 301) 2 (.base 0 (.d8 0xd0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 302) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b113_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 302) (cmpR32Imm8Effect (π.pc code 302) 3 2 0x9) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 302) (cmpR32Imm8Effect (π.pc code 302) 3 2 0x9) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 302) (fun s => s.RIP = (π.pc code 302)) (cmpR32Imm8Effect (π.pc code 302) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil)))

theorem instr_b113_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place___floatscan.pc code 302)
      [0x83, 0xFA, 0x09] (o_b113_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)] (place___floatscan.pc code 303) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 302) (fun s => s.RIP = (place___floatscan.pc code 302)) (cmpR32Imm8Effect (place___floatscan.pc code 302) 3 2 0x9)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 302) 3 2 0x9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFA, 0x09]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___floatscan.pc code 302) 0xfa 0x9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___floatscan.pc code 302) 0xfa 0x9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)]) (p' := place___floatscan.pc code 303) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b113 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)] 61⟩ ⟨.local 114, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)] 61⟩))

theorem last_b113 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)] (place___floatscan.pc code 303)
      [0x76, 0xC9] (t_b113 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0xC9])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 303) 6 0xc9))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 303) 6 0xc9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 108) (fall := place___floatscan.blockAddr code 114) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b114_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 304) (movR32R32Effect (π.pc code 304) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (movR32R32Effect (π.pc code 304) 2 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b114_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 114)) (place___floatscan.pc code 304)
      [0x89, 0xC7] (o_b114_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15)] (place___floatscan.pc code 305) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 304) (fun s => s.RIP = (place___floatscan.pc code 304)) (movR32R32Effect (place___floatscan.pc code 304) 2 7 0)
      [.gpr 0] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 304) 2 7 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC7]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___floatscan.pc code 304) 0xc7 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___floatscan.pc code 304) 0xc7 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 305) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b114_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 305) (orR32Imm8Effect (π.pc code 305) 3 7 0x20) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (orR32Imm8Effect (π.pc code 305) 3 7 0x20) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil))

theorem instr_b114_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15)] (place___floatscan.pc code 305)
      [0x83, 0xCF, 0x20] (o_b114_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (15, 15)] (place___floatscan.pc code 306) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 305) (fun s => s.RIP = (place___floatscan.pc code 305)) (orR32Imm8Effect (place___floatscan.pc code 305) 3 7 0x20)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((orR32Imm8Effect_footprint (place___floatscan.pc code 305) 3 7 0x20).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xCF, 0x20]) f1
    (fun tsc pf => (StepEffectAt.of_model (or_r32_imm8_effect_step (place___floatscan.pc code 305) 0xcf 0x20 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_imm8_effect_exact (place___floatscan.pc code 305) 0xcf 0x20 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 306) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b114_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 306) (leaR32Effect (π.pc code 306) 4 11 (.base 7 (.d8 0x9f))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 7] []) (.reg (.gpr 11))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (leaR32Effect (π.pc code 306) 4 11 (.base 7 (.d8 0x9f))) (Reg.operands [.gpr 7] [])) #v[57]
    (.nil))

theorem instr_b114_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (15, 15)] (place___floatscan.pc code 306)
      [0x44, 0x8D, 0x5F, 0x9F] (o_b114_2 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15)] (place___floatscan.pc code 307) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 306) (fun s => s.RIP = (place___floatscan.pc code 306)) (leaR32Effect (place___floatscan.pc code 306) 4 11 (.base 7 (.d8 0x9f)))
      [.gpr 7] [] [.reg 11, .rip] :=
    ((leaR32Effect_footprint (place___floatscan.pc code 306) 4 11 (.base 7 (.d8 0x9f))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x5F, 0x9F]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___floatscan.pc code 306) 0x44 (by kernel_decide) 3 (.base 7 (.d8 0x9f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___floatscan.pc code 306) 0x44 (by kernel_decide) 3 (.base 7 (.d8 0x9f)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15)]) (p' := place___floatscan.pc code 307) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b114_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 307) (cmpR32Imm8Effect (π.pc code 307) 4 11 0x5) (EffectPart.reads (.flag .CF) [.gpr 11] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 307) (cmpR32Imm8Effect (π.pc code 307) 4 11 0x5) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (cmpR32Imm8Effect (π.pc code 307) 4 11 0x5) (Reg.operands [.gpr 11] [])) #v[59]
    (.nil)))

theorem instr_b114_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15)] (place___floatscan.pc code 307)
      [0x41, 0x83, 0xFB, 0x05] (o_b114_3 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)] (place___floatscan.pc code 308) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 307) (fun s => s.RIP = (place___floatscan.pc code 307)) (cmpR32Imm8Effect (place___floatscan.pc code 307) 4 11 0x5)
      [.gpr 11] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 307) 4 11 0x5).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFB, 0x05]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place___floatscan.pc code 307) 0x41 0xfb 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place___floatscan.pc code 307) 0x41 0xfb 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)]) (p' := place___floatscan.pc code 308) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b114 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)] 65⟩ ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)] 65⟩))

theorem last_b114 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)] (place___floatscan.pc code 308)
      [0x76, 0xAC] (t_b114 place___floatscan) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0xAC])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 308) 6 0xac))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 308) 6 0xac))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 106) (fall := place___floatscan.blockAddr code 115) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b115_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 309) (cmpR32Imm8Effect (π.pc code 309) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 309) (fun s => s.RIP = (π.pc code 309)) (cmpR32Imm8Effect (π.pc code 309) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b115_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 115)) (place___floatscan.pc code 309)
      [0x83, 0xF8, 0x2E] (o_b115_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 310) := by
  have f0 := (spec_83F82E (place___floatscan.pc code 309)).facts
  have r0 := (spec_83F82E (place___floatscan.pc code 309)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 310) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b115 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 125, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 116, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩))

theorem last_b115 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 310)
      [0x0F, 0x85, 0x94, 0x00, 0x00, 0x00] (t_b115 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x94, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 310) 5 0x94))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 310) 5 0x94))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 125) (fall := place___floatscan.blockAddr code 116) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b116_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 311) (testR32R32Effect (π.pc code 311) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (testR32R32Effect (π.pc code 311) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.nil))

theorem instr_b116_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 116)) (place___floatscan.pc code 311)
      [0x45, 0x85, 0xD2] (o_b116_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 312) := by
  have f0 := (spec_4585D2 (place___floatscan.pc code 311)).facts
  have r0 := (spec_4585D2 (place___floatscan.pc code 311)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 312) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b116 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 178, RegMap.args [(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 117, RegMap.args [(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩))

theorem last_b116 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 312)
      [0x0F, 0x85, 0x12, 0x03, 0x00, 0x00] (t_b116 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x12, 0x03, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 312) 5 0x312))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 312) 5 0x312))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 178) (fall := place___floatscan.blockAddr code 117) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b117_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (movR64R64Effect (π.pc code 313) 9 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil)

theorem instr_b117_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 117)) (place___floatscan.pc code 313)
      [0x49, 0x89, 0xC9] (o_b117_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (15, 15)] (place___floatscan.pc code 314) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 313) (fun s => s.RIP = (place___floatscan.pc code 313)) (movR64R64Effect (place___floatscan.pc code 313) 9 1)
      [.gpr 1] [] [.reg 9, .rip] :=
    ((movR64R64Effect_footprint (place___floatscan.pc code 313) 9 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC9]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___floatscan.pc code 313) 0x49 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___floatscan.pc code 313) 0x49 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (15, 15)]) (p' := place___floatscan.pc code 314) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b117_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 314) (movR32Imm32Effect (π.pc code 314) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (movR32Imm32Effect (π.pc code 314) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b117_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (15, 15)] (place___floatscan.pc code 314)
      [0x41, 0xBA, 0x01, 0x00, 0x00, 0x00] (o_b117_1 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (10, 56), (15, 15)] (place___floatscan.pc code 315) := by
  have f1 := (spec_41BA01000000 (place___floatscan.pc code 314)).facts
  have r1 := (spec_41BA01000000 (place___floatscan.pc code 314)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (10, 56), (15, 15)]) (p' := place___floatscan.pc code 315) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b117 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 111, RegMap.args [(1, 1), (3, 3), (4, 4), (10, 56), (15, 15)] 58⟩)

theorem last_b117 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (3, 3), (4, 4), (10, 56), (15, 15)] (place___floatscan.pc code 315)
      [0xEB, 0xB4] (t_b117 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xB4])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 315) 0xb4 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 315) 0xb4 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 111) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b118_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 316) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 316) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 316) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))))

theorem instr_b118_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 118)) (place___floatscan.pc code 316)
      [0x48, 0x83, 0xF9, 0x10] (o_b118_0 place___floatscan)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 317) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 316) (fun s => s.RIP = (place___floatscan.pc code 316)) (cmpR64Imm8Effect (place___floatscan.pc code 316) 1 0x10)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 316) 1 0x10).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF9, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 316) 0x48 0xf9 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 316) 0x48 0xf9 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place___floatscan.pc code 317) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b118 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 119, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b118 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 317)
      [0x7F, 0x16] (t_b118 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x16])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 317) 15 0x16))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 317) 15 0x16))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 120) (fall := place___floatscan.blockAddr code 119) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b119 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 318)

theorem last_b119 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 119)) (place___floatscan.pc code 318)
      [0xD9, 0xC9] (t_b119 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b120_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 319) (testR32R32Effect (π.pc code 319) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 319) (fun s => s.RIP = (π.pc code 319)) (testR32R32Effect (π.pc code 319) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.nil))

theorem instr_b120_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 120)) (place___floatscan.pc code 319)
      [0x85, 0xD2] (o_b120_0 place___floatscan)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 320) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 319) (fun s => s.RIP = (place___floatscan.pc code 319)) (testR32R32Effect (place___floatscan.pc code 319) 2 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place___floatscan.pc code 319) 2 2 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xD2]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place___floatscan.pc code 319) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place___floatscan.pc code 319) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 320) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.__floatscan
