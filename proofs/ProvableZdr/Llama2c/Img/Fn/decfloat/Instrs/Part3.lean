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

private theorem spec_89448C60 (p : BitVec 64) :
    EngineSpec p [0x89, 0x44, 0x8C, 0x60] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect p 0 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 0, .gpr 4, .gpr 1] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x8C, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4183C701 (p : BitVec 64) :
    EngineSpec p [0x41, 0x83, 0xC7, 0x01] (fun s => s.RIP = p) (addR32Imm8Effect p 4 15 0x1)
      [.gpr 15] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC7, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step p 0x41 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact p 0x41 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 4 15 0x1).facts pre_rip)

private theorem spec_B808000000 (p : BitVec 64) :
    EngineSpec p [0xB8, 0x08, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 0 0x8)
      [] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x08, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xb8 (by kernel_decide) 0x8) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xb8 (by kernel_decide) 0x8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 0 0x8).facts pre_rip)

private theorem spec_4585C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xC9] (fun s => s.RIP = p) (testR32R32Effect p 3 9 9)
      [.gpr 9, .gpr 9] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 9 9).facts pre_rip)

private theorem spec_4129C4 (p : BitVec 64) :
    EngineSpec p [0x41, 0x29, 0xC4] (fun s => s.RIP = p) (subR32R32Effect p 3 12 0)
      [.gpr 12, .gpr 0] [] [.reg 12, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x29, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step p 0x41 0xc4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact p 0x41 0xc4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR32R32Effect_footprint p 3 12 0).facts pre_rip)

private theorem spec_4585D2 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xD2] (fun s => s.RIP = p) (testR32R32Effect p 3 10 10)
      [.gpr 10, .gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 10 10).facts pre_rip)

private theorem spec_4531C0 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 3 8 8)
      [] [] [.reg 8, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 8).facts pre_rip)

private theorem spec_4531FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xFF] (fun s => s.RIP = p) (xorR32R32Effect p 3 15 15)
      [] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 15).facts pre_rip)

private theorem spec_4531C9 (p : BitVec 64) :
    EngineSpec p [0x45, 0x31, 0xC9] (fun s => s.RIP = p) (xorR32R32Effect p 3 9 9)
      [] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact p 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 3 9).facts pre_rip)

private theorem spec_4898 (p : BitVec 64) :
    EngineSpec p [0x48, 0x98] (fun s => s.RIP = p) (cdqeEffect p 2)
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step p 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact p 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqeEffect_footprint p 2).facts pre_rip)

private theorem spec_4C89E7 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xE7] (fun s => s.RIP = p) (movR64R64Effect p 7 12)
      [.gpr 12] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xE7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 12).facts pre_rip)

private theorem spec_44890424 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x04, 0x24] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32Effect p 8 (.sib 4 none 0 .none))
      [.gpr 8, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x04, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 8 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_448B0424 (p : BitVec 64) :
    EngineSpec p [0x44, 0x8B, 0x04, 0x24] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32Effect p 8 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x04, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data p 0x44 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data p 0x44 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32Effect_footprint p 8 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_85C0 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC0] (fun s => s.RIP = p) (testR32R32Effect p 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 0 0).facts pre_rip)

private theorem spec_31F6 (p : BitVec 64) :
    EngineSpec p [0x31, 0xF6] (fun s => s.RIP = p) (xorR32R32Effect p 2 6 6)
      [] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 6).facts pre_rip)

noncomputable def o_b48_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (EffectPart.reads (.flag .SF) [.gpr 5] []) (.flag .SF)) #v[5]
    (.letOp (n := 57) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (EffectPart.reads (.flag .OF) [.gpr 5] []) (.flag .OF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))))

theorem instr_b48_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 48)) (place_decfloat.pc code 160)
      [0x83, 0xFD, 0x08] (o_b48_0 place_decfloat)
      rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 161) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 160) (fun s => s.RIP = (place_decfloat.pc code 160)) (cmpR32Imm8Effect (place_decfloat.pc code 160) 3 5 0x8)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 160) 3 5 0x8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFD, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 160) 0xfd 0x8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 160) 0xfd 0x8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 161) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b48 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 57, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 49, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b48 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 161)
      [0x7F, 0x50] (t_b48 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x50])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 161) 15 0x50))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 161) 15 0x50))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 57) (fall := place_decfloat.blockAddr code 49) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b49_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 162) (movsxdR64R32Effect (π.pc code 162) 3 1 15) (EffectPart.reads (.reg (.gpr 1)) [.gpr 15] []) (.reg (.gpr 1))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (movsxdR64R32Effect (π.pc code 162) 3 1 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b49_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 49)) (place_decfloat.pc code 162)
      [0x49, 0x63, 0xCF] (o_b49_0 place_decfloat)
      rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] (place_decfloat.pc code 163) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 162) (fun s => s.RIP = (place_decfloat.pc code 162)) (movsxdR64R32Effect (place_decfloat.pc code 162) 3 1 15)
      [.gpr 15] [] [.reg 1, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 162) 3 1 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x63, 0xCF]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 162) 0x49 (by kernel_decide) 0xcf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 162) 0x49 (by kernel_decide) 0xcf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)]) (p' := place_decfloat.pc code 163) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b49_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 163) (movR32M32LowEffect (π.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 1] []) (.reg (.gpr 0))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 163) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 1] [])) #v[4, 55]
    (.nil))

theorem instr_b49_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] (place_decfloat.pc code 163)
      [0x8B, 0x44, 0x8C, 0x60] (o_b49_1 place_decfloat)
      rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] (place_decfloat.pc code 164) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 163) (ForAllInputs (DataLoadPre (place_decfloat.pc code 163) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((place_decfloat.pc code 163) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 4, .gpr 1] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x44, 0x8C, 0x60]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)]) (p' := place_decfloat.pc code 164) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b49 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 59) ⟨.local 80, RegMap.args [(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] 60⟩ ⟨.local 50, RegMap.args [(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] 60⟩))

theorem last_b49 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] (place_decfloat.pc code 164)
      [0x0F, 0x84, 0x98, 0x01, 0x00, 0x00] (t_b49 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x98, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 164) 4 0x198))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 164) 4 0x198))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 80) (fall := place_decfloat.blockAddr code 50) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b50_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 165) (cmpR32Imm8Effect (π.pc code 165) 3 5 0x7) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (cmpR32Imm8Effect (π.pc code 165) 3 5 0x7) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b50_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 50)) (place_decfloat.pc code 165)
      [0x83, 0xFD, 0x07] (o_b50_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 166) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 165) (fun s => s.RIP = (place_decfloat.pc code 165)) (cmpR32Imm8Effect (place_decfloat.pc code 165) 3 5 0x7)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 165) 3 5 0x7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFD, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 165) 0xfd 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 165) 0xfd 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 166) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b50 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 81, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))

theorem last_b50 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 166)
      [0x0F, 0x84, 0x9D, 0x01, 0x00, 0x00] (t_b50 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x9D, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 166) 4 0x19d))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 166) 4 0x19d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 81) (fall := place_decfloat.blockAddr code 51) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b51_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 167) (cmpR32Imm8Effect (π.pc code 167) 3 5 0x6) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (cmpR32Imm8Effect (π.pc code 167) 3 5 0x6) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b51_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 51)) (place_decfloat.pc code 167)
      [0x83, 0xFD, 0x06] (o_b51_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 168) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 167) (fun s => s.RIP = (place_decfloat.pc code 167)) (cmpR32Imm8Effect (place_decfloat.pc code 167) 3 5 0x6)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 167) 3 5 0x6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFD, 0x06]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 167) 0xfd 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 167) 0xfd 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 168) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b51 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 82, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 52, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))

theorem last_b51 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 168)
      [0x0F, 0x84, 0xA0, 0x01, 0x00, 0x00] (t_b51 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xA0, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 168) 4 0x1a0))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 168) 4 0x1a0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 82) (fall := place_decfloat.blockAddr code 52) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b52_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 169) (cmpR32Imm8Effect (π.pc code 169) 3 5 0x5) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (cmpR32Imm8Effect (π.pc code 169) 3 5 0x5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b52_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 52)) (place_decfloat.pc code 169)
      [0x83, 0xFD, 0x05] (o_b52_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 170) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 169) (fun s => s.RIP = (place_decfloat.pc code 169)) (cmpR32Imm8Effect (place_decfloat.pc code 169) 3 5 0x5)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 169) 3 5 0x5).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFD, 0x05]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 169) 0xfd 0x5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 169) 0xfd 0x5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 170) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b52 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 83, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 53, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))

theorem last_b52 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 170)
      [0x0F, 0x84, 0xA6, 0x01, 0x00, 0x00] (t_b52 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xA6, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 170) 4 0x1a6))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 170) 4 0x1a6))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 83) (fall := place_decfloat.blockAddr code 53) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b53_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 171) (cmpR32Imm8Effect (π.pc code 171) 3 5 0x4) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (cmpR32Imm8Effect (π.pc code 171) 3 5 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b53_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 53)) (place_decfloat.pc code 171)
      [0x83, 0xFD, 0x04] (o_b53_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 172) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 171) (fun s => s.RIP = (place_decfloat.pc code 171)) (cmpR32Imm8Effect (place_decfloat.pc code 171) 3 5 0x4)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 171) 3 5 0x4).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFD, 0x04]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 171) 0xfd 0x4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 171) 0xfd 0x4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 172) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b53 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 84, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))

theorem last_b53 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 172)
      [0x0F, 0x84, 0xAC, 0x01, 0x00, 0x00] (t_b53 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xAC, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 172) 4 0x1ac))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 172) 4 0x1ac))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 84) (fall := place_decfloat.blockAddr code 54) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b54_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 173) (leaR32Effect (π.pc code 173) 3 6 (.base 5 (.d8 0x6))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (leaR32Effect (π.pc code 173) 3 6 (.base 5 (.d8 0x6))) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b54_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 54)) (place_decfloat.pc code 173)
      [0x8D, 0x75, 0x06] (o_b54_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15)] (place_decfloat.pc code 174) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 173) (fun s => s.RIP = (place_decfloat.pc code 173)) (leaR32Effect (place_decfloat.pc code 173) 3 6 (.base 5 (.d8 0x6)))
      [.gpr 5] [] [.reg 6, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 173) 3 6 (.base 5 (.d8 0x6))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x75, 0x06]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 173) 6 (.base 5 (.d8 0x6)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 173) 6 (.base 5 (.d8 0x6)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 174) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b54_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 174) (cmpR32Imm8Effect (π.pc code 174) 3 5 0x3) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (cmpR32Imm8Effect (π.pc code 174) 3 5 0x3) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b54_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15)] (place_decfloat.pc code 174)
      [0x83, 0xFD, 0x03] (o_b54_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)] (place_decfloat.pc code 175) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 174) (fun s => s.RIP = (place_decfloat.pc code 174)) (cmpR32Imm8Effect (place_decfloat.pc code 174) 3 5 0x3)
      [.gpr 5] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 174) 3 5 0x3).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFD, 0x03]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 174) 0xfd 0x3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 174) 0xfd 0x3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)]) (p' := place_decfloat.pc code 175) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b54 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 85, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)] 60⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)] 60⟩))

theorem last_b54 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)] (place_decfloat.pc code 175)
      [0x0F, 0x84, 0xAF, 0x01, 0x00, 0x00] (t_b54 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xAF, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 175) 4 0x1af))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 175) 4 0x1af))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 85) (fall := place_decfloat.blockAddr code 55) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b55_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 176) (cmpR32Imm8Effect (π.pc code 176) 3 6 0x7) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (cmpR32Imm8Effect (π.pc code 176) 3 6 0x7) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b55_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 55)) (place_decfloat.pc code 176)
      [0x83, 0xFE, 0x07] (o_b55_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 177) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 176) (fun s => s.RIP = (place_decfloat.pc code 176)) (cmpR32Imm8Effect (place_decfloat.pc code 176) 3 6 0x7)
      [.gpr 6] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 176) 3 6 0x7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFE, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 176) 0xfe 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 176) 0xfe 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 177) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b55 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 86, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 56, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)] 58⟩))

theorem last_b55 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)] (place_decfloat.pc code 177)
      [0x0F, 0x85, 0xB5, 0x01, 0x00, 0x00] (t_b55 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0xB5, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 177) 5 0x1b5))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 177) 5 0x1b5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 86) (fall := place_decfloat.blockAddr code 56) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b56_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 178) (imulR32R32Imm32Effect (π.pc code 178) 6 0 0 0x5f5e100) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (imulR32R32Imm32Effect (π.pc code 178) 6 0 0 0x5f5e100) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b56_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 56)) (place_decfloat.pc code 178)
      [0x69, 0xC0, 0x00, 0xE1, 0xF5, 0x05] (o_b56_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 179) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 178) (fun s => s.RIP = (place_decfloat.pc code 178)) (imulR32R32Imm32Effect (place_decfloat.pc code 178) 6 0 0 0x5f5e100)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm32Effect_footprint (place_decfloat.pc code 178) 6 0 0 0x5f5e100).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x69, 0xC0, 0x00, 0xE1, 0xF5, 0x05]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm32_effect_step (place_decfloat.pc code 178) 0xc0 (by kernel_decide) 0x5f5e100) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm32_effect_exact (place_decfloat.pc code 178) 0xc0 (by kernel_decide) 0x5f5e100) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 179) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b56 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.exec (π.pc code 179) (ForAllInputs (DataStorePre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 179) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 179) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))

theorem last_b56 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 179)
      [0x89, 0x44, 0x8C, 0x60] (t_b56 place_decfloat) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 179)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 179)).run cm blockCode
  exact InstrLast.ofInside (n := 57) (InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := (place_decfloat.pc code 180)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide)))

noncomputable def t_b57 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 180) (addR32Imm8Effect (π.pc code 180) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (addR32Imm8Effect (π.pc code 180) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 58, RegMap.args [(3, 3), (4, 4), (8, 8), (15, 55)] 57⟩)))

theorem last_b57 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 57)) (place_decfloat.pc code 180)
      [0x41, 0x83, 0xC7, 0x01] (t_b57 place_decfloat) := by
  have f0 := (spec_4183C701 (place_decfloat.pc code 180)).facts
  have r0 := (spec_4183C701 (place_decfloat.pc code 180)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (8, 8), (15, 55)]) (p' := (place_decfloat.pc code 181)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b58_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 181) (movR32Imm32Effect (π.pc code 181) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movR32Imm32Effect (π.pc code 181) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b58_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 58)) (place_decfloat.pc code 181)
      [0xB8, 0x08, 0x00, 0x00, 0x00] (o_b58_0 place_decfloat)
      rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 182) := by
  have f0 := (spec_B808000000 (place_decfloat.pc code 181)).facts
  have r0 := (spec_B808000000 (place_decfloat.pc code 181)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 182) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b58_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 182) (movR32R32Effect (π.pc code 182) 3 10 3) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3] []) (.reg (.gpr 10))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movR32R32Effect (π.pc code 182) 3 10 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b58_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 182)
      [0x41, 0x89, 0xDA] (o_b58_1 place_decfloat)
      rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15)] (place_decfloat.pc code 183) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 182) (fun s => s.RIP = (place_decfloat.pc code 182)) (movR32R32Effect (place_decfloat.pc code 182) 3 10 3)
      [.gpr 3] [] [.reg 10, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 182) 3 10 3).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xDA]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 182) 0x41 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 182) 0x41 0xda (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15)]) (p' := place_decfloat.pc code 183) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b58_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 63 :=
  .letOp (n := 59) (.out (π.pc code 183) (cmpR32R32Effect (π.pc code 183) 2 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 55]
    (.letOp (n := 60) (.out (π.pc code 183) (cmpR32R32Effect (π.pc code 183) 2 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 55]
    (.letOp (n := 61) (.out (π.pc code 183) (cmpR32R32Effect (π.pc code 183) 2 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 55]
    (.letOp (n := 62) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (cmpR32R32Effect (π.pc code 183) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 55]
    (.nil))))

theorem instr_b58_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15)] (place_decfloat.pc code 183)
      [0x39, 0xC3] (o_b58_2 place_decfloat)
      rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 59), (20, 60), (21, 61)] (place_decfloat.pc code 184) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 183) (fun s => s.RIP = (place_decfloat.pc code 183)) (cmpR32R32Effect (place_decfloat.pc code 183) 2 3 0)
      [.gpr 3, .gpr 0] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 183) 2 3 0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xC3]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place_decfloat.pc code 183) 0xc3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place_decfloat.pc code 183) 0xc3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 61) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 59), (20, 60), (21, 61)]) (p' := place_decfloat.pc code 184) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b58_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 184) (atFlags (condHolds 14) (cmovR32R32Effect (π.pc code 184) 3 0 3)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 0))) #v[55, 3, 59, 60, 61]
    (.letOp (n := 64) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (atFlags (condHolds 14) (cmovR32R32Effect (π.pc code 184) 3 0 3)) (Reg.operands [.gpr 0, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[55, 3, 59, 60, 61]
    (.nil))

theorem instr_b58_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 59), (20, 60), (21, 61)] (place_decfloat.pc code 184)
      [0x0F, 0x4E, 0xC3] (o_b58_3 place_decfloat)
      rmap%[(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 59), (20, 60), (21, 61)] (place_decfloat.pc code 185) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 184) (fun s => s.RIP = (place_decfloat.pc code 184)) (atFlags (condHolds 14) (cmovR32R32Effect (place_decfloat.pc code 184) 3 0 3))
      [.gpr 0, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF] [.reg 0, .rip] :=
    ((cmovR32R32Effect_footprint (place_decfloat.pc code 184) 3 0 3 14).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x4E, 0xC3]) f3
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step (place_decfloat.pc code 184) 14 0xc3 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact (place_decfloat.pc code 184) 14 0xc3 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 59), (20, 60), (21, 61)]) (p' := place_decfloat.pc code 185) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b58_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 69 :=
  .letOp (n := 65) (.out (π.pc code 185) (cmpR32R32Effect (π.pc code 185) 3 8 0) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 0] []) (.flag .ZF)) #v[8, 63]
    (.letOp (n := 66) (.out (π.pc code 185) (cmpR32R32Effect (π.pc code 185) 3 8 0) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 0] []) (.flag .SF)) #v[8, 63]
    (.letOp (n := 67) (.out (π.pc code 185) (cmpR32R32Effect (π.pc code 185) 3 8 0) (EffectPart.reads (.flag .OF) [.gpr 8, .gpr 0] []) (.flag .OF)) #v[8, 63]
    (.letOp (n := 68) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (cmpR32R32Effect (π.pc code 185) 3 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 63]
    (.nil))))

theorem instr_b58_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 59), (20, 60), (21, 61)] (place_decfloat.pc code 185)
      [0x41, 0x39, 0xC0] (o_b58_4 place_decfloat)
      rmap%[(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)] (place_decfloat.pc code 186) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 185) (fun s => s.RIP = (place_decfloat.pc code 185)) (cmpR32R32Effect (place_decfloat.pc code 185) 3 8 0)
      [.gpr 8, .gpr 0] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 185) 3 8 0).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x39, 0xC0]) f4
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 185) 0x41 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 185) 0x41 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f4 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 67) f4 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)]) (p' := place_decfloat.pc code 186) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b58 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.pure (condOp 15)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 60, RegMap.args [(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩ ⟨.local 59, RegMap.args [(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩))

theorem last_b58 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)] (place_decfloat.pc code 186)
      [0x7F, 0x09] (t_b58 place_decfloat) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x09])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 186) 15 0x9))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 186) 15 0x9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 69) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 60) (fall := place_decfloat.blockAddr code 59) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b59_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 187) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 187) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 57) (.out (π.pc code 187) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (EffectPart.reads (.flag .OF) [.gpr 3] []) (.flag .OF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))))

theorem instr_b59_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 59)) (place_decfloat.pc code 187)
      [0x83, 0xFB, 0x11] (o_b59_0 place_decfloat)
      rmap%[(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 188) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 187) (fun s => s.RIP = (place_decfloat.pc code 187)) (cmpR32Imm8Effect (place_decfloat.pc code 187) 3 3 0x11)
      [.gpr 3] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 187) 3 3 0x11).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFB, 0x11]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 187) 0xfb 0x11 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 187) 0xfb 0x11 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 188) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b59 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 87, RegMap.args [(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 60, RegMap.args [(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b59 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 188)
      [0x0F, 0x8E, 0x9B, 0x01, 0x00, 0x00] (t_b59 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x9B, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 188) 14 0x19b))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 188) 14 0x19b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 87) (fall := place_decfloat.blockAddr code 60) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b60_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 189) (movsxdR64R32Effect (π.pc code 189) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (movsxdR64R32Effect (π.pc code 189) 3 15 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b60_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 60)) (place_decfloat.pc code 189)
      [0x4D, 0x63, 0xFF] (o_b60_0 place_decfloat)
      rmap%[(4, 4), (10, 10), (15, 55)] (place_decfloat.pc code 190) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 189) (fun s => s.RIP = (place_decfloat.pc code 189)) (movsxdR64R32Effect (place_decfloat.pc code 189) 3 15 15)
      [.gpr 15] [] [.reg 15, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 189) 3 15 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 189) 0x4d (by kernel_decide) 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 189) 0x4d (by kernel_decide) 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (10, 10), (15, 55)]) (p' := place_decfloat.pc code 190) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b60_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 190) (leaR64Effect (π.pc code 190) 7 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR64Effect (π.pc code 190) 7 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b60_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (10, 10), (15, 55)] (place_decfloat.pc code 190)
      [0x48, 0x8D, 0x7C, 0x24, 0x60] (o_b60_1 place_decfloat)
      rmap%[(4, 4), (7, 57), (10, 10), (15, 55)] (place_decfloat.pc code 191) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 190) (fun s => s.RIP = (place_decfloat.pc code 190)) (leaR64Effect (place_decfloat.pc code 190) 7 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 4] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place_decfloat.pc code 190) 7 (.sib 4 none 0 (.d8 0x60))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x7C, 0x24, 0x60]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_decfloat.pc code 190) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_decfloat.pc code 190) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (7, 57), (10, 10), (15, 55)]) (p' := place_decfloat.pc code 191) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b60 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (fun _ => nopEffect (π.pc code 191) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 61, RegMap.args [(4, 4), (7, 57), (10, 10), (15, 55)] 60⟩))

theorem last_b60 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (7, 57), (10, 10), (15, 55)] (place_decfloat.pc code 191)
      [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00] (t_b60 place_decfloat) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 191) (fun s => s.RIP = (place_decfloat.pc code 191)) (fun _ => nopEffect (place_decfloat.pc code 191) 6)
      [] [] [.rip] :=
    ((nopEffect_footprint (place_decfloat.pc code 191) 6).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place_decfloat.pc code 191) [0x66] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place_decfloat.pc code 191) [0x66] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 59) (InstrLastInside.exec (n := 59) (ρ' := rmap%[(4, 4), (7, 57), (10, 10), (15, 55)]) (p' := (place_decfloat.pc code 192)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b61_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 192) (movR64R64Effect (π.pc code 192) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (movR64R64Effect (π.pc code 192) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b61_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 61)) (place_decfloat.pc code 192)
      [0x4C, 0x89, 0xFE] (o_b61_0 place_decfloat)
      rmap%[(4, 4), (6, 55), (7, 7), (10, 10), (15, 15)] (place_decfloat.pc code 193) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 192) (fun s => s.RIP = (place_decfloat.pc code 192)) (movR64R64Effect (place_decfloat.pc code 192) 6 15)
      [.gpr 15] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place_decfloat.pc code 192) 6 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xFE]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_decfloat.pc code 192) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_decfloat.pc code 192) 0x4c 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 55), (7, 7), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 193) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 193) (leaR64Effect (π.pc code 193) 15 (.base 15 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (leaR64Effect (π.pc code 193) 15 (.base 15 (.d8 0xff))) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b61_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (6, 55), (7, 7), (10, 10), (15, 15)] (place_decfloat.pc code 193)
      [0x4D, 0x8D, 0x7F, 0xFF] (o_b61_1 place_decfloat)
      rmap%[(4, 4), (6, 55), (7, 7), (10, 10), (15, 57)] (place_decfloat.pc code 194) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 193) (fun s => s.RIP = (place_decfloat.pc code 193)) (leaR64Effect (place_decfloat.pc code 193) 15 (.base 15 (.d8 0xff)))
      [.gpr 15] [] [.reg 15, .rip] :=
    ((leaR64Effect_footprint (place_decfloat.pc code 193) 15 (.base 15 (.d8 0xff))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x8D, 0x7F, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_decfloat.pc code 193) 0x4d (by kernel_decide) 7 (.base 15 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_decfloat.pc code 193) 0x4d (by kernel_decide) 7 (.base 15 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(4, 4), (6, 55), (7, 7), (10, 10), (15, 57)]) (p' := place_decfloat.pc code 194) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 194) (movR32M32Effect (π.pc code 194) 9 (.sib 7 (some 6) 2 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7, .gpr 6] []) (.reg (.gpr 9))) #v[7, 55]
    (.letOp (n := 60) (.exec (π.pc code 194) (ForAllInputs (DataLoadPre (π.pc code 194) (fun s => AddrMode.addr (.sib 7 (some 6) 2 (.d8 0xfc)) s ((π.pc code 194) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 194) 9 (.sib 7 (some 6) 2 (.d8 0xfc))) (Reg.operands [.gpr 7, .gpr 6] [])) #v[7, 55]
    (.nil))

theorem instr_b61_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(4, 4), (6, 55), (7, 7), (10, 10), (15, 57)] (place_decfloat.pc code 194)
      [0x44, 0x8B, 0x4C, 0xB7, 0xFC] (o_b61_2 place_decfloat)
      rmap%[(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57)] (place_decfloat.pc code 195) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 194) (ForAllInputs (DataLoadPre (place_decfloat.pc code 194) (fun s => AddrMode.addr (.sib 7 (some 6) 2 (.d8 0xfc)) s ((place_decfloat.pc code 194) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_decfloat.pc code 194) 9 (.sib 7 (some 6) 2 (.d8 0xfc)))
      [.gpr 7, .gpr 6] [] [.reg 9, .rip] :=
    ((movR32M32Effect_footprint (place_decfloat.pc code 194) 9 (.sib 7 (some 6) 2 (.d8 0xfc))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x4C, 0xB7, 0xFC]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_decfloat.pc code 194) 0x44 (by kernel_decide) 1 (.sib 7 (some 6) 2 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_decfloat.pc code 194) 0x44 (by kernel_decide) 1 (.sib 7 (some 6) 2 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57)]) (p' := place_decfloat.pc code 195) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b61_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 195) (testR32R32Effect (π.pc code 195) 3 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (testR32R32Effect (π.pc code 195) 3 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[59, 59]
    (.nil))

theorem instr_b61_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57)] (place_decfloat.pc code 195)
      [0x45, 0x85, 0xC9] (o_b61_3 place_decfloat)
      rmap%[(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)] (place_decfloat.pc code 196) := by
  have f3 := (spec_4585C9 (place_decfloat.pc code 195)).facts
  have r3 := (spec_4585C9 (place_decfloat.pc code 195)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)]) (p' := place_decfloat.pc code 196) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b61 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 61, RegMap.args [(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)] 64⟩ ⟨.local 62, RegMap.args [(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)] 64⟩))

theorem last_b61 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)] (place_decfloat.pc code 196)
      [0x74, 0xEF] (t_b61 place_decfloat) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xEF])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 196) 4 0xef))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 196) 4 0xef))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 61) (fall := place_decfloat.blockAddr code 62) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b62_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 197) (movsxdR64R32Effect (π.pc code 197) 3 12 10) (EffectPart.reads (.reg (.gpr 12)) [.gpr 10] []) (.reg (.gpr 12))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (movsxdR64R32Effect (π.pc code 197) 3 12 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b62_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 62)) (place_decfloat.pc code 197)
      [0x4D, 0x63, 0xE2] (o_b62_0 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (10, 10), (12, 55)] (place_decfloat.pc code 198) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 197) (fun s => s.RIP = (place_decfloat.pc code 197)) (movsxdR64R32Effect (place_decfloat.pc code 197) 3 12 10)
      [.gpr 10] [] [.reg 12, .rip] :=
    ((movsxdR64R32Effect_footprint (place_decfloat.pc code 197) 3 12 10).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xE2]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_decfloat.pc code 197) 0x4d (by kernel_decide) 0xe2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_decfloat.pc code 197) 0x4d (by kernel_decide) 0xe2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (10, 10), (12, 55)]) (p' := place_decfloat.pc code 198) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 198) (movR32R32Effect (π.pc code 198) 3 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (movR32R32Effect (π.pc code 198) 3 0 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b62_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (6, 6), (7, 7), (10, 10), (12, 55)] (place_decfloat.pc code 198)
      [0x44, 0x89, 0xD0] (o_b62_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 55)] (place_decfloat.pc code 199) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 198) (fun s => s.RIP = (place_decfloat.pc code 198)) (movR32R32Effect (place_decfloat.pc code 198) 3 0 10)
      [.gpr 10] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 198) 3 0 10).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xD0]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 198) 0x44 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 198) 0x44 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 55)]) (p' := place_decfloat.pc code 199) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 199) (movR32R32Effect (π.pc code 199) 3 13 6) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32R32Effect (π.pc code 199) 3 13 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b62_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 55)] (place_decfloat.pc code 199)
      [0x41, 0x89, 0xF5] (o_b62_2 place_decfloat)
      rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 55), (13, 59)] (place_decfloat.pc code 200) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 199) (fun s => s.RIP = (place_decfloat.pc code 199)) (movR32R32Effect (place_decfloat.pc code 199) 3 13 6)
      [.gpr 6] [] [.reg 13, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 199) 3 13 6).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xF5]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 199) 0x41 0xf5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 199) 0x41 0xf5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 55), (13, 59)]) (p' := place_decfloat.pc code 200) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 200) (imulR64R64Imm32Effect (π.pc code 200) 7 12 12 0x38e38e39) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (imulR64R64Imm32Effect (π.pc code 200) 7 12 12 0x38e38e39) (Reg.operands [.gpr 12] [])) #v[55]
    (.nil))

theorem instr_b62_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 55), (13, 59)] (place_decfloat.pc code 200)
      [0x4D, 0x69, 0xE4, 0x39, 0x8E, 0xE3, 0x38] (o_b62_3 place_decfloat)
      rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 59)] (place_decfloat.pc code 201) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 200) (fun s => s.RIP = (place_decfloat.pc code 200)) (imulR64R64Imm32Effect (place_decfloat.pc code 200) 7 12 12 0x38e38e39)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((imulR64R64Imm32Effect_footprint (place_decfloat.pc code 200) 7 12 12 0x38e38e39).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x69, 0xE4, 0x39, 0x8E, 0xE3, 0x38]) f3
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_imm32_effect_step (place_decfloat.pc code 200) 0x4d (by kernel_decide) 0xe4 (by kernel_decide) 0x38e38e39) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_imm32_effect_exact (place_decfloat.pc code 200) 0x4d (by kernel_decide) 0xe4 (by kernel_decide) 0x38e38e39) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 59)]) (p' := place_decfloat.pc code 201) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 201) (sarR32Effect (π.pc code 201) 3 0 31) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (sarR32Effect (π.pc code 201) 3 0 31) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b62_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 59)] (place_decfloat.pc code 201)
      [0xC1, 0xF8, 0x1F] (o_b62_4 place_decfloat)
      rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 59)] (place_decfloat.pc code 202) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 201) (fun s => s.RIP = (place_decfloat.pc code 201)) (sarR32Effect (place_decfloat.pc code 201) 3 0 31)
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 0, .flags, .rip] :=
    ((sarR32Effect_footprint (place_decfloat.pc code 201) 3 0 31).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xF8, 0x1F]) f4
    (fun tsc pf => (StepEffectAt.of_model (sar_r32_imm8_effect_step (place_decfloat.pc code 201) 0xf8 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r32_imm8_effect_exact (place_decfloat.pc code 201) 0xf8 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 59)]) (p' := place_decfloat.pc code 202) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 202) (sarR64Effect (π.pc code 202) 4 12 33) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (sarR64Effect (π.pc code 202) 4 12 33) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.nil))

theorem instr_b62_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 59)] (place_decfloat.pc code 202)
      [0x49, 0xC1, 0xFC, 0x21] (o_b62_5 place_decfloat)
      rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 65), (13, 59)] (place_decfloat.pc code 203) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 202) (fun s => s.RIP = (place_decfloat.pc code 202)) (sarR64Effect (place_decfloat.pc code 202) 4 12 33)
      [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 12, .flags, .rip] :=
    ((sarR64Effect_footprint (place_decfloat.pc code 202) 4 12 33).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xC1, 0xFC, 0x21]) f5
    (fun tsc pf => (StepEffectAt.of_model (sar_r64_imm8_effect_step (place_decfloat.pc code 202) 0x49 0xfc 0x21 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r64_imm8_effect_exact (place_decfloat.pc code 202) 0x49 0xfc 0x21 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 65), (13, 59)]) (p' := place_decfloat.pc code 203) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 203) (subR32R32Effect (π.pc code 203) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (subR32R32Effect (π.pc code 203) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[65, 63]
    (.nil))

theorem instr_b62_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 65), (13, 59)] (place_decfloat.pc code 203)
      [0x41, 0x29, 0xC4] (o_b62_6 place_decfloat)
      rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 67), (13, 59)] (place_decfloat.pc code 204) := by
  have f6 := (spec_4129C4 (place_decfloat.pc code 203)).facts
  have r6 := (spec_4129C4 (place_decfloat.pc code 203)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 67), (13, 59)]) (p' := place_decfloat.pc code 204) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 204) (leaR32Effect (π.pc code 204) 4 0 (.sib 12 (some 12) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 12] []) (.reg (.gpr 0))) #v[67, 67]
    (.letOp (n := 70) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (leaR32Effect (π.pc code 204) 4 0 (.sib 12 (some 12) 3 .none)) (Reg.operands [.gpr 12, .gpr 12] [])) #v[67, 67]
    (.nil))

theorem instr_b62_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (4, 4), (6, 6), (7, 7), (10, 10), (12, 67), (13, 59)] (place_decfloat.pc code 204)
      [0x43, 0x8D, 0x04, 0xE4] (o_b62_7 place_decfloat)
      rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 67), (13, 59)] (place_decfloat.pc code 205) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 204) (fun s => s.RIP = (place_decfloat.pc code 204)) (leaR32Effect (place_decfloat.pc code 204) 4 0 (.sib 12 (some 12) 3 .none))
      [.gpr 12, .gpr 12] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 204) 4 0 (.sib 12 (some 12) 3 .none)).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x43, 0x8D, 0x04, 0xE4]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 204) 0x43 (by kernel_decide) 0 (.sib 12 (some 12) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 204) 0x43 (by kernel_decide) 0 (.sib 12 (some 12) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 67), (13, 59)]) (p' := place_decfloat.pc code 205) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 205) (movR32R32Effect (π.pc code 205) 3 12 10) (EffectPart.reads (.reg (.gpr 12)) [.gpr 10] []) (.reg (.gpr 12))) #v[10]
    (.letOp (n := 72) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (movR32R32Effect (π.pc code 205) 3 12 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b62_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 67), (13, 59)] (place_decfloat.pc code 205)
      [0x45, 0x89, 0xD4] (o_b62_8 place_decfloat)
      rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 71), (13, 59)] (place_decfloat.pc code 206) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 205) (fun s => s.RIP = (place_decfloat.pc code 205)) (movR32R32Effect (place_decfloat.pc code 205) 3 12 10)
      [.gpr 10] [] [.reg 12, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 205) 3 12 10).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xD4]) f8
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 205) 0x45 0xd4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 205) 0x45 0xd4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 71), (13, 59)]) (p' := place_decfloat.pc code 206) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b62_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 76 :=
  .letOp (n := 73) (.out (π.pc code 206) (subR32R32Effect (π.pc code 206) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[71, 69]
    (.letOp (n := 74) (.out (π.pc code 206) (subR32R32Effect (π.pc code 206) 3 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[71, 69]
    (.letOp (n := 75) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (subR32R32Effect (π.pc code 206) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[71, 69]
    (.nil)))

theorem instr_b62_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 71), (13, 59)] (place_decfloat.pc code 206)
      [0x41, 0x29, 0xC4] (o_b62_9 place_decfloat)
      rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)] (place_decfloat.pc code 207) := by
  have f9 := (spec_4129C4 (place_decfloat.pc code 206)).facts
  have r9 := (spec_4129C4 (place_decfloat.pc code 206)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)]) (p' := place_decfloat.pc code 207) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b62 (_π : Placement) : Body LinuxUser.KernelData 76 :=
  .letOp (n := 76) (.pure (condOp 4)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 102, RegMap.args [(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)] 77⟩ ⟨.local 63, RegMap.args [(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)] 77⟩))

theorem last_b62 (cm blockCode : CodeMap) :
    InstrLast (n := 76) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)] (place_decfloat.pc code 207)
      [0x0F, 0x84, 0x68, 0x02, 0x00, 0x00] (t_b62 place_decfloat) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x68, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 207) 4 0x268))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 207) 4 0x268))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 76) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 102) (fall := place_decfloat.blockAddr code 63) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b63_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 208) (testR32R32Effect (π.pc code 208) 3 10 10) (EffectPart.reads (.flag .SF) [.gpr 10, .gpr 10] []) (.flag .SF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (testR32R32Effect (π.pc code 208) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.nil))

theorem instr_b63_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 63)) (place_decfloat.pc code 208)
      [0x45, 0x85, 0xD2] (o_b63_0 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)] (place_decfloat.pc code 209) := by
  have f0 := (spec_4585D2 (place_decfloat.pc code 208)).facts
  have r0 := (spec_4585D2 (place_decfloat.pc code 208)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)]) (p' := place_decfloat.pc code 209) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 209) (leaR32Effect (π.pc code 209) 5 0 (.sib 12 none 0 (.d8 0x9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (leaR32Effect (π.pc code 209) 5 0 (.sib 12 none 0 (.d8 0x9))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b63_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)] (place_decfloat.pc code 209)
      [0x41, 0x8D, 0x44, 0x24, 0x09] (o_b63_1 place_decfloat)
      rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)] (place_decfloat.pc code 210) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 209) (fun s => s.RIP = (place_decfloat.pc code 209)) (leaR32Effect (place_decfloat.pc code 209) 5 0 (.sib 12 none 0 (.d8 0x9)))
      [.gpr 12] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 209) 5 0 (.sib 12 none 0 (.d8 0x9))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x44, 0x24, 0x09]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 209) 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x9)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 209) 0x41 (by kernel_decide) 0 (.sib 12 none 0 (.d8 0x9)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)]) (p' := place_decfloat.pc code 210) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 210) (leaR64Effect (π.pc code 210) 2 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (leaR64Effect (π.pc code 210) 2 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b63_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)] (place_decfloat.pc code 210)
      [0x48, 0x8D, 0x15, 0xD6, 0x76, 0x00, 0x00] (o_b63_2 place_decfloat)
      rmap%[(0, 57), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)] (place_decfloat.pc code 211) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 210) (fun s => s.RIP = (place_decfloat.pc code 210)) (leaR64Effect (place_decfloat.pc code 210) 2 (.rip (place_decfloat.rel32 code 4)))
      [] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place_decfloat.pc code 210) 2 (.rip (place_decfloat.rel32 code 4))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x15, 0xD6, 0x76, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_decfloat.pc code 210) 0x48 (by kernel_decide) 2 (.rip (place_decfloat.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_decfloat.pc code 210) 0x48 (by kernel_decide) 2 (.rip (place_decfloat.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)]) (p' := place_decfloat.pc code 211) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 211) (atFlags (condHolds 8) (cmovR32R32Effect (π.pc code 211) 4 12 0)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 12))) #v[12, 57, 55]
    (.letOp (n := 62) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (atFlags (condHolds 8) (cmovR32R32Effect (π.pc code 211) 4 12 0)) (Reg.operands [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[12, 57, 55]
    (.nil))

theorem instr_b63_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 12), (13, 13), (20, 55)] (place_decfloat.pc code 211)
      [0x44, 0x0F, 0x48, 0xE0] (o_b63_3 place_decfloat)
      rmap%[(0, 57), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 13), (20, 55)] (place_decfloat.pc code 212) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 211) (fun s => s.RIP = (place_decfloat.pc code 211)) (atFlags (condHolds 8) (cmovR32R32Effect (place_decfloat.pc code 211) 4 12 0))
      [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF] [.reg 12, .rip] :=
    ((cmovR32R32Effect_footprint (place_decfloat.pc code 211) 4 12 0 8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x0F, 0x48, 0xE0]) f3
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step (place_decfloat.pc code 211) 8 0x44 (by kernel_decide) 0xe0 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact (place_decfloat.pc code 211) 8 0x44 (by kernel_decide) 0xe0 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 13), (20, 55)]) (p' := place_decfloat.pc code 212) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 212) (movR32Imm32Effect (π.pc code 212) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (movR32Imm32Effect (π.pc code 212) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b63_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 13), (20, 55)] (place_decfloat.pc code 212)
      [0xB8, 0x08, 0x00, 0x00, 0x00] (o_b63_4 place_decfloat)
      rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 13), (20, 55)] (place_decfloat.pc code 213) := by
  have f4 := (spec_B808000000 (place_decfloat.pc code 212)).facts
  have r4 := (spec_B808000000 (place_decfloat.pc code 212)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 13), (20, 55)]) (p' := place_decfloat.pc code 213) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 213) (xorR32R32Effect (π.pc code 213) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (xorR32R32Effect (π.pc code 213) 3 8 8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b63_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (10, 10), (12, 61), (13, 13), (20, 55)] (place_decfloat.pc code 213)
      [0x45, 0x31, 0xC0] (o_b63_5 place_decfloat)
      rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (10, 10), (12, 61), (13, 13)] (place_decfloat.pc code 214) := by
  have f5 := (spec_4531C0 (place_decfloat.pc code 213)).facts
  have r5 := (spec_4531C0 (place_decfloat.pc code 213)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (10, 10), (12, 61), (13, 13)]) (p' := place_decfloat.pc code 214) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 214) (xorR32R32Effect (π.pc code 214) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (xorR32R32Effect (π.pc code 214) 3 15 15) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b63_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (10, 10), (12, 61), (13, 13)] (place_decfloat.pc code 214)
      [0x45, 0x31, 0xFF] (o_b63_6 place_decfloat)
      rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 215) := by
  have f6 := (spec_4531FF (place_decfloat.pc code 214)).facts
  have r6 := (spec_4531FF (place_decfloat.pc code 214)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (10, 10), (12, 61), (13, 13), (15, 67)]) (p' := place_decfloat.pc code 215) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 215) (xorR32R32Effect (π.pc code 215) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (xorR32R32Effect (π.pc code 215) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b63_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 215)
      [0x45, 0x31, 0xC9] (o_b63_7 place_decfloat)
      rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 216) := by
  have f7 := (spec_4531C9 (place_decfloat.pc code 215)).facts
  have r7 := (spec_4531C9 (place_decfloat.pc code 215)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)]) (p' := place_decfloat.pc code 216) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 216) (subR32R32Effect (π.pc code 216) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 12] []) (.reg (.gpr 0))) #v[63, 61]
    (.letOp (n := 72) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (subR32R32Effect (π.pc code 216) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[63, 61]
    (.nil))

theorem instr_b63_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 63), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 216)
      [0x44, 0x29, 0xE0] (o_b63_8 place_decfloat)
      rmap%[(0, 71), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 217) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 216) (fun s => s.RIP = (place_decfloat.pc code 216)) (subR32R32Effect (place_decfloat.pc code 216) 3 0 12)
      [.gpr 0, .gpr 12] [] [.reg 0, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_decfloat.pc code 216) 3 0 12).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x29, 0xE0]) f8
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step (place_decfloat.pc code 216) 0x44 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact (place_decfloat.pc code 216) 0x44 0xe0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 71), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)]) (p' := place_decfloat.pc code 217) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 217) (cdqeEffect (π.pc code 217) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (cdqeEffect (π.pc code 217) 2) (Reg.operands [.gpr 0] [])) #v[71]
    (.nil))

theorem instr_b63_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 71), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 217)
      [0x48, 0x98] (o_b63_9 place_decfloat)
      rmap%[(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 218) := by
  have f9 := (spec_4898 (place_decfloat.pc code 217)).facts
  have r9 := (spec_4898 (place_decfloat.pc code 217)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)]) (p' := place_decfloat.pc code 218) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 218) (movR32M32Effect (π.pc code 218) 11 (.sib 2 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 2, .gpr 0] []) (.reg (.gpr 11))) #v[59, 73]
    (.letOp (n := 76) (.exec (π.pc code 218) (ForAllInputs (DataLoadPre (π.pc code 218) (fun s => AddrMode.addr (.sib 2 (some 0) 2 .none) s ((π.pc code 218) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 218) 11 (.sib 2 (some 0) 2 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[59, 73]
    (.nil))

theorem instr_b63_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 218)
      [0x44, 0x8B, 0x1C, 0x82] (o_b63_10 place_decfloat)
      rmap%[(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (11, 75), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 219) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 218) (ForAllInputs (DataLoadPre (place_decfloat.pc code 218) (fun s => AddrMode.addr (.sib 2 (some 0) 2 .none) s ((place_decfloat.pc code 218) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (place_decfloat.pc code 218) 11 (.sib 2 (some 0) 2 .none))
      [.gpr 2, .gpr 0] [] [.reg 11, .rip] :=
    ((movR32M32Effect_footprint (place_decfloat.pc code 218) 11 (.sib 2 (some 0) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x1C, 0x82]) f10
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_decfloat.pc code 218) 0x44 (by kernel_decide) 3 (.sib 2 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_decfloat.pc code 218) 0x44 (by kernel_decide) 3 (.sib 2 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (11, 75), (12, 61), (13, 13), (15, 67)]) (p' := place_decfloat.pc code 219) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b63 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .terminate (.br ⟨.local 95, RegMap.args [(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (11, 75), (12, 61), (13, 13), (15, 67)] 77⟩)

theorem last_b63 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (11, 75), (12, 61), (13, 13), (15, 67)] (place_decfloat.pc code 219)
      [0xE9, 0xDE, 0x01, 0x00, 0x00] (t_b63 place_decfloat) := by
  have r11 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xDE, 0x01, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 219) 0x1de (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 219) 0x1de (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 77) r11 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 95) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b64_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 220) (movR32M32LowEffect (π.pc code 220) 6 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 220) (ForAllInputs (DataLoadPre (π.pc code 220) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 220) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 220) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b64_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 64)) (place_decfloat.pc code 220)
      [0x8B, 0x74, 0x24, 0x30] (o_b64_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 221) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 220) (ForAllInputs (DataLoadPre (place_decfloat.pc code 220) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((place_decfloat.pc code 220) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 220) 6 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 220) 6 (.sib 4 none 0 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x74, 0x24, 0x30]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 220) 6 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 220) 6 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 221) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b64_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 221) (movR64R64Effect (π.pc code 221) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR64R64Effect (π.pc code 221) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b64_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 221)
      [0x4C, 0x89, 0xE7] (o_b64_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 222) := by
  have f1 := (spec_4C89E7 (place_decfloat.pc code 221)).facts
  have r1 := (spec_4C89E7 (place_decfloat.pc code 221)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 222) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b64_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 222) (ForAllInputs (DataStorePre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 222) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 222) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.nil)

theorem instr_b64_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 222)
      [0x44, 0x89, 0x04, 0x24] (o_b64_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 223) := by
  have f2 := (spec_44890424 (place_decfloat.pc code 222)).facts
  have r2 := (spec_44890424 (place_decfloat.pc code 222)).run cm blockCode
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 223) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b64 (π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.out (π.pc code 223) (callEffect (fun _ => (π.sym "scanexp")) (π.pc code 224)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 223) (ForAllInputs (DataPushPre (π.pc code 223))) (callEffect (fun _ => (π.sym "scanexp")) (π.pc code 224)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 224⟩) #v[]
    (.terminate (.call ⟨.fn "scanexp", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 65, kept := #v[], arity := rfl, guard := some (Fin.last 62) }))))

theorem last_b64 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 223)
      [0xE8, 0xFC, 0xFA, 0xFF, 0xFF] (t_b64 place_decfloat) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 223) (ForAllInputs (DataPushPre (place_decfloat.pc code 223))) (callEffect (fun _ => (place_decfloat.sym "scanexp")) (place_decfloat.pc code 224))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_decfloat.pc code 223) (place_decfloat.sym "scanexp") (place_decfloat.pc code 224)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xFC, 0xFA, 0xFF, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_decfloat.pc code 223) 0xfffffafc (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_decfloat.pc code 223) 0xfffffafc (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 60) (InstrLastInside.out (n := 60) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.sym "scanexp") f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 62) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b65_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 224) (movR32M32Effect (π.pc code 224) 8 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 224) (ForAllInputs (DataLoadPre (π.pc code 224) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 224) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 224) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b65_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 65)) (place_decfloat.pc code 224)
      [0x44, 0x8B, 0x04, 0x24] (o_b65_0 place_decfloat)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 225) := by
  have f0 := (spec_448B0424 (place_decfloat.pc code 224)).facts
  have r0 := (spec_448B0424 (place_decfloat.pc code 224)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 225) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 225) (movR64Imm64Effect (π.pc code 225) 1 0x8000000000000000) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (movR64Imm64Effect (π.pc code 225) 1 0x8000000000000000) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b65_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 225)
      [0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80] (o_b65_1 place_decfloat)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 226) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 225) (fun s => s.RIP = (place_decfloat.pc code 225)) (movR64Imm64Effect (place_decfloat.pc code 225) 1 0x8000000000000000)
      [] [] [.reg 1, .rip] :=
    ((movR64Imm64Effect_footprint (place_decfloat.pc code 225) 1 0x8000000000000000).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step (place_decfloat.pc code 225) 0x48 0xb9 (by kernel_decide) (by kernel_decide) 0x8000000000000000) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact (place_decfloat.pc code 225) 0x48 0xb9 (by kernel_decide) (by kernel_decide) 0x8000000000000000) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 226) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b65_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 226) (cmpR64R64Effect (π.pc code 226) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (cmpR64R64Effect (π.pc code 226) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 57]
    (.nil))

theorem instr_b65_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 226)
      [0x48, 0x39, 0xC8] (o_b65_2 place_decfloat)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 227) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 226) (fun s => s.RIP = (place_decfloat.pc code 226)) (cmpR64R64Effect (place_decfloat.pc code 226) 0 1)
      [.gpr 0, .gpr 1] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_decfloat.pc code 226) 0 1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC8]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_decfloat.pc code 226) 0x48 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_decfloat.pc code 226) 0x48 0xc8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 227) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b65 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 67, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 66, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b65 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 227)
      [0x74, 0x08] (t_b65 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x08])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 227) 4 0x8))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 227) 4 0x8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 67) (fall := place_decfloat.blockAddr code 66) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b66_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 228) (addR64R64Effect (π.pc code 228) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (addR64R64Effect (π.pc code 228) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.nil))

theorem instr_b66_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 66)) (place_decfloat.pc code 228)
      [0x48, 0x01, 0xC3] (o_b66_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 229) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 228) (fun s => s.RIP = (place_decfloat.pc code 228)) (addR64R64Effect (place_decfloat.pc code 228) 3 0)
      [.gpr 3, .gpr 0] [] [.reg 3, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_decfloat.pc code 228) 3 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xC3]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_decfloat.pc code 228) 0x48 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_decfloat.pc code 228) 0x48 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 229) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b66 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b66 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 229)
      [0xE9, 0x89, 0xFE, 0xFF, 0xFF] (t_b66 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x89, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 229) 0xfffffe89 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 229) 0xfffffe89 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 40) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b67_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 230) (movR32M32Effect (π.pc code 230) 10 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 230) (ForAllInputs (DataLoadPre (π.pc code 230) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 230) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 230) 10 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b67_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 67)) (place_decfloat.pc code 230)
      [0x44, 0x8B, 0x54, 0x24, 0x30] (o_b67_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 231) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 230) (ForAllInputs (DataLoadPre (place_decfloat.pc code 230) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((place_decfloat.pc code 230) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_decfloat.pc code 230) 10 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 4] [] [.reg 10, .rip] :=
    ((movR32M32Effect_footprint (place_decfloat.pc code 230) 10 (.sib 4 none 0 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x54, 0x24, 0x30]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_decfloat.pc code 230) 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_decfloat.pc code 230) 0x44 (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 231) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b67_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 231) (testR32R32Effect (π.pc code 231) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (testR32R32Effect (π.pc code 231) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[55, 55]
    (.nil))

theorem instr_b67_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 231)
      [0x45, 0x85, 0xD2] (o_b67_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 232) := by
  have f1 := (spec_4585D2 (place_decfloat.pc code 231)).facts
  have r1 := (spec_4585D2 (place_decfloat.pc code 231)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 232) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b67 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b67 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 232)
      [0x0F, 0x85, 0x6A, 0xFE, 0xFF, 0xFF] (t_b67 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x6A, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 232) 5 0xfffffe6a))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 232) 5 0xfffffe6a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 38) (fall := place_decfloat.blockAddr code 68) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b68 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 72, RegMap.args (entryMap (live 68)) 55⟩)

theorem last_b68 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 68)) (place_decfloat.pc code 233)
      [0xEB, 0x13] (t_b68 place_decfloat) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x13])
    (fun hl => (jmp_rel8_effect_step_data (place_decfloat.pc code 233) 0x13 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_decfloat.pc code 233) 0x13 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 72) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b69_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 234) (testR32R32Effect (π.pc code 234) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (testR32R32Effect (π.pc code 234) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b69_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 69)) (place_decfloat.pc code 234)
      [0x85, 0xC0] (o_b69_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 235) := by
  have f0 := (spec_85C0 (place_decfloat.pc code 234)).facts
  have r0 := (spec_85C0 (place_decfloat.pc code 234)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 235) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b69 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 209, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b69 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 235)
      [0x0F, 0x89, 0xF4, 0x07, 0x00, 0x00] (t_b69 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x89, 0xF4, 0x07, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 235) 9 0x7f4))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 235) 9 0x7f4))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 209) (fall := place_decfloat.blockAddr code 70) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b70 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 236) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 237)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 236) (ForAllInputs (DataPushPre (π.pc code 236))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 237)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 237⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 71, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

theorem last_b70 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 70)) (place_decfloat.pc code 236)
      [0xE8, 0x5F, 0xFA, 0xFF, 0xFF] (t_b70 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 236) (ForAllInputs (DataPushPre (place_decfloat.pc code 236))) (callEffect (fun _ => (place_decfloat.sym "__errno_location")) (place_decfloat.pc code 237))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_decfloat.pc code 236) (place_decfloat.sym "__errno_location") (place_decfloat.pc code 237)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x5F, 0xFA, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_decfloat.pc code 236) 0xfffffa5f (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_decfloat.pc code 236) 0xfffffa5f (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.sym "__errno_location") f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 57) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b71 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 237) (ForAllInputs (DataStorePre (π.pc code 237) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 237) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 237) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

theorem last_b71 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 71)) (place_decfloat.pc code 237)
      [0xC7, 0x00, 0x16, 0x00, 0x00, 0x00] (t_b71 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 237) (ForAllInputs (DataStorePre (place_decfloat.pc code 237) (fun s => AddrMode.addr (.base 0 .none) s ((place_decfloat.pc code 237) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (place_decfloat.pc code 237) 6 (.base 0 .none) 0x16)
      [.gpr 0] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_decfloat.pc code 237) 6 (.base 0 .none) 0x16).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x00, 0x16, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_decfloat.pc code 237) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x16)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_decfloat.pc code 237) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x16)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_decfloat.pc code 238)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b72_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 238) (xorR32R32Effect (π.pc code 238) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (xorR32R32Effect (π.pc code 238) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b72_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 72)) (place_decfloat.pc code 238)
      [0x31, 0xF6] (o_b72_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 239) := by
  have f0 := (spec_31F6 (place_decfloat.pc code 238)).facts
  have r0 := (spec_31F6 (place_decfloat.pc code 238)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 239) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b72_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 239) (movR64R64Effect (π.pc code 239) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR64R64Effect (π.pc code 239) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b72_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 239)
      [0x4C, 0x89, 0xE7] (o_b72_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 240) := by
  have f1 := (spec_4C89E7 (place_decfloat.pc code 239)).facts
  have r1 := (spec_4C89E7 (place_decfloat.pc code 239)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 240) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.decfloat
