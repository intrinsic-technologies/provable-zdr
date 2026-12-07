/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.mbrtowc
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.Lift.Seg
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.mbrtowc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_85D2 (p : BitVec 64) :
    EngineSpec p [0x85, 0xD2] (fun s => s.RIP = p) (testR32R32Effect p 2 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 2 2).facts pre_rip)

private theorem spec_4989C0 (p : BitVec 64) :
    EngineSpec p [0x49, 0x89, 0xC0] (fun s => s.RIP = p) (movR64R64Effect p 8 0)
      [.gpr 0] [] [.reg 8, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x49 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x49 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 8 0).facts pre_rip)

private theorem spec_4983E801 (p : BitVec 64) :
    EngineSpec p [0x49, 0x83, 0xE8, 0x01] (fun s => s.RIP = p) (subR64Imm8Effect p 8 0x1)
      [.gpr 8] [] [.reg 8, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xE8, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x49 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x49 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 8 0x1).facts pre_rip)

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

private theorem spec_C70700000000 (p : BitVec 64) :
    EngineSpec p [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 7 .none) s (p + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect p 6 (.base 7 .none) 0x0)
      [.gpr 7] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data p (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data p (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32Imm32Effect_footprint p 6 (.base 7 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_418911 (p : BitVec 64) :
    EngineSpec p [0x41, 0x89, 0x11] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 9 .none) s (p + BitVec.ofNat 64 3)) 4)) (movM32R32Effect p 2 (.base 9 .none))
      [.gpr 2, .gpr 9] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0x11]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x41 (by kernel_decide) 2 (.base 9 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x41 (by kernel_decide) 2 (.base 9 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 2 (.base 9 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4883C601 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xC6, 0x01] (fun s => s.RIP = p) (addR64Imm8Effect p 6 0x1)
      [.gpr 6] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC6, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step p 0x48 0xc6 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact p 0x48 0xc6 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64Imm8Effect_footprint p 6 0x1).facts pre_rip)

private theorem spec_0FB60E (p : BitVec 64) :
    EngineSpec p [0x0F, 0xB6, 0x0E] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 6 .none) s (p + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect p 3 1 (.base 6 .none))
      [.gpr 6] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x0E]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data p 1 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data p 1 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movzxR32M8Effect_footprint p 3 1 (.base 6 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_83C180 (p : BitVec 64) :
    EngineSpec p [0x83, 0xC1, 0x80] (fun s => s.RIP = p) (addR32Imm8Effect p 3 1 0x80)
      [.gpr 1] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC1, 0x80]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step p 0xc1 0x80 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact p 0xc1 0x80 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32Imm8Effect_footprint p 3 1 0x80).facts pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (subR64Imm8Effect (π.pc code 0) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_mbrtowc.pc code 0)
      [0x48, 0x83, 0xEC, 0x18] (o_b0_0 place_mbrtowc)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 0) (fun s => s.RIP = (place_mbrtowc.pc code 0)) (subR64Imm8Effect (place_mbrtowc.pc code 0) 4 0x18)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_mbrtowc.pc code 0) 4 0x18).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x18]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_mbrtowc.pc code 0) 0x48 0xec 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_mbrtowc.pc code 0) 0x48 0xec 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 9 7) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7] []) (.reg (.gpr 9))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 9 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 1)
      [0x49, 0x89, 0xF9] (o_b0_1 place_mbrtowc)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 1) (fun s => s.RIP = (place_mbrtowc.pc code 1)) (movR64R64Effect (place_mbrtowc.pc code 1) 9 7)
      [.gpr 7] [] [.reg 9, .rip] :=
    ((movR64R64Effect_footprint (place_mbrtowc.pc code 1) 9 7).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xF9]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_mbrtowc.pc code 1) 0x49 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_mbrtowc.pc code 1) 0x49 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 2)
      [0x48, 0x89, 0xD0] (o_b0_2 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 2) (fun s => s.RIP = (place_mbrtowc.pc code 2)) (movR64R64Effect (place_mbrtowc.pc code 2) 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place_mbrtowc.pc code 2) 0 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD0]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_mbrtowc.pc code 2) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_mbrtowc.pc code 2) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 3)
      [0x48, 0x89, 0xCF] (o_b0_3 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 3) (fun s => s.RIP = (place_mbrtowc.pc code 3)) (movR64R64Effect (place_mbrtowc.pc code 3) 7 1)
      [.gpr 1] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_mbrtowc.pc code 3) 7 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xCF]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_mbrtowc.pc code 3) 0x48 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_mbrtowc.pc code 3) 0x48 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 2 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 2 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 4)
      [0x48, 0x8D, 0x15, 0x23, 0x69, 0x00, 0x00] (o_b0_4 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 4) (fun s => s.RIP = (place_mbrtowc.pc code 4)) (leaR64Effect (place_mbrtowc.pc code 4) 2 (.rip (place_mbrtowc.rel32 code 0)))
      [] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place_mbrtowc.pc code 4) 2 (.rip (place_mbrtowc.rel32 code 0))).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x15, 0x23, 0x69, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_mbrtowc.pc code 4) 0x48 (by kernel_decide) 2 (.rip (place_mbrtowc.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_mbrtowc.pc code 4) 0x48 (by kernel_decide) 2 (.rip (place_mbrtowc.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (testR64R64Effect (π.pc code 5) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR64R64Effect (π.pc code 5) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 5)
      [0x48, 0x85, 0xC9] (o_b0_5 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 5) (fun s => s.RIP = (place_mbrtowc.pc code 5)) (testR64R64Effect (place_mbrtowc.pc code 5) 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_mbrtowc.pc code 5) 1 1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xC9]) f5
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_mbrtowc.pc code 5) 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_mbrtowc.pc code 5) 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 6) 4 7 2)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 7))) #v[61, 63, 65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 6) 4 7 2)) (Reg.operands [.gpr 7, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[61, 63, 65]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 61), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 6)
      [0x48, 0x0F, 0x44, 0xFA] (o_b0_6 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 6) (fun s => s.RIP = (place_mbrtowc.pc code 6)) (atFlags (condHolds 4) (cmovR64R64Effect (place_mbrtowc.pc code 6) 4 7 2))
      [.gpr 7, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 7, .rip] :=
    ((cmovR64R64Effect_footprint (place_mbrtowc.pc code 6) 4 7 2 4).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x0F, 0x44, 0xFA]) f6
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place_mbrtowc.pc code 6) 4 0x48 (by kernel_decide) 0xfa (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place_mbrtowc.pc code 6) 4 0x48 (by kernel_decide) 0xfa (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 7) (movR32M32LowEffect (π.pc code 7) 2 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 7) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 7) 2 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[67]
    (.nil))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 63), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 7)
      [0x8B, 0x17] (o_b0_7 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 7) (ForAllInputs (DataLoadPre (place_mbrtowc.pc code 7) (fun s => AddrMode.addr (.base 7 .none) s ((place_mbrtowc.pc code 7) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (place_mbrtowc.pc code 7) 2 (.base 7 .none))
      [.gpr 7] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place_mbrtowc.pc code 7) 2 (.base 7 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x17]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_mbrtowc.pc code 7) 2 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_mbrtowc.pc code 7) 2 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 8) (testR64R64Effect (π.pc code 8) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR64R64Effect (π.pc code 8) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.nil))

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 8)
      [0x48, 0x85, 0xF6] (o_b0_8 place_mbrtowc)
      rmap%[(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 8) (fun s => s.RIP = (place_mbrtowc.pc code 8)) (testR64R64Effect (place_mbrtowc.pc code 8) 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_mbrtowc.pc code 8) 6 6).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xF6]) f8
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_mbrtowc.pc code 8) 0x48 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_mbrtowc.pc code 8) 0x48 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.pure (condOp 4)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 9, RegMap.args [(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 59), (1, 1), (2, 69), (3, 3), (4, 55), (5, 5), (6, 6), (7, 67), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 9)
      [0x74, 0x5F] (t_b0 place_mbrtowc) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x5F])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 9) 4 0x5f))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 9) 4 0x5f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 73) r9 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 9) (fall := place_mbrtowc.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 1 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 1 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_mbrtowc.pc code 10)
      [0x48, 0x8D, 0x4C, 0x24, 0x0C] (o_b1_0 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 11) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 10) (fun s => s.RIP = (place_mbrtowc.pc code 10)) (leaR64Effect (place_mbrtowc.pc code 10) 1 (.sib 4 none 0 (.d8 0xc)))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place_mbrtowc.pc code 10) 1 (.sib 4 none 0 (.d8 0xc))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x4C, 0x24, 0x0C]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_mbrtowc.pc code 10) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_mbrtowc.pc code 10) 0x48 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 11) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 11) (testR64R64Effect (π.pc code 11) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR64R64Effect (π.pc code 11) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 11)
      [0x4D, 0x85, 0xC9] (o_b1_1 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 12) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 11) (fun s => s.RIP = (place_mbrtowc.pc code 11)) (testR64R64Effect (place_mbrtowc.pc code 11) 9 9)
      [.gpr 9, .gpr 9] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_mbrtowc.pc code 11) 9 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x85, 0xC9]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_mbrtowc.pc code 11) 0x4d 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_mbrtowc.pc code 11) 0x4d 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 12) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 12) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 12) 4 9 1)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 9))) #v[9, 55, 57]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 12) 4 9 1)) (Reg.operands [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[9, 55, 57]
    (.nil))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 12)
      [0x4C, 0x0F, 0x44, 0xC9] (o_b1_2 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 13) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 12) (fun s => s.RIP = (place_mbrtowc.pc code 12)) (atFlags (condHolds 4) (cmovR64R64Effect (place_mbrtowc.pc code 12) 4 9 1))
      [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 9, .rip] :=
    ((cmovR64R64Effect_footprint (place_mbrtowc.pc code 12) 4 9 1 4).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x0F, 0x44, 0xC9]) f2
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place_mbrtowc.pc code 12) 4 0x4c (by kernel_decide) 0xc9 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place_mbrtowc.pc code 12) 4 0x4c (by kernel_decide) 0xc9 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 13) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b1_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 13)
      [0x48, 0x85, 0xC0] (o_b1_3 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 14) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 13) (fun s => s.RIP = (place_mbrtowc.pc code 13)) (testR64R64Effect (place_mbrtowc.pc code 13) 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_mbrtowc.pc code 13) 0 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xC0]) f3
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_mbrtowc.pc code 13) 0x48 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_mbrtowc.pc code 13) 0x48 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 14) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 8, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 14)
      [0x74, 0x45] (t_b1 place_mbrtowc) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x45])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 14) 4 0x45))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 14) 4 0x45))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 8) (fall := place_mbrtowc.blockAddr code 2) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 15) (testR32R32Effect (π.pc code 15) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (testR32R32Effect (π.pc code 15) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_mbrtowc.pc code 15)
      [0x85, 0xD2] (o_b2_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 16) := by
  have f0 := (spec_85D2 (place_mbrtowc.pc code 15)).facts
  have r0 := (spec_85D2 (place_mbrtowc.pc code 15)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 16) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 16)
      [0x0F, 0x85, 0x8E, 0x00, 0x00, 0x00] (t_b2 place_mbrtowc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x8E, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_mbrtowc.pc code 16) 5 0x8e))
    (fun _ => (jcc_rel32_effect_exact (place_mbrtowc.pc code 16) 5 0x8e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 16) (fall := place_mbrtowc.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 17) (movzxR32M8Effect (π.pc code 17) 3 2 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 17) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 17) 3 2 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_mbrtowc.pc code 17)
      [0x0F, 0xB6, 0x16] (o_b3_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 18) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 17) (ForAllInputs (DataLoadPre (place_mbrtowc.pc code 17) (fun s => AddrMode.addr (.base 6 .none) s ((place_mbrtowc.pc code 17) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (place_mbrtowc.pc code 17) 3 2 (.base 6 .none))
      [.gpr 6] [] [.reg 2, .rip] :=
    ((movzxR32M8Effect_footprint (place_mbrtowc.pc code 17) 3 2 (.base 6 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x16]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place_mbrtowc.pc code 17) 2 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place_mbrtowc.pc code 17) 2 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 18) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 18) (testR8R8Effect (π.pc code 18) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (testR8R8Effect (π.pc code 18) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.nil))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 18)
      [0x84, 0xD2] (o_b3_1 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 19) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 18) (fun s => s.RIP = (place_mbrtowc.pc code 18)) (testR8R8Effect (place_mbrtowc.pc code 18) 2 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] :=
    ((testR8R8Effect_footprint (place_mbrtowc.pc code 18) 2 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x84, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_effect_step (place_mbrtowc.pc code 18) 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_effect_exact (place_mbrtowc.pc code 18) 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 19) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 9)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 19)
      [0x79, 0x62] (t_b3 place_mbrtowc) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x79, 0x62])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 19) 9 0x62))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 19) 9 0x62))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 13) (fall := place_mbrtowc.blockAddr code 4) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64SegM64Effect (π.pc code 20) 9 .fs 1 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.fsBase] []) (.reg (.gpr 1))) #v[53]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 20) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 20) 9 .fs 1 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.nil))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place_mbrtowc.pc code 20)
      [0x64, 0x48, 0x8B, 0x0C, 0x25, 0x00, 0x00, 0x00, 0x00] (o_b4_0 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 21) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 20) (ForAllInputs (DataLoadPre (place_mbrtowc.pc code 20) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((place_mbrtowc.pc code 20) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (place_mbrtowc.pc code 20) 9 .fs 1 (.abs none 0 0x0))
      [.fsBase] [] [.reg 1, .rip] :=
    ((movR64SegM64Effect_footprint (place_mbrtowc.pc code 20) 9 .fs 1 (.abs none 0 0x0)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_segAddr (by decide) rfl)))
  have r0 := engine_runsEffect_segLoad_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x64, 0x48, 0x8B, 0x0C, 0x25, 0x00, 0x00, 0x00, 0x00]) (seg := .fs)
    (addr := fun s => AddrMode.addr (.abs none 0 0x0) s ((place_mbrtowc.pc code 20) + BitVec.ofNat 64 9)) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_seg_m64_effect_step_data (place_mbrtowc.pc code 20) .fs 0x48 (by kernel_decide) 1 (.abs none 0 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_seg_m64_effect_exact_data (place_mbrtowc.pc code 20) .fs 0x48 (by kernel_decide) 1 (.abs none 0 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 21) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 1 (.base 1 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 1 (.d32 0xa8)) s ((π.pc code 21) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 21) 1 (.base 1 (.d32 0xa8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 21)
      [0x48, 0x8B, 0x89, 0xA8, 0x00, 0x00, 0x00] (o_b4_1 place_mbrtowc)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 22) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 21) (ForAllInputs (DataLoadPre (place_mbrtowc.pc code 21) (fun s => AddrMode.addr (.base 1 (.d32 0xa8)) s ((place_mbrtowc.pc code 21) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_mbrtowc.pc code 21) 1 (.base 1 (.d32 0xa8)))
      [.gpr 1] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_mbrtowc.pc code 21) 1 (.base 1 (.d32 0xa8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x89, 0xA8, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_mbrtowc.pc code 21) 0x48 (by kernel_decide) 1 (.base 1 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_mbrtowc.pc code 21) 0x48 (by kernel_decide) 1 (.base 1 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 22) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 22) (cmpMImm8Effect (π.pc code 22) 4 64 (.base 1 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataLoadPre (π.pc code 22) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 22) + BitVec.ofNat 64 4)) 8)) (cmpMImm8Effect (π.pc code 22) 4 64 (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[57]
    (.nil))

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 22)
      [0x48, 0x83, 0x39, 0x00] (o_b4_2 place_mbrtowc)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 23) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 22) (ForAllInputs (DataLoadPre (place_mbrtowc.pc code 22) (fun s => AddrMode.addr (.base 1 .none) s ((place_mbrtowc.pc code 22) + BitVec.ofNat 64 4)) 8)) (cmpMImm8Effect (place_mbrtowc.pc code 22) 4 64 (.base 1 .none) 0x0)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpMImm8Effect64_footprint (place_mbrtowc.pc code 22) 4 (.base 1 .none) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0x39, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_imm8_effect_step_data (place_mbrtowc.pc code 22) 0x48 (by kernel_decide) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_imm8_effect_exact_data (place_mbrtowc.pc code 22) 0x48 (by kernel_decide) (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 23) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 14, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 23)
      [0x74, 0x58] (t_b4 place_mbrtowc) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x58])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 23) 4 0x58))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 23) 4 0x58))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 14) (fall := place_mbrtowc.blockAddr code 5) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 24) (subR32Imm32Effect (π.pc code 24) 6 2 0xc2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (subR32Imm32Effect (π.pc code 24) 6 2 0xc2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_mbrtowc.pc code 24)
      [0x81, 0xEA, 0xC2, 0x00, 0x00, 0x00] (o_b5_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 25) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 24) (fun s => s.RIP = (place_mbrtowc.pc code 24)) (subR32Imm32Effect (place_mbrtowc.pc code 24) 6 2 0xc2)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((subR32Imm32Effect_footprint (place_mbrtowc.pc code 24) 6 2 0xc2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xEA, 0xC2, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm32_effect_step (place_mbrtowc.pc code 24) 0xea 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm32_effect_exact (place_mbrtowc.pc code 24) 0xea 0xc2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 25) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x32) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x32) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x32) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil)))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 25)
      [0x83, 0xFA, 0x32] (o_b5_1 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 26) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 25) (fun s => s.RIP = (place_mbrtowc.pc code 25)) (cmpR32Imm8Effect (place_mbrtowc.pc code 25) 3 2 0x32)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_mbrtowc.pc code 25) 3 2 0x32).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFA, 0x32]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_mbrtowc.pc code 25) 0xfa 0x32 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_mbrtowc.pc code 25) 0xfa 0x32 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 26) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 26)
      [0x77, 0x24] (t_b5 place_mbrtowc) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x24])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 26) 7 0x24))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 26) 7 0x24))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 10) (fall := place_mbrtowc.blockAddr code 6) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 27) (leaR64Effect (π.pc code 27) 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (leaR64Effect (π.pc code 27) 1 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place_mbrtowc.pc code 27)
      [0x48, 0x8D, 0x0D, 0xF9, 0x3C, 0x00, 0x00] (o_b6_0 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 28) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 27) (fun s => s.RIP = (place_mbrtowc.pc code 27)) (leaR64Effect (place_mbrtowc.pc code 27) 1 (.rip (place_mbrtowc.rel32 code 1)))
      [] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place_mbrtowc.pc code 27) 1 (.rip (place_mbrtowc.rel32 code 1))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x0D, 0xF9, 0x3C, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_mbrtowc.pc code 27) 0x48 (by kernel_decide) 1 (.rip (place_mbrtowc.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_mbrtowc.pc code 27) 0x48 (by kernel_decide) 1 (.rip (place_mbrtowc.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 28) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 28)
      [0x49, 0x89, 0xC0] (o_b6_1 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 29) := by
  have f1 := (spec_4989C0 (place_mbrtowc.pc code 28)).facts
  have r1 := (spec_4989C0 (place_mbrtowc.pc code 28)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 29) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 29) (movR32M32LowEffect (π.pc code 29) 2 (.sib 1 (some 2) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 2] []) (.reg (.gpr 2))) #v[55, 2]
    (.letOp (n := 60) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.sib 1 (some 2) 2 .none) s ((π.pc code 29) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 29) 2 (.sib 1 (some 2) 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 2]
    (.nil))

theorem instr_b6_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 29)
      [0x8B, 0x14, 0x91] (o_b6_2 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 30) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 29) (ForAllInputs (DataLoadPre (place_mbrtowc.pc code 29) (fun s => AddrMode.addr (.sib 1 (some 2) 2 .none) s ((place_mbrtowc.pc code 29) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_mbrtowc.pc code 29) 2 (.sib 1 (some 2) 2 .none))
      [.gpr 1, .gpr 2] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place_mbrtowc.pc code 29) 2 (.sib 1 (some 2) 2 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x14, 0x91]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_mbrtowc.pc code 29) 2 (.sib 1 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_mbrtowc.pc code 29) 2 (.sib 1 (some 2) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 30) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 30) (subR64Imm8Effect (π.pc code 30) 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 62) (.out (π.pc code 30) (subR64Imm8Effect (π.pc code 30) 8 0x1) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (subR64Imm8Effect (π.pc code 30) 8 0x1) (Reg.operands [.gpr 8] [])) #v[57]
    (.nil)))

theorem instr_b6_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 30)
      [0x49, 0x83, 0xE8, 0x01] (o_b6_3 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 31) := by
  have f3 := (spec_4983E801 (place_mbrtowc.pc code 30)).facts
  have r3 := (spec_4983E801 (place_mbrtowc.pc code 30)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 31) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 5)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 15, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 31)
      [0x75, 0x4D] (t_b6 place_mbrtowc) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x4D])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 31) 5 0x4d))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 31) 5 0x4d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 15) (fall := place_mbrtowc.blockAddr code 7) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b7 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 32) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 32) 2 (.base 7 .none)) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) (entryMap (live 7)) (place_mbrtowc.pc code 32)
      [0x89, 0x17] (t_b7 place_mbrtowc) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 32) (ForAllInputs (DataStorePre (place_mbrtowc.pc code 32) (fun s => AddrMode.addr (.base 7 .none) s ((place_mbrtowc.pc code 32) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (place_mbrtowc.pc code 32) 2 (.base 7 .none))
      [.gpr 2, .gpr 7] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_mbrtowc.pc code 32) 2 (.base 7 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x17]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_mbrtowc.pc code 32) 2 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_mbrtowc.pc code 32) 2 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_mbrtowc.pc code 33)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64Imm32Effect (π.pc code 33) 0 0xfffffffe) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64Imm32Effect (π.pc code 33) 0 0xfffffffe) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place_mbrtowc.pc code 33)
      [0x48, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF] (o_b8_0 place_mbrtowc)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 34) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 33) (fun s => s.RIP = (place_mbrtowc.pc code 33)) (movR64Imm32Effect (place_mbrtowc.pc code 33) 0 0xfffffffe)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm32Effect_footprint (place_mbrtowc.pc code 33) 0 0xfffffffe).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step (place_mbrtowc.pc code 33) 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffffffe) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact (place_mbrtowc.pc code 33) 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffffffe) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 34) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b8 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 34)
      [0xEB, 0x1E] (t_b8 place_mbrtowc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x1E])
    (fun hl => (jmp_rel8_effect_step_data (place_mbrtowc.pc code 34) 0x1e (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_mbrtowc.pc code 34) 0x1e (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_mbrtowc.blockAddr code 12) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 35) (xorR32R32Effect (π.pc code 35) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (xorR32R32Effect (π.pc code 35) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place_mbrtowc.pc code 35)
      [0x31, 0xC0] (o_b9_0 place_mbrtowc)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 36) := by
  have f0 := (spec_31C0 (place_mbrtowc.pc code 35)).facts
  have r0 := (spec_31C0 (place_mbrtowc.pc code 35)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 36) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 36) (testR32R32Effect (π.pc code 36) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (testR32R32Effect (π.pc code 36) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.nil))

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 36)
      [0x85, 0xD2] (o_b9_1 place_mbrtowc)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 37) := by
  have f1 := (spec_85D2 (place_mbrtowc.pc code 36)).facts
  have r1 := (spec_85D2 (place_mbrtowc.pc code 36)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 37) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 37)
      [0x74, 0x18] (t_b9 place_mbrtowc) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x18])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 37) 4 0x18))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 37) 4 0x18))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 12) (fall := place_mbrtowc.blockAddr code 10) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 38) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 38) 6 (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil)

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place_mbrtowc.pc code 38)
      [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00] (o_b10_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 39) := by
  have f0 := (spec_C70700000000 (place_mbrtowc.pc code 38)).facts
  have r0 := (spec_C70700000000 (place_mbrtowc.pc code 38)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 39) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b10 (π : Placement) : Body LinuxUser.KernelData 56 :=
  .letOp (n := 56) (.out (π.pc code 39) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 40)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 39) (ForAllInputs (DataPushPre (π.pc code 39))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 40)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 58) }))))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 39)
      [0xE8, 0xC2, 0xB1, 0xFF, 0xFF] (t_b10 place_mbrtowc) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 39) (ForAllInputs (DataPushPre (place_mbrtowc.pc code 39))) (callEffect (fun _ => (place_mbrtowc.sym "__errno_location")) (place_mbrtowc.pc code 40))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_mbrtowc.pc code 39) (place_mbrtowc.sym "__errno_location") (place_mbrtowc.pc code 40)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xC2, 0xB1, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_mbrtowc.pc code 39) 0xffffb1c2 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_mbrtowc.pc code 39) 0xffffb1c2 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 56) (InstrLastInside.out (n := 56) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.sym "__errno_location") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 58) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 40) 6 (.base 0 .none) 0x54) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil)

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place_mbrtowc.pc code 40)
      [0xC7, 0x00, 0x54, 0x00, 0x00, 0x00] (o_b11_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 41) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 40) (ForAllInputs (DataStorePre (place_mbrtowc.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((place_mbrtowc.pc code 40) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (place_mbrtowc.pc code 40) 6 (.base 0 .none) 0x54)
      [.gpr 0] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_mbrtowc.pc code 40) 6 (.base 0 .none) 0x54).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x00, 0x54, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_mbrtowc.pc code 40) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x54)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_mbrtowc.pc code 40) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x54)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 41) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b11 (π : Placement) : Body LinuxUser.KernelData 56 :=
  .letOp (n := 56) (.out (π.pc code 41) (movR64Imm32Effect (π.pc code 41) 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64Imm32Effect (π.pc code 41) 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 41)
      [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF] (t_b11 place_mbrtowc) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 41) (fun s => s.RIP = (place_mbrtowc.pc code 41)) (movR64Imm32Effect (place_mbrtowc.pc code 41) 0 0xffffffff)
      [] [] [.reg 0, .rip] :=
    ((movR64Imm32Effect_footprint (place_mbrtowc.pc code 41) 0 0xffffffff).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step (place_mbrtowc.pc code 41) 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact (place_mbrtowc.pc code 41) 0x48 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 56) (InstrLastInside.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_mbrtowc.pc code 42)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 42) (addR64Imm8Effect (π.pc code 42) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (addR64Imm8Effect (π.pc code 42) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place_mbrtowc.pc code 42)
      [0x48, 0x83, 0xC4, 0x18] (o_b12_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 43) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 42) (fun s => s.RIP = (place_mbrtowc.pc code 42)) (addR64Imm8Effect (place_mbrtowc.pc code 42) 4 0x18)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_mbrtowc.pc code 42) 4 0x18).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC4, 0x18]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_mbrtowc.pc code 42) 0x48 0xc4 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_mbrtowc.pc code 42) 0x48 0xc4 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 43) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b12 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 43) (ForAllInputs (DataRetPre (π.pc code 43))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 43)
      [0xC3] (t_b12 place_mbrtowc) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 43) (ForAllInputs (DataRetPre (place_mbrtowc.pc code 43))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place_mbrtowc.pc code 43)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place_mbrtowc.pc code 43))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place_mbrtowc.pc code 43))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b13_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 44) (xorR32R32Effect (π.pc code 44) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (xorR32R32Effect (π.pc code 44) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b13_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 13)) (place_mbrtowc.pc code 44)
      [0x31, 0xC0] (o_b13_0 place_mbrtowc)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 45) := by
  have f0 := (spec_31C0 (place_mbrtowc.pc code 44)).facts
  have r0 := (spec_31C0 (place_mbrtowc.pc code 44)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 45) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 45) (testR32R32Effect (π.pc code 45) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (testR32R32Effect (π.pc code 45) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.nil))

theorem instr_b13_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 45)
      [0x85, 0xD2] (o_b13_1 place_mbrtowc)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 46) := by
  have f1 := (spec_85D2 (place_mbrtowc.pc code 45)).facts
  have r1 := (spec_85D2 (place_mbrtowc.pc code 45)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 46) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 46) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 46) 2 (.base 9 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 9]
    (.nil)

theorem instr_b13_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 46)
      [0x41, 0x89, 0x11] (o_b13_2 place_mbrtowc)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 47) := by
  have f2 := (spec_418911 (place_mbrtowc.pc code 46)).facts
  have r2 := (spec_418911 (place_mbrtowc.pc code 46)).run cm blockCode
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 47) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b13_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 47) (atFlags (condHolds 5) (setccR8Effect (π.pc code 47) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 61) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 47) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.nil))

theorem instr_b13_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 47)
      [0x0F, 0x95, 0xC0] (o_b13_3 place_mbrtowc)
      rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 48) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 47) (fun s => s.RIP = (place_mbrtowc.pc code 47)) (atFlags (condHolds 5) (setccR8Effect (place_mbrtowc.pc code 47) 3 0))
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 0, .rip] :=
    ((setccR8Effect_footprint (place_mbrtowc.pc code 47) 3 0 5).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x95, 0xC0]) f3
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_effect_step (place_mbrtowc.pc code 47) 5 0xc0 (by kernel_decide) (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_effect_exact (place_mbrtowc.pc code 47) 5 0xc0 (by kernel_decide) (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 48) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b13 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .terminate (.br ⟨.local 12, RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩)

theorem last_b13 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 48)
      [0xEB, 0xEF] (t_b13 place_mbrtowc) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xEF])
    (fun hl => (jmp_rel8_effect_step_data (place_mbrtowc.pc code 48) 0xef (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_mbrtowc.pc code 48) 0xef (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 62) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_mbrtowc.blockAddr code 12) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b14_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 49) (movsxR32R8Effect (π.pc code 49) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movsxR32R8Effect (π.pc code 49) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b14_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 14)) (place_mbrtowc.pc code 49)
      [0x0F, 0xBE, 0xD2] (o_b14_0 place_mbrtowc)
      rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 50) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 49) (fun s => s.RIP = (place_mbrtowc.pc code 49)) (movsxR32R8Effect (place_mbrtowc.pc code 49) 3 2 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((movsxR32R8Effect_footprint (place_mbrtowc.pc code 49) 3 2 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xBE, 0xD2]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsx_r32_r8_effect_step (place_mbrtowc.pc code 49) 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsx_r32_r8_effect_exact (place_mbrtowc.pc code 49) 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 50) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 50) (movR32Imm32Effect (π.pc code 50) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR32Imm32Effect (π.pc code 50) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b14_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 50)
      [0xB8, 0x01, 0x00, 0x00, 0x00] (o_b14_1 place_mbrtowc)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 51) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 50) (fun s => s.RIP = (place_mbrtowc.pc code 50)) (movR32Imm32Effect (place_mbrtowc.pc code 50) 5 0 0x1)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place_mbrtowc.pc code 50) 5 0 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x01, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_mbrtowc.pc code 50) 0xb8 (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_mbrtowc.pc code 50) 0xb8 (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 51) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 51) (andR32Imm32Effect (π.pc code 51) 6 2 0xdfff) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (andR32Imm32Effect (π.pc code 51) 6 2 0xdfff) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b14_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 51)
      [0x81, 0xE2, 0xFF, 0xDF, 0x00, 0x00] (o_b14_2 place_mbrtowc)
      rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 52) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 51) (fun s => s.RIP = (place_mbrtowc.pc code 51)) (andR32Imm32Effect (place_mbrtowc.pc code 51) 6 2 0xdfff)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR32Imm32Effect_footprint (place_mbrtowc.pc code 51) 6 2 0xdfff).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xE2, 0xFF, 0xDF, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step (place_mbrtowc.pc code 51) 0xe2 0xdfff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact (place_mbrtowc.pc code 51) 0xe2 0xdfff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 52) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 52) (ForAllInputs (DataStorePre (π.pc code 52) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 52) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 52) 2 (.base 9 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[59, 9]
    (.nil)

theorem instr_b14_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 52)
      [0x41, 0x89, 0x11] (o_b14_3 place_mbrtowc)
      rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 53) := by
  have f3 := (spec_418911 (place_mbrtowc.pc code 52)).facts
  have r3 := (spec_418911 (place_mbrtowc.pc code 52)).run cm blockCode
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 53) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b14 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .terminate (.br ⟨.local 12, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩)

theorem last_b14 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 53)
      [0xEB, 0xDC] (t_b14 place_mbrtowc) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xDC])
    (fun hl => (jmp_rel8_effect_step_data (place_mbrtowc.pc code 53) 0xdc (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_mbrtowc.pc code 53) 0xdc (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 62) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_mbrtowc.blockAddr code 12) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b15_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 54) (addR64Imm8Effect (π.pc code 54) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (addR64Imm8Effect (π.pc code 54) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b15_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 15)) (place_mbrtowc.pc code 54)
      [0x48, 0x83, 0xC6, 0x01] (o_b15_0 place_mbrtowc)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 55) := by
  have f0 := (spec_4883C601 (place_mbrtowc.pc code 54)).facts
  have r0 := (spec_4883C601 (place_mbrtowc.pc code 54)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 55) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b15 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 17, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b15 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 55)
      [0xEB, 0x03] (t_b15 place_mbrtowc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x03])
    (fun hl => (jmp_rel8_effect_step_data (place_mbrtowc.pc code 55) 0x3 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_mbrtowc.pc code 55) 0x3 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_mbrtowc.blockAddr code 17) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b16 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 56) (movR64R64Effect (π.pc code 56) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR64R64Effect (π.pc code 56) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b16 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) (entryMap (live 16)) (place_mbrtowc.pc code 56)
      [0x49, 0x89, 0xC0] (t_b16 place_mbrtowc) := by
  have f0 := (spec_4989C0 (place_mbrtowc.pc code 56)).facts
  have r0 := (spec_4989C0 (place_mbrtowc.pc code 56)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_mbrtowc.pc code 57)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b17_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 57) (movzxR32M8Effect (π.pc code 57) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 57) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 57) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b17_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 17)) (place_mbrtowc.pc code 57)
      [0x0F, 0xB6, 0x0E] (o_b17_0 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 58) := by
  have f0 := (spec_0FB60E (place_mbrtowc.pc code 57)).facts
  have r0 := (spec_0FB60E (place_mbrtowc.pc code 57)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 58) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 3 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 3 10 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b17_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 58)
      [0x41, 0x89, 0xD2] (o_b17_1 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 59) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 58) (fun s => s.RIP = (place_mbrtowc.pc code 58)) (movR32R32Effect (place_mbrtowc.pc code 58) 3 10 2)
      [.gpr 2] [] [.reg 10, .rip] :=
    ((movR32R32Effect_footprint (place_mbrtowc.pc code 58) 3 10 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_mbrtowc.pc code 58) 0x41 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_mbrtowc.pc code 58) 0x41 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 59) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 59) (sarR32Effect (π.pc code 59) 4 10 26) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (sarR32Effect (π.pc code 59) 4 10 26) (Reg.operands [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.nil))

theorem instr_b17_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 59)
      [0x41, 0xC1, 0xFA, 0x1A] (o_b17_2 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 60) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 59) (fun s => s.RIP = (place_mbrtowc.pc code 59)) (sarR32Effect (place_mbrtowc.pc code 59) 4 10 26)
      [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 10, .flags, .rip] :=
    ((sarR32Effect_footprint (place_mbrtowc.pc code 59) 4 10 26).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xFA, 0x1A]) f2
    (fun tsc pf => (StepEffectAt.of_model (sar_r32_imm8_rex_effect_step (place_mbrtowc.pc code 59) 0x41 0xfa 0x1a (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sar_r32_imm8_rex_effect_exact (place_mbrtowc.pc code 59) 0x41 0xfa 0x1a (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 60) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 60) (shrR8Effect (π.pc code 60) 3 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (shrR8Effect (π.pc code 60) 3 1 3) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b17_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 60)
      [0xC0, 0xE9, 0x03] (o_b17_3 place_mbrtowc)
      rmap%[(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 61) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 60) (fun s => s.RIP = (place_mbrtowc.pc code 60)) (shrR8Effect (place_mbrtowc.pc code 60) 3 1 3)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    ((shrR8Effect_footprint (place_mbrtowc.pc code 60) 3 1 3).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC0, 0xE9, 0x03]) f3
    (fun tsc pf => (StepEffectAt.of_model (shr_r8_imm8_effect_step (place_mbrtowc.pc code 60) 0xe9 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r8_imm8_effect_exact (place_mbrtowc.pc code 60) 0xe9 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 61) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 61) (movzxR32R8Effect (π.pc code 61) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movzxR32R8Effect (π.pc code 61) 3 1 1) (Reg.operands [.gpr 1] [])) #v[61]
    (.nil))

theorem instr_b17_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 61)
      [0x0F, 0xB6, 0xC9] (o_b17_4 place_mbrtowc)
      rmap%[(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 62) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 61) (fun s => s.RIP = (place_mbrtowc.pc code 61)) (movzxR32R8Effect (place_mbrtowc.pc code 61) 3 1 1)
      [.gpr 1] [] [.reg 1, .rip] :=
    ((movzxR32R8Effect_footprint (place_mbrtowc.pc code 61) 3 1 1).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0xC9]) f4
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r8_effect_step (place_mbrtowc.pc code 61) 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r8_effect_exact (place_mbrtowc.pc code 61) 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 62) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 62) (addR32R32Effect (π.pc code 62) 3 10 1) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 1] []) (.reg (.gpr 10))) #v[59, 63]
    (.letOp (n := 66) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (addR32R32Effect (π.pc code 62) 3 10 1) (Reg.operands [.gpr 10, .gpr 1] [])) #v[59, 63]
    (.nil))

theorem instr_b17_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 62)
      [0x41, 0x01, 0xCA] (o_b17_5 place_mbrtowc)
      rmap%[(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 63) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 62) (fun s => s.RIP = (place_mbrtowc.pc code 62)) (addR32R32Effect (place_mbrtowc.pc code 62) 3 10 1)
      [.gpr 10, .gpr 1] [] [.reg 10, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_mbrtowc.pc code 62) 3 10 1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x01, 0xCA]) f5
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step (place_mbrtowc.pc code 62) 0x41 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact (place_mbrtowc.pc code 62) 0x41 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 63) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 63) (subR32Imm8Effect (π.pc code 63) 3 1 0x10) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (subR32Imm8Effect (π.pc code 63) 3 1 0x10) (Reg.operands [.gpr 1] [])) #v[63]
    (.nil))

theorem instr_b17_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 63)
      [0x83, 0xE9, 0x10] (o_b17_6 place_mbrtowc)
      rmap%[(0, 0), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 64) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 63) (fun s => s.RIP = (place_mbrtowc.pc code 63)) (subR32Imm8Effect (place_mbrtowc.pc code 63) 3 1 0x10)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place_mbrtowc.pc code 63) 3 1 0x10).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE9, 0x10]) f6
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place_mbrtowc.pc code 63) 0xe9 0x10 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place_mbrtowc.pc code 63) 0xe9 0x10 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 64) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 64) (orR32R32Effect (π.pc code 64) 3 1 10) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 10] []) (.reg (.gpr 1))) #v[67, 65]
    (.letOp (n := 70) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (orR32R32Effect (π.pc code 64) 3 1 10) (Reg.operands [.gpr 1, .gpr 10] [])) #v[67, 65]
    (.nil))

theorem instr_b17_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 67), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 64)
      [0x44, 0x09, 0xD1] (o_b17_7 place_mbrtowc)
      rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 65) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 64) (fun s => s.RIP = (place_mbrtowc.pc code 64)) (orR32R32Effect (place_mbrtowc.pc code 64) 3 1 10)
      [.gpr 1, .gpr 10] [] [.reg 1, .flags, .rip] :=
    ((orR32R32Effect_footprint (place_mbrtowc.pc code 64) 3 1 10).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x09, 0xD1]) f7
    (fun tsc pf => (StepEffectAt.of_model (or_r32_r32_rex_effect_step (place_mbrtowc.pc code 64) 0x44 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_r32_rex_effect_exact (place_mbrtowc.pc code 64) 0x44 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 65) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 74 :=
  .letOp (n := 71) (.out (π.pc code 65) (cmpR32Imm8Effect (π.pc code 65) 3 1 0x7) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[69]
    (.letOp (n := 72) (.out (π.pc code 65) (cmpR32Imm8Effect (π.pc code 65) 3 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpR32Imm8Effect (π.pc code 65) 3 1 0x7) (Reg.operands [.gpr 1] [])) #v[69]
    (.nil)))

theorem instr_b17_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 65)
      [0x83, 0xF9, 0x07] (o_b17_8 place_mbrtowc)
      rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 66) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 65) (fun s => s.RIP = (place_mbrtowc.pc code 65)) (cmpR32Imm8Effect (place_mbrtowc.pc code 65) 3 1 0x7)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_mbrtowc.pc code 65) 3 1 0x7).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF9, 0x07]) f8
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_mbrtowc.pc code 65) 0xf9 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_mbrtowc.pc code 65) 0xf9 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 72) f8 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 66) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b17 (_π : Placement) : Body LinuxUser.KernelData 74 :=
  .letOp (n := 74) (.pure (condOp 7)) #v[71, 72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 10, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩))

theorem last_b17 (cm blockCode : CodeMap) :
    InstrLast (n := 74) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 66)
      [0x77, 0x9D] (t_b17 place_mbrtowc) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x9D])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 66) 7 0x9d))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 66) 7 0x9d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 74) r9 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 10) (fall := place_mbrtowc.blockAddr code 18) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b18_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 67) (movzxR32M8Effect (π.pc code 67) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 67) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 67) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b18_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 18)) (place_mbrtowc.pc code 67)
      [0x0F, 0xB6, 0x0E] (o_b18_0 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 68) := by
  have f0 := (spec_0FB60E (place_mbrtowc.pc code 67)).facts
  have r0 := (spec_0FB60E (place_mbrtowc.pc code 67)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 68) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 68) (shlR32Effect (π.pc code 68) 3 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (shlR32Effect (π.pc code 68) 3 2 6) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.nil))

theorem instr_b18_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 68)
      [0xC1, 0xE2, 0x06] (o_b18_1 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 69) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 68) (fun s => s.RIP = (place_mbrtowc.pc code 68)) (shlR32Effect (place_mbrtowc.pc code 68) 3 2 6)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shlR32Effect_footprint (place_mbrtowc.pc code 68) 3 2 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xE2, 0x06]) f1
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_effect_step (place_mbrtowc.pc code 68) 0xe2 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_effect_exact (place_mbrtowc.pc code 68) 0xe2 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 69) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 69) (addR64Imm8Effect (π.pc code 69) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (addR64Imm8Effect (π.pc code 69) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b18_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 69)
      [0x48, 0x83, 0xC6, 0x01] (o_b18_2 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 70) := by
  have f2 := (spec_4883C601 (place_mbrtowc.pc code 69)).facts
  have r2 := (spec_4883C601 (place_mbrtowc.pc code 69)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 70) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 70) (subR64Imm8Effect (π.pc code 70) 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (subR64Imm8Effect (π.pc code 70) 8 0x1) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b18_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 70)
      [0x49, 0x83, 0xE8, 0x01] (o_b18_3 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 71) := by
  have f3 := (spec_4983E801 (place_mbrtowc.pc code 70)).facts
  have r3 := (spec_4983E801 (place_mbrtowc.pc code 70)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 71) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 71) (addR32Imm8Effect (π.pc code 71) 3 1 0x80) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (addR32Imm8Effect (π.pc code 71) 3 1 0x80) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b18_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 71)
      [0x83, 0xC1, 0x80] (o_b18_4 place_mbrtowc)
      rmap%[(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 72) := by
  have f4 := (spec_83C180 (place_mbrtowc.pc code 71)).facts
  have r4 := (spec_83C180 (place_mbrtowc.pc code 71)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 72) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 72) (orR32R32Effect (π.pc code 72) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[57, 63]
    (.letOp (n := 66) (.out (π.pc code 72) (orR32R32Effect (π.pc code 72) 2 2 1) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 1] []) (.flag .SF)) #v[57, 63]
    (.letOp (n := 67) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (orR32R32Effect (π.pc code 72) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[57, 63]
    (.nil)))

theorem instr_b18_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 72)
      [0x09, 0xCA] (o_b18_5 place_mbrtowc)
      rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 73) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 72) (fun s => s.RIP = (place_mbrtowc.pc code 72)) (orR32R32Effect (place_mbrtowc.pc code 72) 2 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    ((orR32R32Effect_footprint (place_mbrtowc.pc code 72) 2 2 1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x09, 0xCA]) f5
    (fun tsc pf => (StepEffectAt.of_model (or_r32_r32_effect_step (place_mbrtowc.pc code 72) 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_r32_effect_exact (place_mbrtowc.pc code 72) 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 73) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b18 (_π : Placement) : Body LinuxUser.KernelData 68 :=
  .letOp (n := 68) (.pure (condOp 9)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 22, RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩))

theorem last_b18 (cm blockCode : CodeMap) :
    InstrLast (n := 68) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 63), (2, 65), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 73)
      [0x79, 0x19] (t_b18 place_mbrtowc) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x79, 0x19])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 73) 9 0x19))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 73) 9 0x19))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 68) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 22) (fall := place_mbrtowc.blockAddr code 19) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b19_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 74) (testR64R64Effect (π.pc code 74) 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (testR64R64Effect (π.pc code 74) 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.nil))

theorem instr_b19_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 19)) (place_mbrtowc.pc code 74)
      [0x4D, 0x85, 0xC0] (o_b19_0 place_mbrtowc)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 75) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 74) (fun s => s.RIP = (place_mbrtowc.pc code 74)) (testR64R64Effect (place_mbrtowc.pc code 74) 8 8)
      [.gpr 8, .gpr 8] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_mbrtowc.pc code 74) 8 8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x85, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_mbrtowc.pc code 74) 0x4d 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_mbrtowc.pc code 74) 0x4d 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 75) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b19 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b19 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 75)
      [0x0F, 0x84, 0x6E, 0xFF, 0xFF, 0xFF] (t_b19 place_mbrtowc) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x6E, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_mbrtowc.pc code 75) 4 0xffffff6e))
    (fun _ => (jcc_rel32_effect_exact (place_mbrtowc.pc code 75) 4 0xffffff6e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 7) (fall := place_mbrtowc.blockAddr code 20) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b20_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 76) (movzxR32M8Effect (π.pc code 76) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 76) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 76) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b20_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 20)) (place_mbrtowc.pc code 76)
      [0x0F, 0xB6, 0x0E] (o_b20_0 place_mbrtowc)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 77) := by
  have f0 := (spec_0FB60E (place_mbrtowc.pc code 76)).facts
  have r0 := (spec_0FB60E (place_mbrtowc.pc code 76)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 77) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 77) (addR32Imm8Effect (π.pc code 77) 3 1 0x80) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (addR32Imm8Effect (π.pc code 77) 3 1 0x80) (Reg.operands [.gpr 1] [])) #v[55]
    (.nil))

theorem instr_b20_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 77)
      [0x83, 0xC1, 0x80] (o_b20_1 place_mbrtowc)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 78) := by
  have f1 := (spec_83C180 (place_mbrtowc.pc code 77)).facts
  have r1 := (spec_83C180 (place_mbrtowc.pc code 77)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 78) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 78) (cmpR32Imm8Effect (π.pc code 78) 3 1 0x3f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 78) (cmpR32Imm8Effect (π.pc code 78) 3 1 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (cmpR32Imm8Effect (π.pc code 78) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[57]
    (.nil)))

theorem instr_b20_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 78)
      [0x83, 0xF9, 0x3F] (o_b20_2 place_mbrtowc)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 79) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_mbrtowc.pc code 78) (fun s => s.RIP = (place_mbrtowc.pc code 78)) (cmpR32Imm8Effect (place_mbrtowc.pc code 78) 3 1 0x3f)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_mbrtowc.pc code 78) 3 1 0x3f).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF9, 0x3F]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_mbrtowc.pc code 78) 0xf9 0x3f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_mbrtowc.pc code 78) 0xf9 0x3f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_mbrtowc.pc code 79) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b20 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 18, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩))

theorem last_b20 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_mbrtowc ctx (ir place_mbrtowc)) rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_mbrtowc.pc code 79)
      [0x76, 0xD7] (t_b20 place_mbrtowc) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0xD7])
    (fun _ => (jcc_rel8_effect_step (place_mbrtowc.pc code 79) 6 0xd7))
    (fun _ => (jcc_rel8_effect_exact (place_mbrtowc.pc code 79) 6 0xd7))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_mbrtowc.blockAddr code 18) (fall := place_mbrtowc.blockAddr code 21) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.mbrtowc
