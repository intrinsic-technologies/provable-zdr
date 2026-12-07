/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.malloc_run_state
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.malloc_run_state

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_BE04000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x04, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x4)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x04, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x4) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x4) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x4).facts pre_rip)

private theorem spec_4889EF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xEF] (fun s => s.RIP = p) (movR64R64Effect p 7 5)
      [.gpr 5] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xEF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 5).facts pre_rip)

private theorem spec_4C89EF (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xEF] (fun s => s.RIP = p) (movR64R64Effect p 7 13)
      [.gpr 13] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xEF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 13).facts pre_rip)

private theorem spec_BE01000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x1)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x1).facts pre_rip)

private theorem spec_4989C6 (p : BitVec 64) :
    EngineSpec p [0x49, 0x89, 0xC6] (fun s => s.RIP = p) (movR64R64Effect p 14 0)
      [.gpr 0] [] [.reg 14, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x49 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x49 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 14 0).facts pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_malloc_run_state.pc code 0)
      [0x41, 0x57] (o_b0_0 place_malloc_run_state)
      rmap%[(3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 0) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 0))) (pushR64Effect (place_malloc_run_state.pc code 0) 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_malloc_run_state.pc code 0) 2 15).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x57]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_malloc_run_state.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_malloc_run_state.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 1)
      [0x41, 0x56] (o_b0_1 place_malloc_run_state)
      rmap%[(3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 1) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 1))) (pushR64Effect (place_malloc_run_state.pc code 1) 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_malloc_run_state.pc code 1) 2 14).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x56]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_malloc_run_state.pc code 1) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_malloc_run_state.pc code 1) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 2)
      [0x41, 0x55] (o_b0_2 place_malloc_run_state)
      rmap%[(3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 2) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 2))) (pushR64Effect (place_malloc_run_state.pc code 2) 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_malloc_run_state.pc code 2) 2 13).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x55]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_malloc_run_state.pc code 2) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_malloc_run_state.pc code 2) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 3)
      [0x41, 0x54] (o_b0_3 place_malloc_run_state)
      rmap%[(3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 3) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 3))) (pushR64Effect (place_malloc_run_state.pc code 3) 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_malloc_run_state.pc code 3) 2 12).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x54]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_malloc_run_state.pc code 3) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_malloc_run_state.pc code 3) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 4)
      [0x49, 0x89, 0xF4] (o_b0_4 place_malloc_run_state)
      rmap%[(3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 4) (fun s => s.RIP = (place_malloc_run_state.pc code 4)) (movR64R64Effect (place_malloc_run_state.pc code 4) 12 6)
      [.gpr 6] [] [.reg 12, .rip] :=
    ((movR64R64Effect_footprint (place_malloc_run_state.pc code 4) 12 6).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xF4]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_malloc_run_state.pc code 4) 0x49 0xf4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_malloc_run_state.pc code 4) 0x49 0xf4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 5)
      [0x55] (o_b0_5 place_malloc_run_state)
      rmap%[(3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 5) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 5))) (pushR64Effect (place_malloc_run_state.pc code 5) 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_malloc_run_state.pc code 5) 1 5).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x55]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place_malloc_run_state.pc code 5) 0x55 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place_malloc_run_state.pc code 5) 0x55 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(3, 3), (4, 65), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 6)
      [0x53] (o_b0_6 place_malloc_run_state)
      rmap%[(3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 6) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 6))) (pushR64Effect (place_malloc_run_state.pc code 6) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_malloc_run_state.pc code 6) 1 3).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x53]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place_malloc_run_state.pc code 6) 0x53 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place_malloc_run_state.pc code 6) 0x53 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 7)
      [0x48, 0x89, 0xFB] (o_b0_7 place_malloc_run_state)
      rmap%[(3, 69), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 7) (fun s => s.RIP = (place_malloc_run_state.pc code 7)) (movR64R64Effect (place_malloc_run_state.pc code 7) 3 7)
      [.gpr 7] [] [.reg 3, .rip] :=
    ((movR64R64Effect_footprint (place_malloc_run_state.pc code 7) 3 7).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xFB]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_malloc_run_state.pc code 7) 0x48 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_malloc_run_state.pc code 7) 0x48 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(3, 69), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 8) (subR64Imm8Effect (π.pc code 8) 4 0x48) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64Imm8Effect (π.pc code 8) 4 0x48) (Reg.operands [.gpr 4] [])) #v[67]
    (.nil))

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(3, 69), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 8)
      [0x48, 0x83, 0xEC, 0x48] (o_b0_8 place_malloc_run_state)
      rmap%[(3, 69), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 8) (fun s => s.RIP = (place_malloc_run_state.pc code 8)) (subR64Imm8Effect (place_malloc_run_state.pc code 8) 4 0x48)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_malloc_run_state.pc code 8) 4 0x48).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x48]) f8
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_malloc_run_state.pc code 8) 0x48 0xec 0x48 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_malloc_run_state.pc code 8) 0x48 0xec 0x48 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(3, 69), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 9) (movsxdR64M32Effect (π.pc code 9) 3 5 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 9) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 9) 3 5 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 1, RegMap.args [(3, 69), (4, 71), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(3, 69), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 9)
      [0x48, 0x63, 0x2E] (t_b0 place_malloc_run_state) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 9) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 9) (fun s => AddrMode.addr (.base 6 .none) s ((place_malloc_run_state.pc code 9) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (place_malloc_run_state.pc code 9) 3 5 (.base 6 .none))
      [.gpr 6] [] [.reg 5, .rip] :=
    ((movsxdR64M32Effect_footprint (place_malloc_run_state.pc code 9) 3 5 (.base 6 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0x2E]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data (place_malloc_run_state.pc code 9) 0x48 (by kernel_decide) 5 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data (place_malloc_run_state.pc code 9) 0x48 (by kernel_decide) 5 (.base 6 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f9 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 74) (ρ' := rmap%[(3, 69), (4, 71), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_malloc_run_state.pc code 10)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 75) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 10) (movR32M32LowEffect (π.pc code 10) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 10) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_malloc_run_state.pc code 10)
      [0x8B, 0x46, 0x10] (o_b1_0 place_malloc_run_state)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 11) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 10) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 10) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((place_malloc_run_state.pc code 10) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_malloc_run_state.pc code 10) 0 (.base 6 (.d8 0x10)))
      [.gpr 6] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (place_malloc_run_state.pc code 10) 0 (.base 6 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x46, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_malloc_run_state.pc code 10) 0 (.base 6 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_malloc_run_state.pc code 10) 0 (.base 6 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 11) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 11) (movR32M32LowEffect (π.pc code 11) 1 (.base 6 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 6 (.d8 0xc)) s ((π.pc code 11) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 11) 1 (.base 6 (.d8 0xc))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 11)
      [0x8B, 0x4E, 0x0C] (o_b1_1 place_malloc_run_state)
      rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 12) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 11) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 11) (fun s => AddrMode.addr (.base 6 (.d8 0xc)) s ((place_malloc_run_state.pc code 11) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_malloc_run_state.pc code 11) 1 (.base 6 (.d8 0xc)))
      [.gpr 6] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place_malloc_run_state.pc code 11) 1 (.base 6 (.d8 0xc))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x4E, 0x0C]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_malloc_run_state.pc code 11) 1 (.base 6 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_malloc_run_state.pc code 11) 1 (.base 6 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 12) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 12) (movR32Imm32Effect (π.pc code 12) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32Imm32Effect (π.pc code 12) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 12)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b1_2 place_malloc_run_state)
      rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 13) := by
  have f2 := (spec_BE04000000 (place_malloc_run_state.pc code 12)).facts
  have r2 := (spec_BE04000000 (place_malloc_run_state.pc code 12)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 13) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 13) (imulR32R32Effect (π.pc code 13) 3 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 5] []) (.reg (.gpr 0))) #v[55, 5]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (imulR32R32Effect (π.pc code 13) 3 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.nil))

theorem instr_b1_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 13)
      [0x0F, 0xAF, 0xC5] (o_b1_3 place_malloc_run_state)
      rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 14) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 13) (fun s => s.RIP = (place_malloc_run_state.pc code 13)) (imulR32R32Effect (place_malloc_run_state.pc code 13) 3 0 5)
      [.gpr 0, .gpr 5] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Effect_footprint (place_malloc_run_state.pc code 13) 3 0 5).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xAF, 0xC5]) f3
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_effect_step (place_malloc_run_state.pc code 13) 0xc5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_effect_exact (place_malloc_run_state.pc code 13) 0xc5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 14) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 64) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b1_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 14)
      [0x48, 0x89, 0xEF] (o_b1_4 place_malloc_run_state)
      rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 15) := by
  have f4 := (spec_4889EF (place_malloc_run_state.pc code 14)).facts
  have r4 := (spec_4889EF (place_malloc_run_state.pc code 14)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 15) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 15) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 15) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 1, .gpr 4] [])) #v[57, 4]
    (.nil)

theorem instr_b1_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 15)
      [0x89, 0x0C, 0x24] (o_b1_5 place_malloc_run_state)
      rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 16) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 15) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_malloc_run_state.pc code 15) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (place_malloc_run_state.pc code 15) 1 (.sib 4 none 0 .none))
      [.gpr 1, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_malloc_run_state.pc code 15) 1 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x0C, 0x24]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_malloc_run_state.pc code 15) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_malloc_run_state.pc code 15) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 16) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b1_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 16) (cdqEffect (π.pc code 16) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (cdqEffect (π.pc code 16) 1) (Reg.operands [.gpr 0] [])) #v[61]
    (.nil))

theorem instr_b1_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 61), (1, 57), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 16)
      [0x99] (o_b1_6 place_malloc_run_state)
      rmap%[(0, 61), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 17) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 16) (fun s => s.RIP = (place_malloc_run_state.pc code 16)) (cdqEffect (place_malloc_run_state.pc code 16) 1)
      [.gpr 0] [] [.reg 2, .rip] :=
    ((cdqEffect_footprint (place_malloc_run_state.pc code 16) 1).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x99]) f6
    (fun tsc pf => (StepEffectAt.of_model (cdq_effect_step (place_malloc_run_state.pc code 16)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdq_effect_exact (place_malloc_run_state.pc code 16)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f6 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 61), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 17) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 71 :=
  .letOp (n := 68) (.out (π.pc code 17) (idivR32Effect (π.pc code 17) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[57, 66, 61]
    (.letOp (n := 69) (.out (π.pc code 17) (idivR32Effect (π.pc code 17) 2 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[57, 66, 61]
    (.letOp (n := 70) (.exec (π.pc code 17) (DivPre (fun s => s.RIP = (π.pc code 17)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 1 : Operand 32).read s))) (idivR32Effect (π.pc code 17) 2 1) (Reg.operands [.gpr 1, .gpr 2, .gpr 0] [])) #v[57, 66, 61]
    (.nil)))

theorem instr_b1_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 61), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 17)
      [0xF7, 0xF9] (o_b1_7 place_malloc_run_state)
      rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 18) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 17) (DivPre (fun s => s.RIP = (place_malloc_run_state.pc code 17)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 1 : Operand 32).read s))) (idivR32Effect (place_malloc_run_state.pc code 17) 2 1)
      [.gpr 1, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] :=
    ((idivR32Effect_footprint (place_malloc_run_state.pc code 17) 2 1).facts (DivPre.of_stateOf pre_rip (by lift_reads)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xF9]) f7
    (fun tsc pf => (StepEffectAt.of_model (idiv_r32_effect_step (place_malloc_run_state.pc code 17) 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (idiv_r32_effect_exact (place_malloc_run_state.pc code 17) 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f7 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 69) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 18) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 18) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[69, 4]
    (.nil)

theorem instr_b1_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 18)
      [0x89, 0x44, 0x24, 0x0C] (o_b1_8 place_malloc_run_state)
      rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 19) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 18) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((place_malloc_run_state.pc code 18) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_malloc_run_state.pc code 18) 0 (.sib 4 none 0 (.d8 0xc)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_malloc_run_state.pc code 18) 0 (.sib 4 none 0 (.d8 0xc))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x24, 0x0C]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_malloc_run_state.pc code 18) 0 (.sib 4 none 0 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_malloc_run_state.pc code 18) 0 (.sib 4 none 0 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 19) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 69), (1, 57), (2, 68), (3, 3), (4, 72), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 74) }))))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 4), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 19)
      [0xE8, 0x99, 0x4A, 0x00, 0x00] (t_b1 place_malloc_run_state) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 19) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 19))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 20))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 19) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 20)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x99, 0x4A, 0x00, 0x00]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 19) 0x4a99 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 19) 0x4a99 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 72) (InstrLastInside.out (n := 72) f9 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 73) (ρ' := rmap%[(0, 69), (1, 57), (2, 68), (3, 3), (4, 72), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 74) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_malloc_run_state.pc code 20)
      [0x48, 0x89, 0xEF] (o_b2_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 21) := by
  have f0 := (spec_4889EF (place_malloc_run_state.pc code 20)).facts
  have r0 := (spec_4889EF (place_malloc_run_state.pc code 20)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 21) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 21)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b2_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 22) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 21)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 21)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 22) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 22) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 22) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b2_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 22)
      [0x48, 0x89, 0x03] (o_b2_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 23) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 22) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 22) (fun s => AddrMode.addr (.base 3 .none) s ((place_malloc_run_state.pc code 22) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 22) 0 (.base 3 .none))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 22) 0 (.base 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x03]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 22) 0x48 (by kernel_decide) 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 22) 0x48 (by kernel_decide) 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 23) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 23) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 23) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b2_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 23)
      [0x48, 0x89, 0x44, 0x24, 0x38] (o_b2_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 24) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 23) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((place_malloc_run_state.pc code 23) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 23) 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 23) 0 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x38]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 23) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 23) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 24) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 24) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 25)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 24) (ForAllInputs (DataPushPre (π.pc code 24))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 25)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 24)
      [0xE8, 0x84, 0x4A, 0x00, 0x00] (t_b2 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 24) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 24))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 25))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 24) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 25)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x84, 0x4A, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 24) 0x4a84 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 24) 0x4a84 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_malloc_run_state.pc code 25)
      [0x48, 0x89, 0xEF] (o_b3_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 26) := by
  have f0 := (spec_4889EF (place_malloc_run_state.pc code 25)).facts
  have r0 := (spec_4889EF (place_malloc_run_state.pc code 25)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 26) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 26) (movR32Imm32Effect (π.pc code 26) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR32Imm32Effect (π.pc code 26) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 26)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b3_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 27) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 26)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 26)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 27) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 27) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 27)
      [0x48, 0x89, 0x43, 0x08] (o_b3_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 28) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 27) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 27) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((place_malloc_run_state.pc code 27) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 27) 0 (.base 3 (.d8 0x8)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 27) 0 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x08]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 27) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 27) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 28) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 28) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 28)
      [0x48, 0x89, 0x44, 0x24, 0x30] (o_b3_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 29) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 28) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((place_malloc_run_state.pc code 28) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 28) 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 28) 0 (.sib 4 none 0 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x30]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 28) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 28) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 29) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 29) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 30)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 29) (ForAllInputs (DataPushPre (π.pc code 29))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 30)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 30⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 29)
      [0xE8, 0x6E, 0x4A, 0x00, 0x00] (t_b3 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 29) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 29))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 30))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 29) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 30)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x6E, 0x4A, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 29) 0x4a6e (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 29) 0x4a6e (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 30) (movsxdR64M32Effect (π.pc code 30) 5 13 (.sib 12 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 12] []) (.reg (.gpr 13))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x4)) s ((π.pc code 30) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 30) 5 13 (.sib 12 none 0 (.d8 0x4))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place_malloc_run_state.pc code 30)
      [0x4D, 0x63, 0x6C, 0x24, 0x04] (o_b4_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 31) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 30) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 30) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x4)) s ((place_malloc_run_state.pc code 30) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (place_malloc_run_state.pc code 30) 5 13 (.sib 12 none 0 (.d8 0x4)))
      [.gpr 12] [] [.reg 13, .rip] :=
    ((movsxdR64M32Effect_footprint (place_malloc_run_state.pc code 30) 5 13 (.sib 12 none 0 (.d8 0x4))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0x6C, 0x24, 0x04]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data (place_malloc_run_state.pc code 30) 0x4d (by kernel_decide) 5 (.sib 12 none 0 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data (place_malloc_run_state.pc code 30) 0x4d (by kernel_decide) 5 (.sib 12 none 0 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 31) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 31) (movR32Imm32Effect (π.pc code 31) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32Imm32Effect (π.pc code 31) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 31)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b4_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 32) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 31)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 31)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 32) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 32) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 32)
      [0x48, 0x89, 0x43, 0x10] (o_b4_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 33) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 32) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 32) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((place_malloc_run_state.pc code 32) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 32) 0 (.base 3 (.d8 0x10)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 32) 0 (.base 3 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x10]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 32) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 32) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 33) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 7 13) (Reg.operands [.gpr 13] [])) #v[55]
    (.nil))

theorem instr_b4_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 33)
      [0x4C, 0x89, 0xEF] (o_b4_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 34) := by
  have f3 := (spec_4C89EF (place_malloc_run_state.pc code 33)).facts
  have r3 := (spec_4C89EF (place_malloc_run_state.pc code 33)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 34) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 34) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 34) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b4_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 34)
      [0x48, 0x89, 0x44, 0x24, 0x28] (o_b4_4 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 35) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 34) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((place_malloc_run_state.pc code 34) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 34) 0 (.sib 4 none 0 (.d8 0x28)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 34) 0 (.sib 4 none 0 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x28]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 34) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 34) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 35) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 35) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 36)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 35) (ForAllInputs (DataPushPre (π.pc code 35))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 36)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 36⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 35)
      [0xE8, 0x53, 0x4A, 0x00, 0x00] (t_b4 place_malloc_run_state) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 35) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 35))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 36))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 35) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 36)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x53, 0x4A, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 35) 0x4a53 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 35) 0x4a53 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 36) (movR64R64Effect (π.pc code 36) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR64R64Effect (π.pc code 36) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_malloc_run_state.pc code 36)
      [0x4C, 0x89, 0xEF] (o_b5_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 37) := by
  have f0 := (spec_4C89EF (place_malloc_run_state.pc code 36)).facts
  have r0 := (spec_4C89EF (place_malloc_run_state.pc code 36)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 37) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 37) (movR32Imm32Effect (π.pc code 37) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR32Imm32Effect (π.pc code 37) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 37)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b5_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 38) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 37)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 37)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 38) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 38) 0 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b5_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 38)
      [0x48, 0x89, 0x43, 0x18] (o_b5_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 39) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 38) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 38) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((place_malloc_run_state.pc code 38) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 38) 0 (.base 3 (.d8 0x18)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 38) 0 (.base 3 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x18]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 38) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 38) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 39) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 39) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b5_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 39)
      [0x48, 0x89, 0x44, 0x24, 0x20] (o_b5_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 40) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 39) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((place_malloc_run_state.pc code 39) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 39) 0 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 39) 0 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x20]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 39) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 39) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 40) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 40) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 41)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 40) (ForAllInputs (DataPushPre (π.pc code 40))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 41)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 41⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 40)
      [0xE8, 0x3D, 0x4A, 0x00, 0x00] (t_b5 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 40) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 40))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 41))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 40) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 41)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x3D, 0x4A, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 40) 0x4a3d (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 40) 0x4a3d (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place_malloc_run_state.pc code 41)
      [0x48, 0x89, 0xEF] (o_b6_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 42) := by
  have f0 := (spec_4889EF (place_malloc_run_state.pc code 41)).facts
  have r0 := (spec_4889EF (place_malloc_run_state.pc code 41)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 42) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 42) (movR32Imm32Effect (π.pc code 42) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR32Imm32Effect (π.pc code 42) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 42)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b6_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 43) := by
  have f1 := (spec_BE01000000 (place_malloc_run_state.pc code 42)).facts
  have r1 := (spec_BE01000000 (place_malloc_run_state.pc code 42)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 43) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 43) 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b6_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 43)
      [0x48, 0x89, 0x43, 0x20] (o_b6_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 44) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 43) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 43) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((place_malloc_run_state.pc code 43) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 43) 0 (.base 3 (.d8 0x20)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 43) 0 (.base 3 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x20]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 43) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 43) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 44) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b6_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b6_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 44)
      [0x49, 0x89, 0xC7] (o_b6_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 45) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 44) (fun s => s.RIP = (place_malloc_run_state.pc code 44)) (movR64R64Effect (place_malloc_run_state.pc code 44) 15 0)
      [.gpr 0] [] [.reg 15, .rip] :=
    ((movR64R64Effect_footprint (place_malloc_run_state.pc code 44) 15 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC7]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_malloc_run_state.pc code 44) 0x49 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_malloc_run_state.pc code 44) 0x49 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 45) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.out (π.pc code 45) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 46)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 45) (ForAllInputs (DataPushPre (π.pc code 45))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 46)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 46⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 64) }))))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 45)
      [0xE8, 0x29, 0x4A, 0x00, 0x00] (t_b6 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 45) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 45))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 46))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 45) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 46)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x29, 0x4A, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 45) 0x4a29 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 45) 0x4a29 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 62) (InstrLastInside.out (n := 62) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 64) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 46) (movR64R64Effect (π.pc code 46) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR64R64Effect (π.pc code 46) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place_malloc_run_state.pc code 46)
      [0x48, 0x89, 0xEF] (o_b7_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 47) := by
  have f0 := (spec_4889EF (place_malloc_run_state.pc code 46)).facts
  have r0 := (spec_4889EF (place_malloc_run_state.pc code 46)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 47) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 47) (movR32Imm32Effect (π.pc code 47) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32Imm32Effect (π.pc code 47) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b7_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 47)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b7_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 48) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 47)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 47)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 48) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b7_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 48)
      [0x49, 0x89, 0xC6] (o_b7_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 49) := by
  have f2 := (spec_4989C6 (place_malloc_run_state.pc code 48)).facts
  have r2 := (spec_4989C6 (place_malloc_run_state.pc code 48)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 49) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 49)
      [0xE8, 0x19, 0x4A, 0x00, 0x00] (t_b7 place_malloc_run_state) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 49) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 49))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 50))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 49) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 50)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x19, 0x4A, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 49) 0x4a19 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 49) 0x4a19 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 50) 14 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.nil)

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place_malloc_run_state.pc code 50)
      [0x4C, 0x89, 0x73, 0x28] (o_b8_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 51) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 50) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 50) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((place_malloc_run_state.pc code 50) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 50) 14 (.base 3 (.d8 0x28)))
      [.gpr 14, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 50) 14 (.base 3 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x73, 0x28]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 50) 0x4c (by kernel_decide) 6 (.base 3 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 50) 0x4c (by kernel_decide) 6 (.base 3 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 51) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b8_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 51) (movR64R64Effect (π.pc code 51) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR64R64Effect (π.pc code 51) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b8_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 51)
      [0x4C, 0x89, 0xEF] (o_b8_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 52) := by
  have f1 := (spec_4C89EF (place_malloc_run_state.pc code 51)).facts
  have r1 := (spec_4C89EF (place_malloc_run_state.pc code 51)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 52) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b8_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 52)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (o_b8_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 53) := by
  have f2 := (spec_BE01000000 (place_malloc_run_state.pc code 52)).facts
  have r2 := (spec_BE01000000 (place_malloc_run_state.pc code 52)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 53) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 53) 0 (.base 3 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b8_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 53)
      [0x48, 0x89, 0x43, 0x30] (o_b8_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 54) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 53) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 53) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((place_malloc_run_state.pc code 53) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 53) 0 (.base 3 (.d8 0x30)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 53) 0 (.base 3 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x30]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 53) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 53) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 54) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 54) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 55)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 54) (ForAllInputs (DataPushPre (π.pc code 54))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 55)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 55⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 54)
      [0xE8, 0x04, 0x4A, 0x00, 0x00] (t_b8 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 54) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 54))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 55))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 54) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 55)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x04, 0x4A, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 54) 0x4a04 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 54) 0x4a04 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place_malloc_run_state.pc code 55)
      [0x4C, 0x89, 0xEF] (o_b9_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 56) := by
  have f0 := (spec_4C89EF (place_malloc_run_state.pc code 55)).facts
  have r0 := (spec_4C89EF (place_malloc_run_state.pc code 55)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 56) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 56) (movR32Imm32Effect (π.pc code 56) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR32Imm32Effect (π.pc code 56) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 56)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b9_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 57) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 56)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 56)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 57) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 57) (movR64R64Effect (π.pc code 57) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR64R64Effect (π.pc code 57) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b9_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 57)
      [0x49, 0x89, 0xC6] (o_b9_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 58) := by
  have f2 := (spec_4989C6 (place_malloc_run_state.pc code 57)).facts
  have r2 := (spec_4989C6 (place_malloc_run_state.pc code 57)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 58) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 58)
      [0xE8, 0xF4, 0x49, 0x00, 0x00] (t_b9 place_malloc_run_state) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 58) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 58))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 59))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 58) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 59)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xF4, 0x49, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 58) 0x49f4 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 58) 0x49f4 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 59) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 59) 14 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.nil)

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place_malloc_run_state.pc code 59)
      [0x4C, 0x89, 0x73, 0x38] (o_b10_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 60) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 59) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 59) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((place_malloc_run_state.pc code 59) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 59) 14 (.base 3 (.d8 0x38)))
      [.gpr 14, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 59) 14 (.base 3 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x73, 0x38]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 59) 0x4c (by kernel_decide) 6 (.base 3 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 59) 0x4c (by kernel_decide) 6 (.base 3 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 60) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b10_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 60) (movR64R64Effect (π.pc code 60) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movR64R64Effect (π.pc code 60) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b10_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 60)
      [0x48, 0x89, 0xEF] (o_b10_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 61) := by
  have f1 := (spec_4889EF (place_malloc_run_state.pc code 60)).facts
  have r1 := (spec_4889EF (place_malloc_run_state.pc code 60)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 61) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 61) (movR32Imm32Effect (π.pc code 61) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR32Imm32Effect (π.pc code 61) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b10_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 61)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b10_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 62) := by
  have f2 := (spec_BE04000000 (place_malloc_run_state.pc code 61)).facts
  have r2 := (spec_BE04000000 (place_malloc_run_state.pc code 61)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 62) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.base 3 (.d8 0x40)) s ((π.pc code 62) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 62) 0 (.base 3 (.d8 0x40))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b10_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 62)
      [0x48, 0x89, 0x43, 0x40] (o_b10_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 63) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 62) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 62) (fun s => AddrMode.addr (.base 3 (.d8 0x40)) s ((place_malloc_run_state.pc code 62) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 62) 0 (.base 3 (.d8 0x40)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 62) 0 (.base 3 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x40]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 62) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 62) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 63) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b10 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 63) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 64)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 63) (ForAllInputs (DataPushPre (π.pc code 63))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 64)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 64⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 63)
      [0xE8, 0xDF, 0x49, 0x00, 0x00] (t_b10 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 63) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 63))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 64))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 63) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 64)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xDF, 0x49, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 63) 0x49df (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 63) 0x49df (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 64) (movsxdR64M32Effect (π.pc code 64) 5 5 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 64) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 64) 5 5 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place_malloc_run_state.pc code 64)
      [0x48, 0x63, 0x6C, 0x24, 0x0C] (o_b11_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 65) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 64) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((place_malloc_run_state.pc code 64) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (place_malloc_run_state.pc code 64) 5 5 (.sib 4 none 0 (.d8 0xc)))
      [.gpr 4] [] [.reg 5, .rip] :=
    ((movsxdR64M32Effect_footprint (place_malloc_run_state.pc code 64) 5 5 (.sib 4 none 0 (.d8 0xc))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0x6C, 0x24, 0x0C]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data (place_malloc_run_state.pc code 64) 0x48 (by kernel_decide) 5 (.sib 4 none 0 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data (place_malloc_run_state.pc code 64) 0x48 (by kernel_decide) 5 (.sib 4 none 0 (.d8 0xc)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 65) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 65) (movR32Imm32Effect (π.pc code 65) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movR32Imm32Effect (π.pc code 65) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b11_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 65)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b11_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 66) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 65)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 65)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 66) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 66) (ForAllInputs (DataStorePre (π.pc code 66) (fun s => AddrMode.addr (.base 3 (.d8 0x48)) s ((π.pc code 66) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 66) 0 (.base 3 (.d8 0x48))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b11_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 66)
      [0x48, 0x89, 0x43, 0x48] (o_b11_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 67) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 66) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 66) (fun s => AddrMode.addr (.base 3 (.d8 0x48)) s ((place_malloc_run_state.pc code 66) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 66) 0 (.base 3 (.d8 0x48)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 66) 0 (.base 3 (.d8 0x48))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x48]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 66) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 66) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 67) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b11_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 67) (movR64R64Effect (π.pc code 67) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movR64R64Effect (π.pc code 67) 7 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.nil))

theorem instr_b11_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 67)
      [0x48, 0x89, 0xEF] (o_b11_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 68) := by
  have f3 := (spec_4889EF (place_malloc_run_state.pc code 67)).facts
  have r3 := (spec_4889EF (place_malloc_run_state.pc code 67)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 68) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 68) (ForAllInputs (DataStorePre (π.pc code 68) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 68) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 68) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b11_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 68)
      [0x48, 0x89, 0x44, 0x24, 0x18] (o_b11_4 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 69) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 68) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 68) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place_malloc_run_state.pc code 68) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 68) 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 68) 0 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x18]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 68) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 68) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 69) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b11 (π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.out (π.pc code 69) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 70)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 69) (ForAllInputs (DataPushPre (π.pc code 69))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 70)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 70⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 69)
      [0xE8, 0xC4, 0x49, 0x00, 0x00] (t_b11 place_malloc_run_state) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 69) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 69))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 70))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 69) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 70)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xC4, 0x49, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 69) 0x49c4 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 69) 0x49c4 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 63) (InstrLastInside.out (n := 63) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 65) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 70) (movR64R64Effect (π.pc code 70) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (movR64R64Effect (π.pc code 70) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil))

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place_malloc_run_state.pc code 70)
      [0x48, 0x89, 0xEF] (o_b12_0 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 71) := by
  have f0 := (spec_4889EF (place_malloc_run_state.pc code 70)).facts
  have r0 := (spec_4889EF (place_malloc_run_state.pc code 70)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 71) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 71) (movR32Imm32Effect (π.pc code 71) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (movR32Imm32Effect (π.pc code 71) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b12_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 71)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b12_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 72) := by
  have f1 := (spec_BE04000000 (place_malloc_run_state.pc code 71)).facts
  have r1 := (spec_BE04000000 (place_malloc_run_state.pc code 71)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 72) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.base 3 (.d8 0x50)) s ((π.pc code 72) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 72) 0 (.base 3 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b12_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 72)
      [0x48, 0x89, 0x43, 0x50] (o_b12_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 73) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 72) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 72) (fun s => AddrMode.addr (.base 3 (.d8 0x50)) s ((place_malloc_run_state.pc code 72) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 72) 0 (.base 3 (.d8 0x50)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 72) 0 (.base 3 (.d8 0x50))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x50]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 72) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 72) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 73) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 73) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 73) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b12_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 73)
      [0x48, 0x89, 0x44, 0x24, 0x10] (o_b12_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 74) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 73) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 73) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_malloc_run_state.pc code 73) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 73) 0 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 73) 0 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x10]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 73) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 73) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 74) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b12 (π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.out (π.pc code 74) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 75)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 74) (ForAllInputs (DataPushPre (π.pc code 74))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 75)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 75⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_malloc_run_state ctx (ir place_malloc_run_state)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 74)
      [0xE8, 0xAE, 0x49, 0x00, 0x00] (t_b12 place_malloc_run_state) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 74) (ForAllInputs (DataPushPre (place_malloc_run_state.pc code 74))) (callEffect (fun _ => (place_malloc_run_state.sym "calloc")) (place_malloc_run_state.pc code 75))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_malloc_run_state.pc code 74) (place_malloc_run_state.sym "calloc") (place_malloc_run_state.pc code 75)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xAE, 0x49, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_malloc_run_state.pc code 74) 0x49ae (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_malloc_run_state.pc code 74) 0x49ae (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 61) (InstrLastInside.out (n := 61) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.sym "calloc") f4 r4 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 63) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b13_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 75) (movR32M32Effect (π.pc code 75) 5 (.sib 12 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 12] []) (.reg (.gpr 5))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x18)) s ((π.pc code 75) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 75) 5 (.sib 12 none 0 (.d8 0x18))) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b13_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 13)) (place_malloc_run_state.pc code 75)
      [0x41, 0x8B, 0x6C, 0x24, 0x18] (o_b13_0 place_malloc_run_state)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 76) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 75) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 75) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x18)) s ((place_malloc_run_state.pc code 75) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_malloc_run_state.pc code 75) 5 (.sib 12 none 0 (.d8 0x18)))
      [.gpr 12] [] [.reg 5, .rip] :=
    ((movR32M32Effect_footprint (place_malloc_run_state.pc code 75) 5 (.sib 12 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8B, 0x6C, 0x24, 0x18]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_malloc_run_state.pc code 75) 0x41 (by kernel_decide) 5 (.sib 12 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_malloc_run_state.pc code 75) 0x41 (by kernel_decide) 5 (.sib 12 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 76) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 76) (movR32M32LowEffect (π.pc code 76) 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 76) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 76) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b13_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 76)
      [0x8B, 0x0C, 0x24] (o_b13_1 place_malloc_run_state)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 77) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 76) (ForAllInputs (DataLoadPre (place_malloc_run_state.pc code 76) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_malloc_run_state.pc code 76) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_malloc_run_state.pc code 76) 1 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 1, .rip] :=
    ((movR32M32LowEffect_footprint (place_malloc_run_state.pc code 76) 1 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x0C, 0x24]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_malloc_run_state.pc code 76) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_malloc_run_state.pc code 76) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 77) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 77) (movR32Imm32Effect (π.pc code 77) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR32Imm32Effect (π.pc code 77) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b13_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 77)
      [0xBE, 0x04, 0x00, 0x00, 0x00] (o_b13_2 place_malloc_run_state)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 78) := by
  have f2 := (spec_BE04000000 (place_malloc_run_state.pc code 77)).facts
  have r2 := (spec_BE04000000 (place_malloc_run_state.pc code 77)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 78) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 78) (ForAllInputs (DataStorePre (π.pc code 78) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 78) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 78) 0 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b13_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 78)
      [0x48, 0x89, 0x43, 0x58] (o_b13_3 place_malloc_run_state)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 79) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_malloc_run_state.pc code 78) (ForAllInputs (DataStorePre (place_malloc_run_state.pc code 78) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((place_malloc_run_state.pc code 78) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_malloc_run_state.pc code 78) 0 (.base 3 (.d8 0x58)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_malloc_run_state.pc code 78) 0 (.base 3 (.d8 0x58))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x58]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_malloc_run_state.pc code 78) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_malloc_run_state.pc code 78) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 79) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b13_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b13_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 79)
      [0x49, 0x89, 0xC6] (o_b13_4 place_malloc_run_state)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 62), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_malloc_run_state.pc code 80) := by
  have f4 := (spec_4989C6 (place_malloc_run_state.pc code 79)).facts
  have r4 := (spec_4989C6 (place_malloc_run_state.pc code 79)).run cm blockCode
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 55), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 62), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_malloc_run_state.pc code 80) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.malloc_run_state
