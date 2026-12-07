/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.build_tokenizer

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_build_tokenizer.pc code 0)
      [0x41, 0x57] (o_b0_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 0) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 0))) (pushR64Effect (place_build_tokenizer.pc code 0) 2 15)
      [.gpr 4, .gpr 15] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_build_tokenizer.pc code 0) 2 15).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x57]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_build_tokenizer.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_build_tokenizer.pc code 0) 0x41 0x57 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 1)
      [0x41, 0x56] (o_b0_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 1) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 1))) (pushR64Effect (place_build_tokenizer.pc code 1) 2 14)
      [.gpr 4, .gpr 14] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_build_tokenizer.pc code 1) 2 14).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x56]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_build_tokenizer.pc code 1) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_build_tokenizer.pc code 1) 0x41 0x56 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 2)
      [0x41, 0x55] (o_b0_2 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 2) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 2))) (pushR64Effect (place_build_tokenizer.pc code 2) 2 13)
      [.gpr 4, .gpr 13] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_build_tokenizer.pc code 2) 2 13).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x55]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_build_tokenizer.pc code 2) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_build_tokenizer.pc code 2) 0x41 0x55 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 3)
      [0x4C, 0x63, 0xEA] (o_b0_3 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 3) (fun s => s.RIP = (place_build_tokenizer.pc code 3)) (movsxdR64R32Effect (place_build_tokenizer.pc code 3) 3 13 2)
      [.gpr 2] [] [.reg 13, .rip] :=
    ((movsxdR64R32Effect_footprint (place_build_tokenizer.pc code 3) 3 13 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x63, 0xEA]) f3
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_build_tokenizer.pc code 3) 0x4c (by kernel_decide) 0xea (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_build_tokenizer.pc code 3) 0x4c (by kernel_decide) 0xea (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 4)
      [0x41, 0x54] (o_b0_4 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 4) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 4))) (pushR64Effect (place_build_tokenizer.pc code 4) 2 12)
      [.gpr 4, .gpr 12] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_build_tokenizer.pc code 4) 2 12).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x54]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data (place_build_tokenizer.pc code 4) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data (place_build_tokenizer.pc code 4) 0x41 0x54 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 15 13) (EffectPart.reads (.reg (.gpr 15)) [.gpr 13] []) (.reg (.gpr 15))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 15 13) (Reg.operands [.gpr 13] [])) #v[61]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 5)
      [0x4D, 0x89, 0xEF] (o_b0_5 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 5) (fun s => s.RIP = (place_build_tokenizer.pc code 5)) (movR64R64Effect (place_build_tokenizer.pc code 5) 15 13)
      [.gpr 13] [] [.reg 15, .rip] :=
    ((movR64R64Effect_footprint (place_build_tokenizer.pc code 5) 15 13).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x89, 0xEF]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_build_tokenizer.pc code 5) 0x4d 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_build_tokenizer.pc code 5) 0x4d 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 6)
      [0x55] (o_b0_6 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 6) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 6))) (pushR64Effect (place_build_tokenizer.pc code 6) 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_build_tokenizer.pc code 6) 1 5).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x55]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place_build_tokenizer.pc code 6) 0x55 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place_build_tokenizer.pc code 6) 0x55 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 7)
      [0x48, 0x89, 0xFD] (o_b0_7 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 7) (fun s => s.RIP = (place_build_tokenizer.pc code 7)) (movR64R64Effect (place_build_tokenizer.pc code 7) 5 7)
      [.gpr 7] [] [.reg 5, .rip] :=
    ((movR64R64Effect_footprint (place_build_tokenizer.pc code 7) 5 7).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xFD]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_build_tokenizer.pc code 7) 0x48 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_build_tokenizer.pc code 7) 0x48 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.nil))

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 8)
      [0x53] (o_b0_8 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 8) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 8))) (pushR64Effect (place_build_tokenizer.pc code 8) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place_build_tokenizer.pc code 8) 1 3).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x53]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place_build_tokenizer.pc code 8) 0x53 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place_build_tokenizer.pc code 8) 0x53 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b0_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 9)
      [0x48, 0x89, 0xF3] (o_b0_9 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 10) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 9) (fun s => s.RIP = (place_build_tokenizer.pc code 9)) (movR64R64Effect (place_build_tokenizer.pc code 9) 3 6)
      [.gpr 6] [] [.reg 3, .rip] :=
    ((movR64R64Effect_footprint (place_build_tokenizer.pc code 9) 3 6).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xF3]) f9
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_build_tokenizer.pc code 9) 0x48 0xf3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_build_tokenizer.pc code 9) 0x48 0xf3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 10) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 10) (subR64Imm8Effect (π.pc code 10) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm8Effect (π.pc code 10) 4 0x18) (Reg.operands [.gpr 4] [])) #v[71]
    (.nil))

theorem instr_b0_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 10)
      [0x48, 0x83, 0xEC, 0x18] (o_b0_10 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 11) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 10) (fun s => s.RIP = (place_build_tokenizer.pc code 10)) (subR64Imm8Effect (place_build_tokenizer.pc code 10) 4 0x18)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_build_tokenizer.pc code 10) 4 0x18).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x18]) f10
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_build_tokenizer.pc code 10) 0x48 0xec 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_build_tokenizer.pc code 10) 0x48 0xec 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 11) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 78 :=
  .letOp (n := 77) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 11) 13 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 13, .gpr 7] [])) #v[61, 7]
    (.nil)

theorem instr_b0_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 11)
      [0x44, 0x89, 0x6F, 0x18] (o_b0_11 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 12) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 11) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((place_build_tokenizer.pc code 11) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (place_build_tokenizer.pc code 11) 13 (.base 7 (.d8 0x18)))
      [.gpr 13, .gpr 7] [] [.rip] :=
    ((movM32R32Effect_footprint (place_build_tokenizer.pc code 11) 13 (.base 7 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x6F, 0x18]) f11
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data (place_build_tokenizer.pc code 11) 0x44 (by kernel_decide) 5 (.base 7 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data (place_build_tokenizer.pc code 11) 0x44 (by kernel_decide) 5 (.base 7 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 77) (InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 12) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 80 :=
  .letOp (n := 78) (.out (π.pc code 12) (leaR64Effect (π.pc code 12) 7 (.abs (some 13) 3 0x0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 79) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR64Effect (π.pc code 12) 7 (.abs (some 13) 3 0x0)) (Reg.operands [.gpr 13] [])) #v[61]
    (.nil))

theorem instr_b0_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 12)
      [0x4A, 0x8D, 0x3C, 0xED, 0x00, 0x00, 0x00, 0x00] (o_b0_12 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 13) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 12) (fun s => s.RIP = (place_build_tokenizer.pc code 12)) (leaR64Effect (place_build_tokenizer.pc code 12) 7 (.abs (some 13) 3 0x0))
      [.gpr 13] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place_build_tokenizer.pc code 12) 7 (.abs (some 13) 3 0x0)).facts pre_rip)
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4A, 0x8D, 0x3C, 0xED, 0x00, 0x00, 0x00, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_build_tokenizer.pc code 12) 0x4a (by kernel_decide) 7 (.abs (some 13) 3 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_build_tokenizer.pc code 12) 0x4a (by kernel_decide) 7 (.abs (some 13) 3 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f12 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 13) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 80 82 :=
  .letOp (n := 80) (.out (π.pc code 13) (shlR64Effect (π.pc code 13) 4 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[61]
    (.letOp (n := 81) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (shlR64Effect (π.pc code 13) 4 13 2) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.nil))

theorem instr_b0_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 13)
      [0x49, 0xC1, 0xE5, 0x02] (o_b0_13 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 80), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 14) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 13) (fun s => s.RIP = (place_build_tokenizer.pc code 13)) (shlR64Effect (place_build_tokenizer.pc code 13) 4 13 2)
      [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 13, .flags, .rip] :=
    ((shlR64Effect_footprint (place_build_tokenizer.pc code 13) 4 13 2).facts pre_rip)
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xC1, 0xE5, 0x02]) f13
    (fun tsc pf => (StepEffectAt.of_model (shl_r64_imm8_effect_step (place_build_tokenizer.pc code 13) 0x49 0xe5 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r64_imm8_effect_exact (place_build_tokenizer.pc code 13) 0x49 0xe5 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 80) (InstrInsideOn.out (n := 80) f13 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 80), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 14) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 82 :=
  .letOp (n := 82) (.out (π.pc code 14) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 83) (.exec (π.pc code 14) (ForAllInputs (DataPushPre (π.pc code 14))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 15)) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 84) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 73), (4, 82), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 80), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 84) }))))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 82) engineMachine cm blockCode (ReachedV engineMachine cm code place_build_tokenizer ctx (ir place_build_tokenizer)) rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 80), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 14)
      [0xE8, 0x8E, 0x21, 0x00, 0x00] (t_b0 place_build_tokenizer) := by
  have f14 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 14) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 14))) (callEffect (fun _ => (place_build_tokenizer.sym "malloc")) (place_build_tokenizer.pc code 15))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_build_tokenizer.pc code 14) (place_build_tokenizer.sym "malloc") (place_build_tokenizer.pc code 15)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r14 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x8E, 0x21, 0x00, 0x00]) f14
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_build_tokenizer.pc code 14) 0x218e (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_build_tokenizer.pc code 14) 0x218e (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 82) (InstrLastInside.out (n := 82) f14 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 83) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 73), (4, 82), (5, 69), (6, 6), (7, 78), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 80), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.sym "malloc") f14 r14 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 84) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_build_tokenizer.pc code 15)
      [0x4C, 0x89, 0xEF] (o_b1_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 16) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 15) (fun s => s.RIP = (place_build_tokenizer.pc code 15)) (movR64R64Effect (place_build_tokenizer.pc code 15) 7 13)
      [.gpr 13] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_build_tokenizer.pc code 15) 7 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xEF]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_build_tokenizer.pc code 15) 0x4c 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_build_tokenizer.pc code 15) 0x4c 0xef (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 16) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 16) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.nil)

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 16)
      [0x48, 0x89, 0x45, 0x00] (o_b1_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 17) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 16) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 16) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((place_build_tokenizer.pc code 16) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_build_tokenizer.pc code 16) 0 (.base 5 (.d8 0x0)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_build_tokenizer.pc code 16) 0 (.base 5 (.d8 0x0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x45, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_build_tokenizer.pc code 16) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_build_tokenizer.pc code 16) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 17) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 60) }))))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_build_tokenizer ctx (ir place_build_tokenizer)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 17)
      [0xE8, 0x82, 0x21, 0x00, 0x00] (t_b1 place_build_tokenizer) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 17) (ForAllInputs (DataPushPre (place_build_tokenizer.pc code 17))) (callEffect (fun _ => (place_build_tokenizer.sym "malloc")) (place_build_tokenizer.pc code 18))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_build_tokenizer.pc code 17) (place_build_tokenizer.sym "malloc") (place_build_tokenizer.pc code 18)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x82, 0x21, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_build_tokenizer.pc code 17) 0x2182 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_build_tokenizer.pc code 17) 0x2182 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.sym "malloc") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 60) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 18) (movdqaXmmM128Effect (π.pc code 18) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataAlignedLoadPre (π.pc code 18) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 18) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 18) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_build_tokenizer.pc code 18)
      [0x66, 0x0F, 0x6F, 0x05, 0x8D, 0xF2, 0x00, 0x00] (o_b2_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 19) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 18) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 18) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 2)) s ((place_build_tokenizer.pc code 18) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 18) 8 0 (.rip (place_build_tokenizer.rel32 code 2)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 18) 8 0 (.rip (place_build_tokenizer.rel32 code 2))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x8D, 0xF2, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 18) 0 (.rip (place_build_tokenizer.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 18) 0 (.rip (place_build_tokenizer.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 19) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 6 0x413010) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 6 0x413010) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 19)
      [0xBE, 0x10, 0x30, 0x41, 0x00] (o_b2_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 20) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 19) (fun s => s.RIP = (place_build_tokenizer.pc code 19)) (movR32Imm32Effect (place_build_tokenizer.pc code 19) 5 6 0x413010)
      [] [] [.reg 6, .rip] :=
    ((movR32Imm32Effect_footprint (place_build_tokenizer.pc code 19) 5 6 0x413010).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x10, 0x30, 0x41, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_build_tokenizer.pc code 19) 0xbe (by kernel_decide) 0x413010) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_build_tokenizer.pc code 19) 0xbe (by kernel_decide) 0x413010) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 20) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b2_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 20)
      [0x48, 0x89, 0xDF] (o_b2_2 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 21) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 20) (fun s => s.RIP = (place_build_tokenizer.pc code 20)) (movR64R64Effect (place_build_tokenizer.pc code 20) 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_build_tokenizer.pc code 20) 7 3).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDF]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_build_tokenizer.pc code 20) 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_build_tokenizer.pc code 20) 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 21) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 21) 0 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.nil)

theorem instr_b2_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 21)
      [0x48, 0x89, 0x45, 0x08] (o_b2_3 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 22) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 21) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 21) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((place_build_tokenizer.pc code 21) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_build_tokenizer.pc code 21) 0 (.base 5 (.d8 0x8)))
      [.gpr 0, .gpr 5] [] [.rip] :=
    ((movM64R64Effect_footprint (place_build_tokenizer.pc code 21) 0 (.base 5 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x45, 0x08]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_build_tokenizer.pc code 21) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_build_tokenizer.pc code 21) 0x48 (by kernel_decide) 0 (.base 5 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 22) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 22) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 22) 4 0 (.base 5 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b2_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 22)
      [0x0F, 0x11, 0x45, 0x20] (o_b2_4 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 23) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 22) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 22) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((place_build_tokenizer.pc code 22) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 22) 4 0 (.base 5 (.d8 0x20)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 22) 4 0 (.base 5 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x45, 0x20]) f4
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 22) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 22) 0 (.base 5 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 23) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 23) (movdqaXmmM128Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 23) (ForAllInputs (DataAlignedLoadPre (π.pc code 23) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 23) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 23)
      [0x66, 0x0F, 0x6F, 0x05, 0x85, 0xF2, 0x00, 0x00] (o_b2_5 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 24) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 23) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 23) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 3)) s ((place_build_tokenizer.pc code 23) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 23) 8 0 (.rip (place_build_tokenizer.rel32 code 3)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 23) 8 0 (.rip (place_build_tokenizer.rel32 code 3))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x85, 0xF2, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 23) 0 (.rip (place_build_tokenizer.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 23) 0 (.rip (place_build_tokenizer.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 24) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 24) (.base 5 (.d8 0x10)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b2_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 24)
      [0x48, 0xC7, 0x45, 0x10, 0x00, 0x00, 0x00, 0x00] (o_b2_6 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 25) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 24) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 24) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((place_build_tokenizer.pc code 24) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (place_build_tokenizer.pc code 24) (.base 5 (.d8 0x10)) 0x0)
      [.gpr 5] [] [.rip] :=
    ((movM64Imm32Effect_footprint (place_build_tokenizer.pc code 24) (.base 5 (.d8 0x10)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x45, 0x10, 0x00, 0x00, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_build_tokenizer.pc code 24) 0x48 (by kernel_decide) (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_build_tokenizer.pc code 24) 0x48 (by kernel_decide) (.base 5 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 25) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.base 5 (.d8 0x30)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 25) 4 0 (.base 5 (.d8 0x30))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[63, 5]
    (.nil)

theorem instr_b2_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 25)
      [0x0F, 0x11, 0x45, 0x30] (o_b2_7 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 26) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 25) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 25) (fun s => AddrMode.addr (.base 5 (.d8 0x30)) s ((place_build_tokenizer.pc code 25) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 25) 4 0 (.base 5 (.d8 0x30)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 25) 4 0 (.base 5 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x45, 0x30]) f7
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 25) 0 (.base 5 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 25) 0 (.base 5 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 26) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 26) (movdqaXmmM128Effect (π.pc code 26) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 26) (ForAllInputs (DataAlignedLoadPre (π.pc code 26) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 26) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 26) 8 0 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 26)
      [0x66, 0x0F, 0x6F, 0x05, 0x81, 0xF2, 0x00, 0x00] (o_b2_8 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 27) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 26) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 26) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 4)) s ((place_build_tokenizer.pc code 26) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 26) 8 0 (.rip (place_build_tokenizer.rel32 code 4)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 26) 8 0 (.rip (place_build_tokenizer.rel32 code 4))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x81, 0xF2, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 26) 0 (.rip (place_build_tokenizer.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 26) 0 (.rip (place_build_tokenizer.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 27) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 5 (.d8 0x40)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 27) 4 0 (.base 5 (.d8 0x40))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.nil)

theorem instr_b2_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 27)
      [0x0F, 0x11, 0x45, 0x40] (o_b2_9 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 28) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 27) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 27) (fun s => AddrMode.addr (.base 5 (.d8 0x40)) s ((place_build_tokenizer.pc code 27) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 27) 4 0 (.base 5 (.d8 0x40)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 27) 4 0 (.base 5 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x45, 0x40]) f9
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 27) 0 (.base 5 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 27) 0 (.base 5 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 28) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 28) (movdqaXmmM128Effect (π.pc code 28) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 28) (ForAllInputs (DataAlignedLoadPre (π.pc code 28) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 28) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 28) 8 0 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 28)
      [0x66, 0x0F, 0x6F, 0x05, 0x85, 0xF2, 0x00, 0x00] (o_b2_10 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 29) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 28) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 28) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 5)) s ((place_build_tokenizer.pc code 28) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 28) 8 0 (.rip (place_build_tokenizer.rel32 code 5)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 28) 8 0 (.rip (place_build_tokenizer.rel32 code 5))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x85, 0xF2, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 28) 0 (.rip (place_build_tokenizer.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 28) 0 (.rip (place_build_tokenizer.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 29) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 5 (.d8 0x50)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 29) 4 0 (.base 5 (.d8 0x50))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.nil)

theorem instr_b2_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 29)
      [0x0F, 0x11, 0x45, 0x50] (o_b2_11 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 30) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 29) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 29) (fun s => AddrMode.addr (.base 5 (.d8 0x50)) s ((place_build_tokenizer.pc code 29) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 29) 4 0 (.base 5 (.d8 0x50)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 29) 4 0 (.base 5 (.d8 0x50))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x45, 0x50]) f11
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 29) 0 (.base 5 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 29) 0 (.base 5 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 30) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 30) (movdqaXmmM128Effect (π.pc code 30) 8 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 30) (ForAllInputs (DataAlignedLoadPre (π.pc code 30) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 30) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 30) 8 0 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 30)
      [0x66, 0x0F, 0x6F, 0x05, 0x89, 0xF2, 0x00, 0x00] (o_b2_12 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 31) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 30) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 30) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 6)) s ((place_build_tokenizer.pc code 30) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 30) 8 0 (.rip (place_build_tokenizer.rel32 code 6)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 30) 8 0 (.rip (place_build_tokenizer.rel32 code 6))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x89, 0xF2, 0x00, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 30) 0 (.rip (place_build_tokenizer.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 30) 0 (.rip (place_build_tokenizer.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f12 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 31) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 5 (.d8 0x60)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 31) 4 0 (.base 5 (.d8 0x60))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_build_tokenizer ctx (ir place_build_tokenizer)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 31)
      [0x0F, 0x11, 0x45, 0x60] (t_b2 place_build_tokenizer) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 31) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 31) (fun s => AddrMode.addr (.base 5 (.d8 0x60)) s ((place_build_tokenizer.pc code 31) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 31) 4 0 (.base 5 (.d8 0x60)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 31) 4 0 (.base 5 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x45, 0x60]) f13
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 31) 0 (.base 5 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 31) 0 (.base 5 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 75) (InstrLastInside.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_build_tokenizer.pc code 32)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 76) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 32) (movdqaXmmM128Effect (π.pc code 32) 8 0 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 32) (ForAllInputs (DataAlignedLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 32) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 32) 8 0 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_build_tokenizer.pc code 32)
      [0x66, 0x0F, 0x6F, 0x05, 0x8D, 0xF2, 0x00, 0x00] (o_b3_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 33) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 32) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 32) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 7)) s ((place_build_tokenizer.pc code 32) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 32) 8 0 (.rip (place_build_tokenizer.rel32 code 7)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 32) 8 0 (.rip (place_build_tokenizer.rel32 code 7))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x8D, 0xF2, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 32) 0 (.rip (place_build_tokenizer.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 32) 0 (.rip (place_build_tokenizer.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 33) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.base 5 (.d8 0x70)) s ((π.pc code 33) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 33) 4 0 (.base 5 (.d8 0x70))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 33)
      [0x0F, 0x11, 0x45, 0x70] (o_b3_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 34) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 33) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 33) (fun s => AddrMode.addr (.base 5 (.d8 0x70)) s ((place_build_tokenizer.pc code 33) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 33) 4 0 (.base 5 (.d8 0x70)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 33) 4 0 (.base 5 (.d8 0x70))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x45, 0x70]) f1
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 33) 0 (.base 5 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 33) 0 (.base 5 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 34) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 34) (movdqaXmmM128Effect (π.pc code 34) 8 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 34) (ForAllInputs (DataAlignedLoadPre (π.pc code 34) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 34) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 34) 8 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 34)
      [0x66, 0x0F, 0x6F, 0x05, 0x91, 0xF2, 0x00, 0x00] (o_b3_2 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 35) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 34) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 34) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 8)) s ((place_build_tokenizer.pc code 34) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 34) 8 0 (.rip (place_build_tokenizer.rel32 code 8)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 34) 8 0 (.rip (place_build_tokenizer.rel32 code 8))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x91, 0xF2, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 34) 0 (.rip (place_build_tokenizer.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 34) 0 (.rip (place_build_tokenizer.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 35) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.base 5 (.d32 0x80)) s ((π.pc code 35) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 35) 7 0 (.base 5 (.d32 0x80))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.nil)

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 35)
      [0x0F, 0x11, 0x85, 0x80, 0x00, 0x00, 0x00] (o_b3_3 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 36) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 35) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 35) (fun s => AddrMode.addr (.base 5 (.d32 0x80)) s ((place_build_tokenizer.pc code 35) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 35) 7 0 (.base 5 (.d32 0x80)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 35) 7 0 (.base 5 (.d32 0x80))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x80, 0x00, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 35) 0 (.base 5 (.d32 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 35) 0 (.base 5 (.d32 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 36) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 36) (movdqaXmmM128Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 36) (ForAllInputs (DataAlignedLoadPre (π.pc code 36) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 36) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 36)
      [0x66, 0x0F, 0x6F, 0x05, 0x92, 0xF2, 0x00, 0x00] (o_b3_4 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 37) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 36) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 36) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 9)) s ((place_build_tokenizer.pc code 36) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 36) 8 0 (.rip (place_build_tokenizer.rel32 code 9)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 36) 8 0 (.rip (place_build_tokenizer.rel32 code 9))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x92, 0xF2, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 36) 0 (.rip (place_build_tokenizer.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 36) 0 (.rip (place_build_tokenizer.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 37) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.base 5 (.d32 0x90)) s ((π.pc code 37) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 37) 7 0 (.base 5 (.d32 0x90))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b3_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 37)
      [0x0F, 0x11, 0x85, 0x90, 0x00, 0x00, 0x00] (o_b3_5 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 38) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 37) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 37) (fun s => AddrMode.addr (.base 5 (.d32 0x90)) s ((place_build_tokenizer.pc code 37) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 37) 7 0 (.base 5 (.d32 0x90)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 37) 7 0 (.base 5 (.d32 0x90))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x90, 0x00, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 37) 0 (.base 5 (.d32 0x90)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 37) 0 (.base 5 (.d32 0x90)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 38) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 38) (movdqaXmmM128Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 38) (ForAllInputs (DataAlignedLoadPre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 38)
      [0x66, 0x0F, 0x6F, 0x05, 0x93, 0xF2, 0x00, 0x00] (o_b3_6 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 39) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 38) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 38) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 10)) s ((place_build_tokenizer.pc code 38) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 38) 8 0 (.rip (place_build_tokenizer.rel32 code 10)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 38) 8 0 (.rip (place_build_tokenizer.rel32 code 10))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x93, 0xF2, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 38) 0 (.rip (place_build_tokenizer.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 38) 0 (.rip (place_build_tokenizer.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f6 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 39) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 5 (.d32 0xa0)) s ((π.pc code 39) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 39) 7 0 (.base 5 (.d32 0xa0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.nil)

theorem instr_b3_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 39)
      [0x0F, 0x11, 0x85, 0xA0, 0x00, 0x00, 0x00] (o_b3_7 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 40) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 39) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 39) (fun s => AddrMode.addr (.base 5 (.d32 0xa0)) s ((place_build_tokenizer.pc code 39) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 39) 7 0 (.base 5 (.d32 0xa0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 39) 7 0 (.base 5 (.d32 0xa0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xA0, 0x00, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 39) 0 (.base 5 (.d32 0xa0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 39) 0 (.base 5 (.d32 0xa0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 40) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 40) (movdqaXmmM128Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 40) (ForAllInputs (DataAlignedLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 11))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 40)
      [0x66, 0x0F, 0x6F, 0x05, 0x94, 0xF2, 0x00, 0x00] (o_b3_8 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 41) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 40) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 40) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 11)) s ((place_build_tokenizer.pc code 40) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 40) 8 0 (.rip (place_build_tokenizer.rel32 code 11)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 40) 8 0 (.rip (place_build_tokenizer.rel32 code 11))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x94, 0xF2, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 40) 0 (.rip (place_build_tokenizer.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 40) 0 (.rip (place_build_tokenizer.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 41) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 5 (.d32 0xb0)) s ((π.pc code 41) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 41) 7 0 (.base 5 (.d32 0xb0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.nil)

theorem instr_b3_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 41)
      [0x0F, 0x11, 0x85, 0xB0, 0x00, 0x00, 0x00] (o_b3_9 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 42) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 41) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 41) (fun s => AddrMode.addr (.base 5 (.d32 0xb0)) s ((place_build_tokenizer.pc code 41) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 41) 7 0 (.base 5 (.d32 0xb0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 41) 7 0 (.base 5 (.d32 0xb0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xB0, 0x00, 0x00, 0x00]) f9
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 41) 0 (.base 5 (.d32 0xb0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 41) 0 (.base 5 (.d32 0xb0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 42) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 42) (movdqaXmmM128Effect (π.pc code 42) 8 0 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 42) (ForAllInputs (DataAlignedLoadPre (π.pc code 42) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 42) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 42) 8 0 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 42)
      [0x66, 0x0F, 0x6F, 0x05, 0x95, 0xF2, 0x00, 0x00] (o_b3_10 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 43) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 42) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 42) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 12)) s ((place_build_tokenizer.pc code 42) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 42) 8 0 (.rip (place_build_tokenizer.rel32 code 12)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 42) 8 0 (.rip (place_build_tokenizer.rel32 code 12))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x95, 0xF2, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 42) 0 (.rip (place_build_tokenizer.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 42) 0 (.rip (place_build_tokenizer.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 43) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.base 5 (.d32 0xc0)) s ((π.pc code 43) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 43) 7 0 (.base 5 (.d32 0xc0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.nil)

theorem instr_b3_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 43)
      [0x0F, 0x11, 0x85, 0xC0, 0x00, 0x00, 0x00] (o_b3_11 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 44) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 43) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 43) (fun s => AddrMode.addr (.base 5 (.d32 0xc0)) s ((place_build_tokenizer.pc code 43) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 43) 7 0 (.base 5 (.d32 0xc0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 43) 7 0 (.base 5 (.d32 0xc0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xC0, 0x00, 0x00, 0x00]) f11
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 43) 0 (.base 5 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 43) 0 (.base 5 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 44) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 44) (movdqaXmmM128Effect (π.pc code 44) 8 0 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 44) (ForAllInputs (DataAlignedLoadPre (π.pc code 44) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 44) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 44) 8 0 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 44)
      [0x66, 0x0F, 0x6F, 0x05, 0x96, 0xF2, 0x00, 0x00] (o_b3_12 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 45) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 44) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 44) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 13)) s ((place_build_tokenizer.pc code 44) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 44) 8 0 (.rip (place_build_tokenizer.rel32 code 13)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 44) 8 0 (.rip (place_build_tokenizer.rel32 code 13))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x96, 0xF2, 0x00, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 44) 0 (.rip (place_build_tokenizer.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 44) 0 (.rip (place_build_tokenizer.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f12 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 45) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.base 5 (.d32 0xd0)) s ((π.pc code 45) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 45) 7 0 (.base 5 (.d32 0xd0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_build_tokenizer ctx (ir place_build_tokenizer)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 45)
      [0x0F, 0x11, 0x85, 0xD0, 0x00, 0x00, 0x00] (t_b3 place_build_tokenizer) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 45) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 45) (fun s => AddrMode.addr (.base 5 (.d32 0xd0)) s ((place_build_tokenizer.pc code 45) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 45) 7 0 (.base 5 (.d32 0xd0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 45) 7 0 (.base 5 (.d32 0xd0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xD0, 0x00, 0x00, 0x00]) f13
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 45) 0 (.base 5 (.d32 0xd0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 45) 0 (.base 5 (.d32 0xd0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 75) (InstrLastInside.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_build_tokenizer.pc code 46)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 76) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 46) (movdqaXmmM128Effect (π.pc code 46) 8 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 46) (ForAllInputs (DataAlignedLoadPre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 46) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 46) 8 0 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place_build_tokenizer.pc code 46)
      [0x66, 0x0F, 0x6F, 0x05, 0x97, 0xF2, 0x00, 0x00] (o_b4_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 47) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 46) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 46) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 14)) s ((place_build_tokenizer.pc code 46) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 46) 8 0 (.rip (place_build_tokenizer.rel32 code 14)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 46) 8 0 (.rip (place_build_tokenizer.rel32 code 14))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x97, 0xF2, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 46) 0 (.rip (place_build_tokenizer.rel32 code 14)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 46) 0 (.rip (place_build_tokenizer.rel32 code 14)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 47) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 5 (.d32 0xe0)) s ((π.pc code 47) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 47) 7 0 (.base 5 (.d32 0xe0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 47)
      [0x0F, 0x11, 0x85, 0xE0, 0x00, 0x00, 0x00] (o_b4_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 48) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 47) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 47) (fun s => AddrMode.addr (.base 5 (.d32 0xe0)) s ((place_build_tokenizer.pc code 47) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 47) 7 0 (.base 5 (.d32 0xe0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 47) 7 0 (.base 5 (.d32 0xe0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xE0, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 47) 0 (.base 5 (.d32 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 47) 0 (.base 5 (.d32 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 48) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 48) (movdqaXmmM128Effect (π.pc code 48) 8 0 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 48) (ForAllInputs (DataAlignedLoadPre (π.pc code 48) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 48) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 48) 8 0 (.rip (π.rel32 code 15))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 48)
      [0x66, 0x0F, 0x6F, 0x05, 0x98, 0xF2, 0x00, 0x00] (o_b4_2 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 49) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 48) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 48) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 15)) s ((place_build_tokenizer.pc code 48) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 48) 8 0 (.rip (place_build_tokenizer.rel32 code 15)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 48) 8 0 (.rip (place_build_tokenizer.rel32 code 15))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x98, 0xF2, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 48) 0 (.rip (place_build_tokenizer.rel32 code 15)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 48) 0 (.rip (place_build_tokenizer.rel32 code 15)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 49) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.base 5 (.d32 0xf0)) s ((π.pc code 49) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 49) 7 0 (.base 5 (.d32 0xf0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.nil)

theorem instr_b4_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 49)
      [0x0F, 0x11, 0x85, 0xF0, 0x00, 0x00, 0x00] (o_b4_3 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 50) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 49) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 49) (fun s => AddrMode.addr (.base 5 (.d32 0xf0)) s ((place_build_tokenizer.pc code 49) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 49) 7 0 (.base 5 (.d32 0xf0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 49) 7 0 (.base 5 (.d32 0xf0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xF0, 0x00, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 49) 0 (.base 5 (.d32 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 49) 0 (.base 5 (.d32 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 50) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 50) (movdqaXmmM128Effect (π.pc code 50) 8 0 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 50) (ForAllInputs (DataAlignedLoadPre (π.pc code 50) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 50) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 50) 8 0 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 50)
      [0x66, 0x0F, 0x6F, 0x05, 0x99, 0xF2, 0x00, 0x00] (o_b4_4 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 51) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 50) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 50) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 16)) s ((place_build_tokenizer.pc code 50) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 50) 8 0 (.rip (place_build_tokenizer.rel32 code 16)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 50) 8 0 (.rip (place_build_tokenizer.rel32 code 16))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x99, 0xF2, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 50) 0 (.rip (place_build_tokenizer.rel32 code 16)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 50) 0 (.rip (place_build_tokenizer.rel32 code 16)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 51) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.base 5 (.d32 0x100)) s ((π.pc code 51) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 51) 7 0 (.base 5 (.d32 0x100))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b4_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 51)
      [0x0F, 0x11, 0x85, 0x00, 0x01, 0x00, 0x00] (o_b4_5 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 52) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 51) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 51) (fun s => AddrMode.addr (.base 5 (.d32 0x100)) s ((place_build_tokenizer.pc code 51) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 51) 7 0 (.base 5 (.d32 0x100)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 51) 7 0 (.base 5 (.d32 0x100))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x00, 0x01, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 51) 0 (.base 5 (.d32 0x100)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 51) 0 (.base 5 (.d32 0x100)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 52) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 52) (movdqaXmmM128Effect (π.pc code 52) 8 0 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 52) (ForAllInputs (DataAlignedLoadPre (π.pc code 52) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 52) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 52) 8 0 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 52)
      [0x66, 0x0F, 0x6F, 0x05, 0x9A, 0xF2, 0x00, 0x00] (o_b4_6 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 53) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 52) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 52) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 17)) s ((place_build_tokenizer.pc code 52) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 52) 8 0 (.rip (place_build_tokenizer.rel32 code 17)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 52) 8 0 (.rip (place_build_tokenizer.rel32 code 17))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x9A, 0xF2, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 52) 0 (.rip (place_build_tokenizer.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 52) 0 (.rip (place_build_tokenizer.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f6 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 53) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 5 (.d32 0x110)) s ((π.pc code 53) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 53) 7 0 (.base 5 (.d32 0x110))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.nil)

theorem instr_b4_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 53)
      [0x0F, 0x11, 0x85, 0x10, 0x01, 0x00, 0x00] (o_b4_7 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 54) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 53) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 53) (fun s => AddrMode.addr (.base 5 (.d32 0x110)) s ((place_build_tokenizer.pc code 53) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 53) 7 0 (.base 5 (.d32 0x110)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 53) 7 0 (.base 5 (.d32 0x110))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x10, 0x01, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 53) 0 (.base 5 (.d32 0x110)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 53) 0 (.base 5 (.d32 0x110)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 54) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 54) (movdqaXmmM128Effect (π.pc code 54) 8 0 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 54) (ForAllInputs (DataAlignedLoadPre (π.pc code 54) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 54) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 54) 8 0 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 54)
      [0x66, 0x0F, 0x6F, 0x05, 0x9B, 0xF2, 0x00, 0x00] (o_b4_8 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 55) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 54) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 54) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 18)) s ((place_build_tokenizer.pc code 54) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 54) 8 0 (.rip (place_build_tokenizer.rel32 code 18)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 54) 8 0 (.rip (place_build_tokenizer.rel32 code 18))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x9B, 0xF2, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 54) 0 (.rip (place_build_tokenizer.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 54) 0 (.rip (place_build_tokenizer.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 55) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.base 5 (.d32 0x120)) s ((π.pc code 55) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 55) 7 0 (.base 5 (.d32 0x120))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.nil)

theorem instr_b4_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 55)
      [0x0F, 0x11, 0x85, 0x20, 0x01, 0x00, 0x00] (o_b4_9 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 56) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 55) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 55) (fun s => AddrMode.addr (.base 5 (.d32 0x120)) s ((place_build_tokenizer.pc code 55) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 55) 7 0 (.base 5 (.d32 0x120)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 55) 7 0 (.base 5 (.d32 0x120))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x20, 0x01, 0x00, 0x00]) f9
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 55) 0 (.base 5 (.d32 0x120)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 55) 0 (.base 5 (.d32 0x120)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 56) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 56) (movdqaXmmM128Effect (π.pc code 56) 8 0 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 56) (ForAllInputs (DataAlignedLoadPre (π.pc code 56) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 56) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 56) 8 0 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 56)
      [0x66, 0x0F, 0x6F, 0x05, 0x9C, 0xF2, 0x00, 0x00] (o_b4_10 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 57) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 56) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 56) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 19)) s ((place_build_tokenizer.pc code 56) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 56) 8 0 (.rip (place_build_tokenizer.rel32 code 19)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 56) 8 0 (.rip (place_build_tokenizer.rel32 code 19))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x9C, 0xF2, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 56) 0 (.rip (place_build_tokenizer.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 56) 0 (.rip (place_build_tokenizer.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 57) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 57) (ForAllInputs (DataStorePre (π.pc code 57) (fun s => AddrMode.addr (.base 5 (.d32 0x130)) s ((π.pc code 57) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 57) 7 0 (.base 5 (.d32 0x130))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.nil)

theorem instr_b4_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 57)
      [0x0F, 0x11, 0x85, 0x30, 0x01, 0x00, 0x00] (o_b4_11 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 58) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 57) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 57) (fun s => AddrMode.addr (.base 5 (.d32 0x130)) s ((place_build_tokenizer.pc code 57) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 57) 7 0 (.base 5 (.d32 0x130)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 57) 7 0 (.base 5 (.d32 0x130))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x30, 0x01, 0x00, 0x00]) f11
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 57) 0 (.base 5 (.d32 0x130)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 57) 0 (.base 5 (.d32 0x130)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 58) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b4_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 58) (movdqaXmmM128Effect (π.pc code 58) 8 0 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 58) (ForAllInputs (DataAlignedLoadPre (π.pc code 58) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 58) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 58) 8 0 (.rip (π.rel32 code 20))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 58)
      [0x66, 0x0F, 0x6F, 0x05, 0x9D, 0xF2, 0x00, 0x00] (o_b4_12 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 59) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 58) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 58) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 20)) s ((place_build_tokenizer.pc code 58) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 58) 8 0 (.rip (place_build_tokenizer.rel32 code 20)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 58) 8 0 (.rip (place_build_tokenizer.rel32 code 20))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x9D, 0xF2, 0x00, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 58) 0 (.rip (place_build_tokenizer.rel32 code 20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 58) 0 (.rip (place_build_tokenizer.rel32 code 20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f12 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 59) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 5 (.d32 0x140)) s ((π.pc code 59) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 59) 7 0 (.base 5 (.d32 0x140))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_build_tokenizer ctx (ir place_build_tokenizer)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 59)
      [0x0F, 0x11, 0x85, 0x40, 0x01, 0x00, 0x00] (t_b4 place_build_tokenizer) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 59) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 59) (fun s => AddrMode.addr (.base 5 (.d32 0x140)) s ((place_build_tokenizer.pc code 59) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 59) 7 0 (.base 5 (.d32 0x140)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 59) 7 0 (.base 5 (.d32 0x140))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x40, 0x01, 0x00, 0x00]) f13
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 59) 0 (.base 5 (.d32 0x140)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 59) 0 (.base 5 (.d32 0x140)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 75) (InstrLastInside.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_build_tokenizer.pc code 60)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 76) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 60) (movdqaXmmM128Effect (π.pc code 60) 8 0 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 60) (ForAllInputs (DataAlignedLoadPre (π.pc code 60) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 60) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 60) 8 0 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_build_tokenizer.pc code 60)
      [0x66, 0x0F, 0x6F, 0x05, 0x9E, 0xF2, 0x00, 0x00] (o_b5_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 61) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 60) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 60) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 21)) s ((place_build_tokenizer.pc code 60) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 60) 8 0 (.rip (place_build_tokenizer.rel32 code 21)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 60) 8 0 (.rip (place_build_tokenizer.rel32 code 21))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x9E, 0xF2, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 60) 0 (.rip (place_build_tokenizer.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 60) 0 (.rip (place_build_tokenizer.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 61) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.base 5 (.d32 0x150)) s ((π.pc code 61) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 61) 7 0 (.base 5 (.d32 0x150))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 61)
      [0x0F, 0x11, 0x85, 0x50, 0x01, 0x00, 0x00] (o_b5_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 62) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 61) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 61) (fun s => AddrMode.addr (.base 5 (.d32 0x150)) s ((place_build_tokenizer.pc code 61) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 61) 7 0 (.base 5 (.d32 0x150)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 61) 7 0 (.base 5 (.d32 0x150))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x50, 0x01, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 61) 0 (.base 5 (.d32 0x150)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 61) 0 (.base 5 (.d32 0x150)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 62) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 62) (movdqaXmmM128Effect (π.pc code 62) 8 0 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 62) (ForAllInputs (DataAlignedLoadPre (π.pc code 62) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 62) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 62) 8 0 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 62)
      [0x66, 0x0F, 0x6F, 0x05, 0x9F, 0xF2, 0x00, 0x00] (o_b5_2 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 63) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 62) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 62) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 22)) s ((place_build_tokenizer.pc code 62) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 62) 8 0 (.rip (place_build_tokenizer.rel32 code 22)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 62) 8 0 (.rip (place_build_tokenizer.rel32 code 22))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0x9F, 0xF2, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 62) 0 (.rip (place_build_tokenizer.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 62) 0 (.rip (place_build_tokenizer.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 63) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 63) (ForAllInputs (DataStorePre (π.pc code 63) (fun s => AddrMode.addr (.base 5 (.d32 0x160)) s ((π.pc code 63) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 63) 7 0 (.base 5 (.d32 0x160))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.nil)

theorem instr_b5_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 63)
      [0x0F, 0x11, 0x85, 0x60, 0x01, 0x00, 0x00] (o_b5_3 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 64) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 63) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 63) (fun s => AddrMode.addr (.base 5 (.d32 0x160)) s ((place_build_tokenizer.pc code 63) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 63) 7 0 (.base 5 (.d32 0x160)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 63) 7 0 (.base 5 (.d32 0x160))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x60, 0x01, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 63) 0 (.base 5 (.d32 0x160)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 63) 0 (.base 5 (.d32 0x160)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 64) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 64) (movdqaXmmM128Effect (π.pc code 64) 8 0 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 64) (ForAllInputs (DataAlignedLoadPre (π.pc code 64) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 64) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 64) 8 0 (.rip (π.rel32 code 23))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 64)
      [0x66, 0x0F, 0x6F, 0x05, 0xA0, 0xF2, 0x00, 0x00] (o_b5_4 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 65) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 64) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 64) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 23)) s ((place_build_tokenizer.pc code 64) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 64) 8 0 (.rip (place_build_tokenizer.rel32 code 23)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 64) 8 0 (.rip (place_build_tokenizer.rel32 code 23))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA0, 0xF2, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 64) 0 (.rip (place_build_tokenizer.rel32 code 23)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 64) 0 (.rip (place_build_tokenizer.rel32 code 23)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 65) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 65) (ForAllInputs (DataStorePre (π.pc code 65) (fun s => AddrMode.addr (.base 5 (.d32 0x170)) s ((π.pc code 65) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 65) 7 0 (.base 5 (.d32 0x170))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b5_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 65)
      [0x0F, 0x11, 0x85, 0x70, 0x01, 0x00, 0x00] (o_b5_5 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 66) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 65) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 65) (fun s => AddrMode.addr (.base 5 (.d32 0x170)) s ((place_build_tokenizer.pc code 65) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 65) 7 0 (.base 5 (.d32 0x170)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 65) 7 0 (.base 5 (.d32 0x170))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x70, 0x01, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 65) 0 (.base 5 (.d32 0x170)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 65) 0 (.base 5 (.d32 0x170)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 66) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 66) (movdqaXmmM128Effect (π.pc code 66) 8 0 (.rip (π.rel32 code 24))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 66) (ForAllInputs (DataAlignedLoadPre (π.pc code 66) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 66) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 66) 8 0 (.rip (π.rel32 code 24))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 66)
      [0x66, 0x0F, 0x6F, 0x05, 0xA1, 0xF2, 0x00, 0x00] (o_b5_6 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 67) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 66) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 66) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 24)) s ((place_build_tokenizer.pc code 66) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 66) 8 0 (.rip (place_build_tokenizer.rel32 code 24)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 66) 8 0 (.rip (place_build_tokenizer.rel32 code 24))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA1, 0xF2, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 66) 0 (.rip (place_build_tokenizer.rel32 code 24)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 66) 0 (.rip (place_build_tokenizer.rel32 code 24)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f6 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 67) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 67) (ForAllInputs (DataStorePre (π.pc code 67) (fun s => AddrMode.addr (.base 5 (.d32 0x180)) s ((π.pc code 67) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 67) 7 0 (.base 5 (.d32 0x180))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[64, 5]
    (.nil)

theorem instr_b5_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 67)
      [0x0F, 0x11, 0x85, 0x80, 0x01, 0x00, 0x00] (o_b5_7 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 68) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 67) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 67) (fun s => AddrMode.addr (.base 5 (.d32 0x180)) s ((place_build_tokenizer.pc code 67) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 67) 7 0 (.base 5 (.d32 0x180)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 67) 7 0 (.base 5 (.d32 0x180))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x80, 0x01, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 67) 0 (.base 5 (.d32 0x180)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 67) 0 (.base 5 (.d32 0x180)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 68) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 68) (movdqaXmmM128Effect (π.pc code 68) 8 0 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 68) (ForAllInputs (DataAlignedLoadPre (π.pc code 68) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 68) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 68) 8 0 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 68)
      [0x66, 0x0F, 0x6F, 0x05, 0xA2, 0xF2, 0x00, 0x00] (o_b5_8 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 69) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 68) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 68) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 25)) s ((place_build_tokenizer.pc code 68) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 68) 8 0 (.rip (place_build_tokenizer.rel32 code 25)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 68) 8 0 (.rip (place_build_tokenizer.rel32 code 25))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA2, 0xF2, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 68) 0 (.rip (place_build_tokenizer.rel32 code 25)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 68) 0 (.rip (place_build_tokenizer.rel32 code 25)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 69) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 69) (ForAllInputs (DataStorePre (π.pc code 69) (fun s => AddrMode.addr (.base 5 (.d32 0x190)) s ((π.pc code 69) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 69) 7 0 (.base 5 (.d32 0x190))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[67, 5]
    (.nil)

theorem instr_b5_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 69)
      [0x0F, 0x11, 0x85, 0x90, 0x01, 0x00, 0x00] (o_b5_9 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 70) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 69) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 69) (fun s => AddrMode.addr (.base 5 (.d32 0x190)) s ((place_build_tokenizer.pc code 69) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 69) 7 0 (.base 5 (.d32 0x190)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 69) 7 0 (.base 5 (.d32 0x190))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0x90, 0x01, 0x00, 0x00]) f9
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 69) 0 (.base 5 (.d32 0x190)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 69) 0 (.base 5 (.d32 0x190)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 70) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 70) (movdqaXmmM128Effect (π.pc code 70) 8 0 (.rip (π.rel32 code 26))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 70) (ForAllInputs (DataAlignedLoadPre (π.pc code 70) (fun s => AddrMode.addr (.rip (π.rel32 code 26)) s ((π.pc code 70) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 70) 8 0 (.rip (π.rel32 code 26))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 70)
      [0x66, 0x0F, 0x6F, 0x05, 0xA3, 0xF2, 0x00, 0x00] (o_b5_10 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 71) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 70) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 70) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 26)) s ((place_build_tokenizer.pc code 70) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 70) 8 0 (.rip (place_build_tokenizer.rel32 code 26)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 70) 8 0 (.rip (place_build_tokenizer.rel32 code 26))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA3, 0xF2, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 70) 0 (.rip (place_build_tokenizer.rel32 code 26)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 70) 0 (.rip (place_build_tokenizer.rel32 code 26)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 71) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.base 5 (.d32 0x1a0)) s ((π.pc code 71) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 71) 7 0 (.base 5 (.d32 0x1a0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[70, 5]
    (.nil)

theorem instr_b5_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 71)
      [0x0F, 0x11, 0x85, 0xA0, 0x01, 0x00, 0x00] (o_b5_11 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 72) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 71) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 71) (fun s => AddrMode.addr (.base 5 (.d32 0x1a0)) s ((place_build_tokenizer.pc code 71) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 71) 7 0 (.base 5 (.d32 0x1a0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 71) 7 0 (.base 5 (.d32 0x1a0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xA0, 0x01, 0x00, 0x00]) f11
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 71) 0 (.base 5 (.d32 0x1a0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 71) 0 (.base 5 (.d32 0x1a0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 72) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b5_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 72) (movdqaXmmM128Effect (π.pc code 72) 8 0 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 72) (ForAllInputs (DataAlignedLoadPre (π.pc code 72) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 72) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 72) 8 0 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 72)
      [0x66, 0x0F, 0x6F, 0x05, 0xA4, 0xF2, 0x00, 0x00] (o_b5_12 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 73) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 72) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 72) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 27)) s ((place_build_tokenizer.pc code 72) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 72) 8 0 (.rip (place_build_tokenizer.rel32 code 27)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 72) 8 0 (.rip (place_build_tokenizer.rel32 code 27))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA4, 0xF2, 0x00, 0x00]) f12
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 72) 0 (.rip (place_build_tokenizer.rel32 code 27)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 72) 0 (.rip (place_build_tokenizer.rel32 code 27)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f12 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 73) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.base 5 (.d32 0x1b0)) s ((π.pc code 73) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 73) 7 0 (.base 5 (.d32 0x1b0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[73, 5]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_build_tokenizer ctx (ir place_build_tokenizer)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 73)
      [0x0F, 0x11, 0x85, 0xB0, 0x01, 0x00, 0x00] (t_b5 place_build_tokenizer) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 73) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 73) (fun s => AddrMode.addr (.base 5 (.d32 0x1b0)) s ((place_build_tokenizer.pc code 73) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 73) 7 0 (.base 5 (.d32 0x1b0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 73) 7 0 (.base 5 (.d32 0x1b0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xB0, 0x01, 0x00, 0x00]) f13
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 73) 0 (.base 5 (.d32 0x1b0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 73) 0 (.base 5 (.d32 0x1b0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 75) (InstrLastInside.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 73), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_build_tokenizer.pc code 74)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 76) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 74) (movdqaXmmM128Effect (π.pc code 74) 8 0 (.rip (π.rel32 code 28))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataAlignedLoadPre (π.pc code 74) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 74) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 74) 8 0 (.rip (π.rel32 code 28))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place_build_tokenizer.pc code 74)
      [0x66, 0x0F, 0x6F, 0x05, 0xA5, 0xF2, 0x00, 0x00] (o_b6_0 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 75) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 74) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 74) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 28)) s ((place_build_tokenizer.pc code 74) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 74) 8 0 (.rip (place_build_tokenizer.rel32 code 28)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 74) 8 0 (.rip (place_build_tokenizer.rel32 code 28))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA5, 0xF2, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 74) 0 (.rip (place_build_tokenizer.rel32 code 28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 74) 0 (.rip (place_build_tokenizer.rel32 code 28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 75) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 75) (ForAllInputs (DataStorePre (π.pc code 75) (fun s => AddrMode.addr (.base 5 (.d32 0x1c0)) s ((π.pc code 75) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 75) 7 0 (.base 5 (.d32 0x1c0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.nil)

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 75)
      [0x0F, 0x11, 0x85, 0xC0, 0x01, 0x00, 0x00] (o_b6_1 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 76) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 75) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 75) (fun s => AddrMode.addr (.base 5 (.d32 0x1c0)) s ((place_build_tokenizer.pc code 75) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 75) 7 0 (.base 5 (.d32 0x1c0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 75) 7 0 (.base 5 (.d32 0x1c0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xC0, 0x01, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 75) 0 (.base 5 (.d32 0x1c0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 75) 0 (.base 5 (.d32 0x1c0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 76) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b6_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 76) (movdqaXmmM128Effect (π.pc code 76) 8 0 (.rip (π.rel32 code 29))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 76) (ForAllInputs (DataAlignedLoadPre (π.pc code 76) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 76) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 76) 8 0 (.rip (π.rel32 code 29))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 76)
      [0x66, 0x0F, 0x6F, 0x05, 0xA6, 0xF2, 0x00, 0x00] (o_b6_2 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 77) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 76) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 76) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 29)) s ((place_build_tokenizer.pc code 76) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 76) 8 0 (.rip (place_build_tokenizer.rel32 code 29)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 76) 8 0 (.rip (place_build_tokenizer.rel32 code 29))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA6, 0xF2, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 76) 0 (.rip (place_build_tokenizer.rel32 code 29)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 76) 0 (.rip (place_build_tokenizer.rel32 code 29)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 77) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.base 5 (.d32 0x1d0)) s ((π.pc code 77) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 77) 7 0 (.base 5 (.d32 0x1d0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[58, 5]
    (.nil)

theorem instr_b6_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 77)
      [0x0F, 0x11, 0x85, 0xD0, 0x01, 0x00, 0x00] (o_b6_3 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 78) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 77) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 77) (fun s => AddrMode.addr (.base 5 (.d32 0x1d0)) s ((place_build_tokenizer.pc code 77) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 77) 7 0 (.base 5 (.d32 0x1d0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 77) 7 0 (.base 5 (.d32 0x1d0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xD0, 0x01, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 77) 0 (.base 5 (.d32 0x1d0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 77) 0 (.base 5 (.d32 0x1d0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 78) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b6_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 78) (movdqaXmmM128Effect (π.pc code 78) 8 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 78) (ForAllInputs (DataAlignedLoadPre (π.pc code 78) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 78) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 78) 8 0 (.rip (π.rel32 code 30))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 78)
      [0x66, 0x0F, 0x6F, 0x05, 0xA7, 0xF2, 0x00, 0x00] (o_b6_4 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 79) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 78) (ForAllInputs (DataAlignedLoadPre (place_build_tokenizer.pc code 78) (fun s => AddrMode.addr (.rip (place_build_tokenizer.rel32 code 30)) s ((place_build_tokenizer.pc code 78) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (place_build_tokenizer.pc code 78) 8 0 (.rip (place_build_tokenizer.rel32 code 30)))
      [] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_build_tokenizer.pc code 78) 8 0 (.rip (place_build_tokenizer.rel32 code 30))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x05, 0xA7, 0xF2, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_build_tokenizer.pc code 78) 0 (.rip (place_build_tokenizer.rel32 code 30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_build_tokenizer.pc code 78) 0 (.rip (place_build_tokenizer.rel32 code 30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 79) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 79) (ForAllInputs (DataStorePre (π.pc code 79) (fun s => AddrMode.addr (.base 5 (.d32 0x1e0)) s ((π.pc code 79) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (π.pc code 79) 7 0 (.base 5 (.d32 0x1e0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[61, 5]
    (.nil)

theorem instr_b6_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 79)
      [0x0F, 0x11, 0x85, 0xE0, 0x01, 0x00, 0x00] (o_b6_5 place_build_tokenizer)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_build_tokenizer.pc code 80) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_build_tokenizer.pc code 79) (ForAllInputs (DataStorePre (place_build_tokenizer.pc code 79) (fun s => AddrMode.addr (.base 5 (.d32 0x1e0)) s ((place_build_tokenizer.pc code 79) + BitVec.ofNat 64 7)) 16)) (movupsM128XmmEffect (place_build_tokenizer.pc code 79) 7 0 (.base 5 (.d32 0x1e0)))
      [.xmm 0, .gpr 5] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_build_tokenizer.pc code 79) 7 0 (.base 5 (.d32 0x1e0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x85, 0xE0, 0x01, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_build_tokenizer.pc code 79) 0 (.base 5 (.d32 0x1e0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_build_tokenizer.pc code 79) 0 (.base 5 (.d32 0x1e0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_build_tokenizer.pc code 80) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

end ProvableZdr.Llama2c.Img.Fn.build_tokenizer
