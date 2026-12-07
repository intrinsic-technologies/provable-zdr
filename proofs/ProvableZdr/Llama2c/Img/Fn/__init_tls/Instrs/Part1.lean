/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__init_tls
import ProvableZdr.Llama2c.Img.Link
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
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__init_tls

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_482B7010 (p : BitVec 64) :
    EngineSpec p [0x48, 0x2B, 0x70, 0x10] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s (p + BitVec.ofNat 64 4)) 8)) (subR64M64Effect p 6 (.base 0 (.d8 0x10)))
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x2B, 0x70, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (sub_r64_m64_effect_step_data p 0x48 (by kernel_decide) 6 (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (sub_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 6 (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64M64Effect_footprint p 6 (.base 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4801D6 (p : BitVec 64) :
    EngineSpec p [0x48, 0x01, 0xD6] (fun s => s.RIP = p) (addR64R64Effect p 6 2)
      [.gpr 6, .gpr 2] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x01, 0xD6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x48 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x48 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 6 2).facts pre_rip)

private theorem spec_4889C7 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC7] (fun s => s.RIP = p) (movR64R64Effect p 7 0)
      [.gpr 0] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 0).facts pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place___init_tls.pc code 0)
      [0x53] (o_b0_0 place___init_tls)
      rmap%[(3, 3), (4, 55), (5, 5), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 0) (ForAllInputs (DataPushPre (place___init_tls.pc code 0))) (pushR64Effect (place___init_tls.pc code 0) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___init_tls.pc code 0) 1 3).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x53]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place___init_tls.pc code 0) 0x53 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place___init_tls.pc code 0) 0x53 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 55), (5, 5), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 55), (5, 5), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 1)
      [0x31, 0xF6] (o_b0_1 place___init_tls)
      rmap%[(3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 1) (fun s => s.RIP = (place___init_tls.pc code 1)) (xorR32R32Effect (place___init_tls.pc code 1) 2 6 6)
      [] [] [.reg 6, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___init_tls.pc code 1) 2 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xF6]) f1
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place___init_tls.pc code 1) 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place___init_tls.pc code 1) 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (xorR32R32Effect (π.pc code 2) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (xorR32R32Effect (π.pc code 2) 3 8 8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 2)
      [0x45, 0x31, 0xC0] (o_b0_2 place___init_tls)
      rmap%[(3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 2) (fun s => s.RIP = (place___init_tls.pc code 2)) (xorR32R32Effect (place___init_tls.pc code 2) 3 8 8)
      [] [] [.reg 8, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___init_tls.pc code 2) 3 8).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC0]) f2
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place___init_tls.pc code 2) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place___init_tls.pc code 2) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x10) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(3, 3), (4, 55), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 3)
      [0x48, 0x83, 0xEC, 0x10] (o_b0_3 place___init_tls)
      rmap%[(3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 3) (fun s => s.RIP = (place___init_tls.pc code 3)) (subR64Imm8Effect (place___init_tls.pc code 3) 4 0x10)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___init_tls.pc code 3) 4 0x10).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x10]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___init_tls.pc code 3) 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___init_tls.pc code 3) 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (movR64M64Effect (π.pc code 4) 10 (.base 7 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 4) 10 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 4)
      [0x4C, 0x8B, 0x57, 0x18] (o_b0_4 place___init_tls)
      rmap%[(3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 4) (ForAllInputs (DataLoadPre (place___init_tls.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((place___init_tls.pc code 4) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___init_tls.pc code 4) 10 (.base 7 (.d8 0x18)))
      [.gpr 7] [] [.reg 10, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 4) 10 (.base 7 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x57, 0x18]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 4) 0x4c (by kernel_decide) 2 (.base 7 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 4) 0x4c (by kernel_decide) 2 (.base 7 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 1 (.base 7 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 5) 1 (.base 7 (.d8 0x28))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 5)
      [0x48, 0x8B, 0x4F, 0x28] (o_b0_5 place___init_tls)
      rmap%[(1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 5) (ForAllInputs (DataLoadPre (place___init_tls.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((place___init_tls.pc code 5) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___init_tls.pc code 5) 1 (.base 7 (.d8 0x28)))
      [.gpr 7] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 5) 1 (.base 7 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4F, 0x28]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 5) 0x48 (by kernel_decide) 1 (.base 7 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 5) 0x48 (by kernel_decide) 1 (.base 7 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 0 10) (Reg.operands [.gpr 10] [])) #v[63]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 6)
      [0x4C, 0x89, 0xD0] (o_b0_6 place___init_tls)
      rmap%[(0, 67), (1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 6) (fun s => s.RIP = (place___init_tls.pc code 6)) (movR64R64Effect (place___init_tls.pc code 6) 0 10)
      [.gpr 10] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place___init_tls.pc code 6) 0 10).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xD0]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___init_tls.pc code 6) 0x4c 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___init_tls.pc code 6) 0x4c 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 67), (1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .terminate (.br ⟨.local 3, RegMap.args [(0, 67), (1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 67), (1, 65), (3, 3), (4, 61), (5, 5), (6, 57), (7, 7), (8, 59), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 7)
      [0xEB, 0x18] (t_b0 place___init_tls) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x18])
    (fun hl => (jmp_rel8_effect_step_data (place___init_tls.pc code 7) 0x18 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___init_tls.pc code 7) 0x18 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 69) r7 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___init_tls.blockAddr code 3) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10] []) (.reg (.gpr 6))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 6 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place___init_tls.pc code 8)
      [0x4C, 0x89, 0xD6] (o_b1_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 9) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 8) (fun s => s.RIP = (place___init_tls.pc code 8)) (movR64R64Effect (place___init_tls.pc code 8) 6 10)
      [.gpr 10] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place___init_tls.pc code 8) 6 10).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xD6]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___init_tls.pc code 8) 0x4c 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___init_tls.pc code 8) 0x4c 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 9) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 9) (subR64M64Effect (π.pc code 9) 6 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 9) 6 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 9)
      [0x48, 0x2B, 0x70, 0x10] (t_b1 place___init_tls) := by
  have f1 := (spec_482B7010 (place___init_tls.pc code 9)).facts
  have r1 := (spec_482B7010 (place___init_tls.pc code 9)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 10)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 10) (subR64Imm8Effect (π.pc code 10) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm8Effect (π.pc code 10) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place___init_tls.pc code 10)
      [0x48, 0x83, 0xE9, 0x01] (o_b2_0 place___init_tls)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 11) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 10) (fun s => s.RIP = (place___init_tls.pc code 10)) (subR64Imm8Effect (place___init_tls.pc code 10) 1 0x1)
      [.gpr 1] [] [.reg 1, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___init_tls.pc code 10) 1 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE9, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___init_tls.pc code 10) 0x48 0xe9 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___init_tls.pc code 10) 0x48 0xe9 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 11) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 11) (addR64M64Effect (π.pc code 11) 0 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 7]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 11) 0 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 11)
      [0x48, 0x03, 0x47, 0x20] (t_b2 place___init_tls) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 11) (ForAllInputs (DataLoadPre (place___init_tls.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((place___init_tls.pc code 11) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (place___init_tls.pc code 11) 0 (.base 7 (.d8 0x20)))
      [.gpr 0, .gpr 7] [] [.reg 0, .flags, .rip] :=
    ((addR64M64Effect_footprint (place___init_tls.pc code 11) 0 (.base 7 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x03, 0x47, 0x20]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_r64_m64_effect_step_data (place___init_tls.pc code 11) 0x48 (by kernel_decide) 0 (.base 7 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_r64_m64_effect_exact_data (place___init_tls.pc code 11) 0x48 (by kernel_decide) 0 (.base 7 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 12)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 12) (testR64R64Effect (π.pc code 12) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (testR64R64Effect (π.pc code 12) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place___init_tls.pc code 12)
      [0x48, 0x85, 0xC9] (o_b3_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 13) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 12) (fun s => s.RIP = (place___init_tls.pc code 12)) (testR64R64Effect (place___init_tls.pc code 12) 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place___init_tls.pc code 12) 1 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xC9]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place___init_tls.pc code 12) 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place___init_tls.pc code 12) 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 13) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 13)
      [0x74, 0x58] (t_b3 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x58])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 13) 4 0x58))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 13) 4 0x58))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 13) (fall := place___init_tls.blockAddr code 4) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 14) (movR32M32LowEffect (π.pc code 14) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 14) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 14) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place___init_tls.pc code 14)
      [0x8B, 0x10] (o_b4_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 15) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 14) (ForAllInputs (DataLoadPre (place___init_tls.pc code 14) (fun s => AddrMode.addr (.base 0 .none) s ((place___init_tls.pc code 14) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (place___init_tls.pc code 14) 2 (.base 0 .none))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place___init_tls.pc code 14) 2 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place___init_tls.pc code 14) 2 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place___init_tls.pc code 14) 2 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 15) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 15) (cmpR32Imm8Effect (π.pc code 15) 3 2 0x6) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (cmpR32Imm8Effect (π.pc code 15) 3 2 0x6) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 15)
      [0x83, 0xFA, 0x06] (o_b4_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 16) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 15) (fun s => s.RIP = (place___init_tls.pc code 15)) (cmpR32Imm8Effect (place___init_tls.pc code 15) 3 2 0x6)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___init_tls.pc code 15) 3 2 0x6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFA, 0x06]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___init_tls.pc code 15) 0xfa 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___init_tls.pc code 15) 0xfa 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 16) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 16)
      [0x74, 0xE5] (t_b4 place___init_tls) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xE5])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 16) 4 0xe5))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 16) 4 0xe5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 1) (fall := place___init_tls.blockAddr code 5) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 17) (cmpR32Imm8Effect (π.pc code 17) 3 2 0x2) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (cmpR32Imm8Effect (π.pc code 17) 3 2 0x2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place___init_tls.pc code 17)
      [0x83, 0xFA, 0x02] (o_b5_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 18) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 17) (fun s => s.RIP = (place___init_tls.pc code 17)) (cmpR32Imm8Effect (place___init_tls.pc code 17) 3 2 0x2)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___init_tls.pc code 17) 3 2 0x2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFA, 0x02]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___init_tls.pc code 17) 0xfa 0x2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___init_tls.pc code 17) 0xfa 0x2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 18) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 18)
      [0x75, 0x15] (t_b5 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x15])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 18) 5 0x15))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 18) 5 0x15))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 8) (fall := place___init_tls.blockAddr code 6) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64Imm32Effect (π.pc code 19) 2 0x0) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64Imm32Effect (π.pc code 19) 2 0x0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place___init_tls.pc code 19)
      [0x48, 0xC7, 0xC2, 0x00, 0x00, 0x00, 0x00] (o_b6_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 20) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 19) (fun s => s.RIP = (place___init_tls.pc code 19)) (movR64Imm32Effect (place___init_tls.pc code 19) 2 0x0)
      [] [] [.reg 2, .rip] :=
    ((movR64Imm32Effect_footprint (place___init_tls.pc code 19) 2 0x0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0xC2, 0x00, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step (place___init_tls.pc code 19) 0x48 0xc2 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact (place___init_tls.pc code 19) 0x48 0xc2 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 20) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 20) (testR64R64Effect (π.pc code 20) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (testR64R64Effect (π.pc code 20) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.nil))

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 20)
      [0x48, 0x85, 0xD2] (o_b6_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 21) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 20) (fun s => s.RIP = (place___init_tls.pc code 20)) (testR64R64Effect (place___init_tls.pc code 20) 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place___init_tls.pc code 20) 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place___init_tls.pc code 20) 0x48 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place___init_tls.pc code 20) 0x48 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 21) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 21)
      [0x74, 0xDB] (t_b6 place___init_tls) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xDB])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 21) 4 0xdb))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 21) 4 0xdb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 2) (fall := place___init_tls.blockAddr code 7) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place___init_tls.pc code 22)
      [0x48, 0x89, 0xD6] (o_b7_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 23) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 22) (fun s => s.RIP = (place___init_tls.pc code 22)) (movR64R64Effect (place___init_tls.pc code 22) 6 2)
      [.gpr 2] [] [.reg 6, .rip] :=
    ((movR64R64Effect_footprint (place___init_tls.pc code 22) 6 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD6]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___init_tls.pc code 22) 0x48 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___init_tls.pc code 22) 0x48 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 23) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 23) (subR64M64Effect (π.pc code 23) 6 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 23) 6 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.nil))

theorem instr_b7_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 23)
      [0x48, 0x2B, 0x70, 0x10] (o_b7_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 24) := by
  have f1 := (spec_482B7010 (place___init_tls.pc code 23)).facts
  have r1 := (spec_482B7010 (place___init_tls.pc code 23)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 24) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 24)
      [0xEB, 0xD2] (t_b7 place___init_tls) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xD2])
    (fun hl => (jmp_rel8_effect_step_data (place___init_tls.pc code 24) 0xd2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___init_tls.pc code 24) 0xd2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___init_tls.blockAddr code 2) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x7) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (cmpR32Imm8Effect (π.pc code 25) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place___init_tls.pc code 25)
      [0x83, 0xFA, 0x07] (o_b8_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 26) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 25) (fun s => s.RIP = (place___init_tls.pc code 25)) (cmpR32Imm8Effect (place___init_tls.pc code 25) 3 2 0x7)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___init_tls.pc code 25) 3 2 0x7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFA, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___init_tls.pc code 25) 0xfa 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___init_tls.pc code 25) 0xfa 0x7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 26) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b8 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 26)
      [0x75, 0x05] (t_b8 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x05])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 26) 5 0x5))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 26) 5 0x5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 10) (fall := place___init_tls.blockAddr code 9) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place___init_tls.pc code 27)
      [0x49, 0x89, 0xC0] (o_b9_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 28) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 27) (fun s => s.RIP = (place___init_tls.pc code 27)) (movR64R64Effect (place___init_tls.pc code 27) 8 0)
      [.gpr 0] [] [.reg 8, .rip] :=
    ((movR64R64Effect_footprint (place___init_tls.pc code 27) 8 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___init_tls.pc code 27) 0x49 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___init_tls.pc code 27) 0x49 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 28) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 28)
      [0xEB, 0xC8] (t_b9 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xC8])
    (fun hl => (jmp_rel8_effect_step_data (place___init_tls.pc code 28) 0xc8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___init_tls.pc code 28) 0xc8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___init_tls.blockAddr code 2) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 29) (cmpR32Imm32Effect (π.pc code 29) 6 2 0x6474e551) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR32Imm32Effect (π.pc code 29) 6 2 0x6474e551) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place___init_tls.pc code 29)
      [0x81, 0xFA, 0x51, 0xE5, 0x74, 0x64] (o_b10_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 30) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 29) (fun s => s.RIP = (place___init_tls.pc code 29)) (cmpR32Imm32Effect (place___init_tls.pc code 29) 6 2 0x6474e551)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR32Imm32Effect_footprint (place___init_tls.pc code 29) 6 2 0x6474e551).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xFA, 0x51, 0xE5, 0x74, 0x64]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step (place___init_tls.pc code 29) 0xfa 0x6474e551 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact (place___init_tls.pc code 29) 0xfa 0x6474e551 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 30) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b10 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 30)
      [0x75, 0xC0] (t_b10 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xC0])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 30) 5 0xc0))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 30) 5 0xc0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 2) (fall := place___init_tls.blockAddr code 11) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 31) (movR64M64Effect (π.pc code 31) 2 (.base 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 0 (.d8 0x28)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 31) 2 (.base 0 (.d8 0x28))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place___init_tls.pc code 31)
      [0x48, 0x8B, 0x50, 0x28] (o_b11_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 32) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 31) (ForAllInputs (DataLoadPre (place___init_tls.pc code 31) (fun s => AddrMode.addr (.base 0 (.d8 0x28)) s ((place___init_tls.pc code 31) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___init_tls.pc code 31) 2 (.base 0 (.d8 0x28)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 31) 2 (.base 0 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x50, 0x28]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 31) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 31) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 32) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 32) (movR32M32Effect (π.pc code 32) 9 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 32) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (π.pc code 32) 9 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b11_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 32)
      [0x44, 0x8B, 0x0D, 0xC2, 0xA9, 0x00, 0x00] (o_b11_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 33) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 32) (ForAllInputs (DataLoadPre (place___init_tls.pc code 32) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 0)) s ((place___init_tls.pc code 32) + BitVec.ofNat 64 7)) 4)) (movR32M32Effect (place___init_tls.pc code 32) 9 (.rip (place___init_tls.rel32 code 0)))
      [] [] [.reg 9, .rip] :=
    ((movR32M32Effect_footprint (place___init_tls.pc code 32) 9 (.rip (place___init_tls.rel32 code 0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x0D, 0xC2, 0xA9, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place___init_tls.pc code 32) 0x44 (by kernel_decide) 1 (.rip (place___init_tls.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place___init_tls.pc code 32) 0x44 (by kernel_decide) 1 (.rip (place___init_tls.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 33) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 33) (cmpR64R64Effect (π.pc code 33) 9 2) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 2] []) (.flag .CF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (cmpR64R64Effect (π.pc code 33) 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[57, 55]
    (.nil))

theorem instr_b11_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 33)
      [0x49, 0x39, 0xD1] (o_b11_2 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 34) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 33) (fun s => s.RIP = (place___init_tls.pc code 33)) (cmpR64R64Effect (place___init_tls.pc code 33) 9 2)
      [.gpr 9, .gpr 2] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___init_tls.pc code 33) 9 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x39, 0xD1]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___init_tls.pc code 33) 0x49 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___init_tls.pc code 33) 0x49 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 34) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 34)
      [0x73, 0xB0] (t_b11 place___init_tls) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x73, 0xB0])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 34) 3 0xb0))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 34) 3 0xb0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 2) (fall := place___init_tls.blockAddr code 12) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 6 9 0x800000) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 6 9 0x800000) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place___init_tls.pc code 35)
      [0x41, 0xB9, 0x00, 0x00, 0x80, 0x00] (o_b12_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 36) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 35) (fun s => s.RIP = (place___init_tls.pc code 35)) (movR32Imm32Effect (place___init_tls.pc code 35) 6 9 0x800000)
      [] [] [.reg 9, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 35) 6 9 0x800000).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xB9, 0x00, 0x00, 0x80, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place___init_tls.pc code 35) 0x41 0xb9 (by kernel_decide) (by kernel_decide) 0x800000) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place___init_tls.pc code 35) 0x41 0xb9 (by kernel_decide) (by kernel_decide) 0x800000) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 36) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 2 9) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 9] []) (.flag .CF)) #v[2, 55]
    (.letOp (n := 58) (.out (π.pc code 36) (cmpR64R64Effect (π.pc code 36) 2 9) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 9] []) (.flag .ZF)) #v[2, 55]
    (.letOp (n := 59) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (cmpR64R64Effect (π.pc code 36) 2 9) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 55]
    (.nil)))

theorem instr_b12_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 36)
      [0x4C, 0x39, 0xCA] (o_b12_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 37) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 36) (fun s => s.RIP = (place___init_tls.pc code 36)) (cmpR64R64Effect (place___init_tls.pc code 36) 2 9)
      [.gpr 2, .gpr 9] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place___init_tls.pc code 36) 2 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xCA]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place___init_tls.pc code 36) 0x4c 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place___init_tls.pc code 36) 0x4c 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 37) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 37) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 37) 4 2 9)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 2))) #v[2, 55, 57, 58]
    (.letOp (n := 61) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 37) 4 2 9)) (Reg.operands [.gpr 2, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[2, 55, 57, 58]
    (.nil))

theorem instr_b12_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 37)
      [0x49, 0x0F, 0x47, 0xD1] (o_b12_2 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 38) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 37) (fun s => s.RIP = (place___init_tls.pc code 37)) (atFlags (condHolds 7) (cmovR64R64Effect (place___init_tls.pc code 37) 4 2 9))
      [.gpr 2, .gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF] [.reg 2, .rip] :=
    ((cmovR64R64Effect_footprint (place___init_tls.pc code 37) 4 2 9 7).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x0F, 0x47, 0xD1]) f2
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place___init_tls.pc code 37) 7 0x49 (by kernel_decide) 0xd1 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place___init_tls.pc code 37) 7 0x49 (by kernel_decide) 0xd1 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 38) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 38) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 38) 2 (.rip (π.rel32 code 1))) (Reg.operands [.gpr 2] [])) #v[60]
    (.nil)

theorem instr_b12_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 38)
      [0x89, 0x15, 0xAA, 0xA9, 0x00, 0x00] (o_b12_3 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 39) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 38) (ForAllInputs (DataStorePre (place___init_tls.pc code 38) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 1)) s ((place___init_tls.pc code 38) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (place___init_tls.pc code 38) 2 (.rip (place___init_tls.rel32 code 1)))
      [.gpr 2] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place___init_tls.pc code 38) 2 (.rip (place___init_tls.rel32 code 1))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x15, 0xAA, 0xA9, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place___init_tls.pc code 38) 2 (.rip (place___init_tls.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place___init_tls.pc code 38) 2 (.rip (place___init_tls.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 39) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b12 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 39)
      [0xEB, 0x9B] (t_b12 place___init_tls) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x9B])
    (fun hl => (jmp_rel8_effect_step_data (place___init_tls.pc code 39) 0x9b (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___init_tls.pc code 39) 0x9b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___init_tls.blockAddr code 2) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b13_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 40) (testR64R64Effect (π.pc code 40) 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (testR64R64Effect (π.pc code 40) 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.nil))

theorem instr_b13_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 13)) (place___init_tls.pc code 40)
      [0x4D, 0x85, 0xC0] (o_b13_0 place___init_tls)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 41) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 40) (fun s => s.RIP = (place___init_tls.pc code 40)) (testR64R64Effect (place___init_tls.pc code 40) 8 8)
      [.gpr 8, .gpr 8] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place___init_tls.pc code 40) 8 8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x85, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place___init_tls.pc code 40) 0x4d 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place___init_tls.pc code 40) 0x4d 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 41) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b13 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b13 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 41)
      [0x0F, 0x84, 0x3F, 0x01, 0x00, 0x00] (t_b13 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x3F, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___init_tls.pc code 41) 4 0x13f))
    (fun _ => (jcc_rel32_effect_exact (place___init_tls.pc code 41) 4 0x13f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 29) (fall := place___init_tls.blockAddr code 14) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b14_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 42) (movR64M64Effect (π.pc code 42) 0 (.base 8 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 8 (.d8 0x20)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 42) 0 (.base 8 (.d8 0x20))) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b14_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 14)) (place___init_tls.pc code 42)
      [0x49, 0x8B, 0x40, 0x20] (o_b14_0 place___init_tls)
      rmap%[(0, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 43) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 42) (ForAllInputs (DataLoadPre (place___init_tls.pc code 42) (fun s => AddrMode.addr (.base 8 (.d8 0x20)) s ((place___init_tls.pc code 42) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___init_tls.pc code 42) 0 (.base 8 (.d8 0x20)))
      [.gpr 8] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 42) 0 (.base 8 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0x40, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 42) 0x49 (by kernel_decide) 0 (.base 8 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 42) 0x49 (by kernel_decide) 0 (.base 8 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 43) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 43) (addR64M64Effect (π.pc code 43) 6 (.base 8 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 8] []) (.reg (.gpr 6))) #v[6, 8]
    (.letOp (n := 58) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 8 (.d8 0x10)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 43) 6 (.base 8 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 8] [])) #v[6, 8]
    (.nil))

theorem instr_b14_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 43)
      [0x49, 0x03, 0x70, 0x10] (o_b14_1 place___init_tls)
      rmap%[(0, 55), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 44) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 43) (ForAllInputs (DataLoadPre (place___init_tls.pc code 43) (fun s => AddrMode.addr (.base 8 (.d8 0x10)) s ((place___init_tls.pc code 43) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (place___init_tls.pc code 43) 6 (.base 8 (.d8 0x10)))
      [.gpr 6, .gpr 8] [] [.reg 6, .flags, .rip] :=
    ((addR64M64Effect_footprint (place___init_tls.pc code 43) 6 (.base 8 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x03, 0x70, 0x10]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (add_r64_m64_effect_step_data (place___init_tls.pc code 43) 0x49 (by kernel_decide) 6 (.base 8 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (add_r64_m64_effect_exact_data (place___init_tls.pc code 43) 0x49 (by kernel_decide) 6 (.base 8 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 44) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 44) (leaR64Effect (π.pc code 44) 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (leaR64Effect (π.pc code 44) 3 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b14_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 44)
      [0x48, 0x8D, 0x1D, 0x9C, 0xB6, 0x00, 0x00] (o_b14_2 place___init_tls)
      rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 45) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 44) (fun s => s.RIP = (place___init_tls.pc code 44)) (leaR64Effect (place___init_tls.pc code 44) 3 (.rip (place___init_tls.rel32 code 2)))
      [] [] [.reg 3, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 44) 3 (.rip (place___init_tls.rel32 code 2))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x1D, 0x9C, 0xB6, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 44) 0x48 (by kernel_decide) 3 (.rip (place___init_tls.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 44) 0x48 (by kernel_decide) 3 (.rip (place___init_tls.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 45) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 2 (.base 8 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 8 (.d8 0x28)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 45) 2 (.base 8 (.d8 0x28))) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b14_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 45)
      [0x49, 0x8B, 0x50, 0x28] (o_b14_3 place___init_tls)
      rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 46) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 45) (ForAllInputs (DataLoadPre (place___init_tls.pc code 45) (fun s => AddrMode.addr (.base 8 (.d8 0x28)) s ((place___init_tls.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___init_tls.pc code 45) 2 (.base 8 (.d8 0x28)))
      [.gpr 8] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 45) 2 (.base 8 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0x50, 0x28]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 45) 0x49 (by kernel_decide) 2 (.base 8 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 45) 0x49 (by kernel_decide) 2 (.base 8 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 46) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 46) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 46) 6 (.rip (π.rel32 code 3))) (Reg.operands [.gpr 6] [])) #v[57]
    (.nil)

theorem instr_b14_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 46)
      [0x48, 0x89, 0x35, 0x99, 0xB6, 0x00, 0x00] (o_b14_4 place___init_tls)
      rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 47) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 46) (ForAllInputs (DataStorePre (place___init_tls.pc code 46) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 3)) s ((place___init_tls.pc code 46) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 46) 6 (.rip (place___init_tls.rel32 code 3)))
      [.gpr 6] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 46) 6 (.rip (place___init_tls.rel32 code 3))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x35, 0x99, 0xB6, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 46) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 46) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 47) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b14_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 47) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 47) 0 (.rip (π.rel32 code 4))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil)

theorem instr_b14_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 47)
      [0x48, 0x89, 0x05, 0x9A, 0xB6, 0x00, 0x00] (o_b14_5 place___init_tls)
      rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 48) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 47) (ForAllInputs (DataStorePre (place___init_tls.pc code 47) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 4)) s ((place___init_tls.pc code 47) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 47) 0 (.rip (place___init_tls.rel32 code 4)))
      [.gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 47) 0 (.rip (place___init_tls.rel32 code 4))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x05, 0x9A, 0xB6, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 47) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 47) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 48) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b14_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 8 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 66) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 8 (.d8 0x30)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 8 (.d8 0x30))) (Reg.operands [.gpr 8] [])) #v[8]
    (.nil))

theorem instr_b14_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 48)
      [0x49, 0x8B, 0x40, 0x30] (o_b14_6 place___init_tls)
      rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 49) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 48) (ForAllInputs (DataLoadPre (place___init_tls.pc code 48) (fun s => AddrMode.addr (.base 8 (.d8 0x30)) s ((place___init_tls.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place___init_tls.pc code 48) 0 (.base 8 (.d8 0x30)))
      [.gpr 8] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 48) 0 (.base 8 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0x40, 0x30]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 48) 0x49 (by kernel_decide) 0 (.base 8 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 48) 0x49 (by kernel_decide) 0 (.base 8 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 49) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 49) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 49) (.rip (π.rel32 code 5)) 0x1) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b14_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 49)
      [0x48, 0xC7, 0x05, 0xE3, 0xA9, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00] (o_b14_7 place___init_tls)
      rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 50) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 49) (ForAllInputs (DataStorePre (place___init_tls.pc code 49) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 5)) s ((place___init_tls.pc code 49) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (place___init_tls.pc code 49) (.rip (place___init_tls.rel32 code 5)) 0x1)
      [] [] [.rip] :=
    ((movM64Imm32Effect_footprint (place___init_tls.pc code 49) (.rip (place___init_tls.rel32 code 5)) 0x1).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x05, 0xE3, 0xA9, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place___init_tls.pc code 49) 0x48 (by kernel_decide) (.rip (place___init_tls.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place___init_tls.pc code 49) 0x48 (by kernel_decide) (.rip (place___init_tls.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 50) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b14_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 69 :=
  .letOp (n := 68) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 50) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 50) 0 (.rip (π.rel32 code 6))) (Reg.operands [.gpr 0] [])) #v[65]
    (.nil)

theorem instr_b14_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 50)
      [0x48, 0x89, 0x05, 0x94, 0xB6, 0x00, 0x00] (o_b14_8 place___init_tls)
      rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 51) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 50) (ForAllInputs (DataStorePre (place___init_tls.pc code 50) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 6)) s ((place___init_tls.pc code 50) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 50) 0 (.rip (place___init_tls.rel32 code 6)))
      [.gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 50) 0 (.rip (place___init_tls.rel32 code 6))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x05, 0x94, 0xB6, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 50) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 50) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 68) (InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 51) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b14 (π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 51) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 51) 3 (.rip (π.rel32 code 7))) (Reg.operands [.gpr 3] [])) #v[59]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))

theorem last_b14 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 51)
      [0x48, 0x89, 0x1D, 0xBD, 0xA9, 0x00, 0x00] (t_b14 place___init_tls) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 51) (ForAllInputs (DataStorePre (place___init_tls.pc code 51) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 7)) s ((place___init_tls.pc code 51) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 51) 3 (.rip (place___init_tls.rel32 code 7)))
      [.gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 51) 3 (.rip (place___init_tls.rel32 code 7))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x1D, 0xBD, 0xA9, 0x00, 0x00]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 51) 0x48 (by kernel_decide) 3 (.rip (place___init_tls.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 51) 0x48 (by kernel_decide) 3 (.rip (place___init_tls.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 69) (InstrLastInside.exec (n := 69) (ρ' := rmap%[(0, 65), (2, 61), (3, 59), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 52)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 70) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b15_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 52) (addR64R64Effect (π.pc code 52) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (addR64R64Effect (π.pc code 52) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.nil))

theorem instr_b15_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 15)) (place___init_tls.pc code 52)
      [0x48, 0x01, 0xD6] (o_b15_0 place___init_tls)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 53) := by
  have f0 := (spec_4801D6 (place___init_tls.pc code 52)).facts
  have r0 := (spec_4801D6 (place___init_tls.pc code 52)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 53) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 1 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 1 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b15_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 53)
      [0x48, 0x8D, 0x48, 0xFF] (o_b15_1 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 54) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 53) (fun s => s.RIP = (place___init_tls.pc code 53)) (leaR64Effect (place___init_tls.pc code 53) 1 (.base 0 (.d8 0xff)))
      [.gpr 0] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 53) 1 (.base 0 (.d8 0xff))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x48, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 53) 0x48 (by kernel_decide) 1 (.base 0 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 53) 0x48 (by kernel_decide) 1 (.base 0 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 54) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 54) (negR64Effect (π.pc code 54) 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (negR64Effect (π.pc code 54) 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.nil))

theorem instr_b15_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 54)
      [0x48, 0xF7, 0xDE] (o_b15_2 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 55) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 54) (fun s => s.RIP = (place___init_tls.pc code 54)) (negR64Effect (place___init_tls.pc code 54) 6)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    ((negR64Effect_footprint (place___init_tls.pc code 54) 6).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xF7, 0xDE]) f2
    (fun tsc pf => (StepEffectAt.of_model (neg_r64_effect_step (place___init_tls.pc code 54) 0x48 0xde (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r64_effect_exact (place___init_tls.pc code 54) 0x48 0xde (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 55) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 55) (andR64R64Effect (π.pc code 55) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1] []) (.reg (.gpr 6))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (andR64R64Effect (π.pc code 55) 6 1) (Reg.operands [.gpr 6, .gpr 1] [])) #v[59, 57]
    (.nil))

theorem instr_b15_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 55)
      [0x48, 0x21, 0xCE] (o_b15_3 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 56) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 55) (fun s => s.RIP = (place___init_tls.pc code 55)) (andR64R64Effect (place___init_tls.pc code 55) 6 1)
      [.gpr 6, .gpr 1] [] [.reg 6, .flags, .rip] :=
    ((andR64R64Effect_footprint (place___init_tls.pc code 55) 6 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x21, 0xCE]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r64_r64_effect_step (place___init_tls.pc code 55) 0x48 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_r64_effect_exact (place___init_tls.pc code 55) 0x48 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 56) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 56) (addR64R64Effect (π.pc code 56) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[61, 2]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (addR64R64Effect (π.pc code 56) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[61, 2]
    (.nil))

theorem instr_b15_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 56)
      [0x48, 0x01, 0xD6] (o_b15_4 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 57) := by
  have f4 := (spec_4801D6 (place___init_tls.pc code 56)).facts
  have r4 := (spec_4801D6 (place___init_tls.pc code 56)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 57) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 57) (leaR64Effect (π.pc code 57) 2 (.base 0 (.d32 0xdf))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 66) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (leaR64Effect (π.pc code 57) 2 (.base 0 (.d32 0xdf))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b15_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 57)
      [0x48, 0x8D, 0x90, 0xDF, 0x00, 0x00, 0x00] (o_b15_5 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 58) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 57) (fun s => s.RIP = (place___init_tls.pc code 57)) (leaR64Effect (place___init_tls.pc code 57) 2 (.base 0 (.d32 0xdf)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 57) 2 (.base 0 (.d32 0xdf))).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x90, 0xDF, 0x00, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 57) 0x48 (by kernel_decide) 2 (.base 0 (.d32 0xdf)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 57) 0x48 (by kernel_decide) 2 (.base 0 (.d32 0xdf)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 58) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 58) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 58) 6 (.rip (π.rel32 code 8))) (Reg.operands [.gpr 6] [])) #v[63]
    (.nil)

theorem instr_b15_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 58)
      [0x48, 0x89, 0x35, 0x67, 0xB6, 0x00, 0x00] (o_b15_6 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 59) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 58) (ForAllInputs (DataStorePre (place___init_tls.pc code 58) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 8)) s ((place___init_tls.pc code 58) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 58) 6 (.rip (place___init_tls.rel32 code 8)))
      [.gpr 6] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 58) 6 (.rip (place___init_tls.rel32 code 8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x35, 0x67, 0xB6, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 58) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 58) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 59) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b15_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 69 :=
  .letOp (n := 68) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 59) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 59) 6 (.rip (π.rel32 code 9))) (Reg.operands [.gpr 6] [])) #v[63]
    (.nil)

theorem instr_b15_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 59)
      [0x48, 0x89, 0x35, 0x70, 0xB6, 0x00, 0x00] (o_b15_7 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 60) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 59) (ForAllInputs (DataStorePre (place___init_tls.pc code 59) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 9)) s ((place___init_tls.pc code 59) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 59) 6 (.rip (place___init_tls.rel32 code 9)))
      [.gpr 6] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 59) 6 (.rip (place___init_tls.rel32 code 9))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x35, 0x70, 0xB6, 0x00, 0x00]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 59) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 59) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 68) (InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 60) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b15_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 60) (cmpR64Imm8Effect (π.pc code 60) 0 0x7) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 70) (.out (π.pc code 60) (cmpR64Imm8Effect (π.pc code 60) 0 0x7) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 71) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cmpR64Imm8Effect (π.pc code 60) 0 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil)))

theorem instr_b15_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 60)
      [0x48, 0x83, 0xF8, 0x07] (o_b15_8 place___init_tls)
      rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 61) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 60) (fun s => s.RIP = (place___init_tls.pc code 60)) (cmpR64Imm8Effect (place___init_tls.pc code 60) 0 0x7)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___init_tls.pc code 60) 0 0x7).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0x07]) f8
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___init_tls.pc code 60) 0x48 0xf8 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___init_tls.pc code 60) 0x48 0xf8 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f8 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f8 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 61) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b15 (_π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.pure (condOp 7)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 17, RegMap.args [(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩))

theorem last_b15 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 61)
      [0x77, 0x15] (t_b15 place___init_tls) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x15])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 61) 7 0x15))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 61) 7 0x15))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 72) r9 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 17) (fall := place___init_tls.blockAddr code 16) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b16_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 62) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 62) (.rip (π.rel32 code 10)) 0x8) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b16_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 16)) (place___init_tls.pc code 62)
      [0x48, 0xC7, 0x05, 0x57, 0xB6, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00] (o_b16_0 place___init_tls)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 63) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 62) (ForAllInputs (DataStorePre (place___init_tls.pc code 62) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 10)) s ((place___init_tls.pc code 62) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (place___init_tls.pc code 62) (.rip (place___init_tls.rel32 code 10)) 0x8)
      [] [] [.rip] :=
    ((movM64Imm32Effect_footprint (place___init_tls.pc code 62) (.rip (place___init_tls.rel32 code 10)) 0x8).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x05, 0x57, 0xB6, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place___init_tls.pc code 62) 0x48 (by kernel_decide) (.rip (place___init_tls.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x8)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place___init_tls.pc code 62) 0x48 (by kernel_decide) (.rip (place___init_tls.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x8)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 63) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b16_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 63) (movR32Imm32Effect (π.pc code 63) 5 2 0xe7) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR32Imm32Effect (π.pc code 63) 5 2 0xe7) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b16_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 63)
      [0xBA, 0xE7, 0x00, 0x00, 0x00] (o_b16_1 place___init_tls)
      rmap%[(1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 64) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 63) (fun s => s.RIP = (place___init_tls.pc code 63)) (movR32Imm32Effect (place___init_tls.pc code 63) 5 2 0xe7)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 63) 5 2 0xe7).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0xE7, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___init_tls.pc code 63) 0xba (by kernel_decide) 0xe7) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___init_tls.pc code 63) 0xba (by kernel_decide) 0xe7) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 64) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b16 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 64) (movR32Imm32Effect (π.pc code 64) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR32Imm32Effect (π.pc code 64) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 58), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)))

theorem last_b16 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 64)
      [0xB8, 0x08, 0x00, 0x00, 0x00] (t_b16 place___init_tls) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 64) (fun s => s.RIP = (place___init_tls.pc code 64)) (movR32Imm32Effect (place___init_tls.pc code 64) 5 0 0x8)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 64) 5 0 0x8).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x08, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___init_tls.pc code 64) 0xb8 (by kernel_decide) 0x8) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___init_tls.pc code 64) 0xb8 (by kernel_decide) 0x8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 65)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b17_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 65) (addR64R64Effect (π.pc code 65) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (addR64R64Effect (π.pc code 65) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.nil))

theorem instr_b17_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 17)) (place___init_tls.pc code 65)
      [0x48, 0x01, 0xD6] (o_b17_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 66) := by
  have f0 := (spec_4801D6 (place___init_tls.pc code 65)).facts
  have r0 := (spec_4801D6 (place___init_tls.pc code 65)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 66) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 66) (ForAllInputs (DataStorePre (π.pc code 66) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 66) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 66) 0 (.rip (π.rel32 code 11))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil)

theorem instr_b17_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 66)
      [0x48, 0x89, 0x05, 0x83, 0xA9, 0x00, 0x00] (o_b17_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 67) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 66) (ForAllInputs (DataStorePre (place___init_tls.pc code 66) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 11)) s ((place___init_tls.pc code 66) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 66) 0 (.rip (place___init_tls.rel32 code 11)))
      [.gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 66) 0 (.rip (place___init_tls.rel32 code 11))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x05, 0x83, 0xA9, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 66) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 66) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 67) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b17_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 67) (leaR64Effect (π.pc code 67) 7 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (leaR64Effect (π.pc code 67) 7 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b17_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 67)
      [0x48, 0x8D, 0x3D, 0x5C, 0xB6, 0x00, 0x00] (o_b17_2 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 68) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 67) (fun s => s.RIP = (place___init_tls.pc code 67)) (leaR64Effect (place___init_tls.pc code 67) 7 (.rip (place___init_tls.rel32 code 12)))
      [] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 67) 7 (.rip (place___init_tls.rel32 code 12))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x3D, 0x5C, 0xB6, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 67) 0x48 (by kernel_decide) 7 (.rip (place___init_tls.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 67) 0x48 (by kernel_decide) 7 (.rip (place___init_tls.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 68) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 68) (andR64Imm8Effect (π.pc code 68) 6 0xf8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (andR64Imm8Effect (π.pc code 68) 6 0xf8) (Reg.operands [.gpr 6] [])) #v[55]
    (.nil))

theorem instr_b17_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 68)
      [0x48, 0x83, 0xE6, 0xF8] (o_b17_3 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 69) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 68) (fun s => s.RIP = (place___init_tls.pc code 68)) (andR64Imm8Effect (place___init_tls.pc code 68) 6 0xf8)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    ((andR64Imm8Effect_footprint (place___init_tls.pc code 68) 6 0xf8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE6, 0xF8]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step (place___init_tls.pc code 68) 0x48 0xe6 0xf8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact (place___init_tls.pc code 68) 0x48 0xe6 0xf8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 69) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 69) (ForAllInputs (DataStorePre (π.pc code 69) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 69) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 69) 6 (.rip (π.rel32 code 13))) (Reg.operands [.gpr 6] [])) #v[60]
    (.nil)

theorem instr_b17_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 69)
      [0x48, 0x89, 0x35, 0x69, 0xA9, 0x00, 0x00] (o_b17_4 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 70) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 69) (ForAllInputs (DataStorePre (place___init_tls.pc code 69) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 13)) s ((place___init_tls.pc code 69) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 69) 6 (.rip (place___init_tls.rel32 code 13)))
      [.gpr 6] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 69) 6 (.rip (place___init_tls.rel32 code 13))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x35, 0x69, 0xA9, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 69) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 69) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 70) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b17_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 70) (cmpR64Imm32Effect (π.pc code 70) 6 0x150) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[60]
    (.letOp (n := 64) (.out (π.pc code 70) (cmpR64Imm32Effect (π.pc code 70) 6 0x150) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[60]
    (.letOp (n := 65) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR64Imm32Effect (π.pc code 70) 6 0x150) (Reg.operands [.gpr 6] [])) #v[60]
    (.nil)))

theorem instr_b17_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 70)
      [0x48, 0x81, 0xFE, 0x50, 0x01, 0x00, 0x00] (o_b17_5 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 71) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 70) (fun s => s.RIP = (place___init_tls.pc code 70)) (cmpR64Imm32Effect (place___init_tls.pc code 70) 6 0x150)
      [.gpr 6] [] [.flags, .rip] :=
    ((cmpR64Imm32Effect_footprint (place___init_tls.pc code 70) 6 0x150).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xFE, 0x50, 0x01, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step (place___init_tls.pc code 70) 0x48 0xfe 0x150 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact (place___init_tls.pc code 70) 0x48 0xfe 0x150 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 71) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b17 (_π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.pure (condOp 6)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩))

theorem last_b17 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 71)
      [0x76, 0x21] (t_b17 place___init_tls) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x21])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 71) 6 0x21))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 71) 6 0x21))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 66) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 21) (fall := place___init_tls.blockAddr code 18) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b18_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 72) (movR32Imm32Effect (π.pc code 72) 6 10 0x22) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR32Imm32Effect (π.pc code 72) 6 10 0x22) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 18)) (place___init_tls.pc code 72)
      [0x41, 0xBA, 0x22, 0x00, 0x00, 0x00] (o_b18_0 place___init_tls)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 73) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 72) (fun s => s.RIP = (place___init_tls.pc code 72)) (movR32Imm32Effect (place___init_tls.pc code 72) 6 10 0x22)
      [] [] [.reg 10, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 72) 6 10 0x22).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xBA, 0x22, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step (place___init_tls.pc code 72) 0x41 0xba (by kernel_decide) (by kernel_decide) 0x22) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact (place___init_tls.pc code 72) 0x41 0xba (by kernel_decide) (by kernel_decide) 0x22) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 73) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 73) (xorR32R32Effect (π.pc code 73) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (xorR32R32Effect (π.pc code 73) 3 9 9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 73)
      [0x45, 0x31, 0xC9] (o_b18_1 place___init_tls)
      rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 74) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 73) (fun s => s.RIP = (place___init_tls.pc code 73)) (xorR32R32Effect (place___init_tls.pc code 73) 3 9 9)
      [] [] [.reg 9, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___init_tls.pc code 73) 3 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC9]) f1
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place___init_tls.pc code 73) 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place___init_tls.pc code 73) 0x45 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 74) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 74) (movR32Imm32Effect (π.pc code 74) 5 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR32Imm32Effect (π.pc code 74) 5 0 0x9) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (6, 6), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 74)
      [0xB8, 0x09, 0x00, 0x00, 0x00] (o_b18_2 place___init_tls)
      rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 75) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 74) (fun s => s.RIP = (place___init_tls.pc code 74)) (movR32Imm32Effect (place___init_tls.pc code 74) 5 0 0x9)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 74) 5 0 0x9).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x09, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___init_tls.pc code 74) 0xb8 (by kernel_decide) 0x9) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___init_tls.pc code 74) 0xb8 (by kernel_decide) 0x9) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 75) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 75) (xorR32R32Effect (π.pc code 75) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (xorR32R32Effect (π.pc code 75) 2 7 7) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 75)
      [0x31, 0xFF] (o_b18_3 place___init_tls)
      rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 76) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 75) (fun s => s.RIP = (place___init_tls.pc code 75)) (xorR32R32Effect (place___init_tls.pc code 75) 2 7 7)
      [] [] [.reg 7, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___init_tls.pc code 75) 2 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place___init_tls.pc code 75) 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place___init_tls.pc code 75) 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 76) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 76) (movR64Imm32Effect (π.pc code 76) 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR64Imm32Effect (π.pc code 76) 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b18_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 76)
      [0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF] (o_b18_4 place___init_tls)
      rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 63), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 77) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 76) (fun s => s.RIP = (place___init_tls.pc code 76)) (movR64Imm32Effect (place___init_tls.pc code 76) 8 0xffffffff)
      [] [] [.reg 8, .rip] :=
    ((movR64Imm32Effect_footprint (place___init_tls.pc code 76) 8 0xffffffff).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step (place___init_tls.pc code 76) 0x49 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact (place___init_tls.pc code 76) 0x49 0xc0 (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 63), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 77) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b18 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 77) (movR32Imm32Effect (π.pc code 77) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR32Imm32Effect (π.pc code 77) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 63), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))

theorem last_b18 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 63), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 77)
      [0xBA, 0x03, 0x00, 0x00, 0x00] (t_b18 place___init_tls) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 77) (fun s => s.RIP = (place___init_tls.pc code 77)) (movR32Imm32Effect (place___init_tls.pc code 77) 5 2 0x3)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 77) 5 2 0x3).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0x03, 0x00, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___init_tls.pc code 77) 0xba (by kernel_decide) 0x3) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___init_tls.pc code 77) 0xba (by kernel_decide) 0x3) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 63), (9, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 78)) f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 67) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b19 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 19)) 55⟩ { target := .local 20, kept := #v[], arity := rfl, guard := none })

noncomputable def t_b20 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b20 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) (entryMap (live 20)) (place___init_tls.pc code 79)
      [0x48, 0x89, 0xC7] (t_b20 place___init_tls) := by
  have f0 := (spec_4889C7 (place___init_tls.pc code 79)).facts
  have r0 := (spec_4889C7 (place___init_tls.pc code 79)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 80)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

end ProvableZdr.Llama2c.Img.Fn.__init_tls
