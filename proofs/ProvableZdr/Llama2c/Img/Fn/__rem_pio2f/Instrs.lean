/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2f
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtss2sd
import X86Proofs.Lift.Generated.Footprints.Cvttsd2si
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorpd
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__rem_pio2f

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_660F28C2 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x28, 0xC2] (fun s => s.RIP = p) (movapdXmmXmmEffect p 4 0 2)
      [.xmm 2] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xC2]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step p 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact p 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movapdXmmXmmEffect_footprint p 4 0 2).facts pre_rip)

private theorem spec_F20F5CC4 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x5C, 0xC4] (FpMasked (fun s => s.RIP = p)) (subsdXmmXmmEffect p 4 0 4)
      [.xmm 0, .xmm 4, .mxcsr] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xC4]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step p 0xc4 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact p 0xc4 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subsdXmmXmmEffect_footprint p 4 0 4).facts (FpMasked.of_stateOf (by decide) pre_rip))

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place___rem_pio2f.pc code 0)
      [0x55] (o_b0_0 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 0) (ForAllInputs (DataPushPre (place___rem_pio2f.pc code 0))) (pushR64Effect (place___rem_pio2f.pc code 0) 1 5)
      [.gpr 4, .gpr 5] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___rem_pio2f.pc code 0) 1 5).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x55]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place___rem_pio2f.pc code 0) 0x55 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place___rem_pio2f.pc code 0) 0x55 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movdR32XmmEffect (π.pc code 1) 4 5 0) (EffectPart.reads (.reg (.gpr 5)) [.xmm 0] []) (.reg (.gpr 5))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movdR32XmmEffect (π.pc code 1) 4 5 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 1)
      [0x66, 0x0F, 0x7E, 0xC5] (o_b0_1 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 1) (fun s => s.RIP = (place___rem_pio2f.pc code 1)) (movdR32XmmEffect (place___rem_pio2f.pc code 1) 4 5 0)
      [.xmm 0] [] [.reg 5, .rip] :=
    ((movdR32XmmEffect_footprint (place___rem_pio2f.pc code 1) 4 5 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x7E, 0xC5]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_r32_xmm_effect_step (place___rem_pio2f.pc code 1) 0xc5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_r32_xmm_effect_exact (place___rem_pio2f.pc code 1) 0xc5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 2)
      [0x53] (o_b0_2 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 2) (ForAllInputs (DataPushPre (place___rem_pio2f.pc code 2))) (pushR64Effect (place___rem_pio2f.pc code 2) 1 3)
      [.gpr 4, .gpr 3] [] [.reg 4, .rip] :=
    ((pushR64Effect_footprint (place___rem_pio2f.pc code 2) 1 3).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x53]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data (place___rem_pio2f.pc code 2) 0x53 (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data (place___rem_pio2f.pc code 2) 0x53 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 3) (movR32R32Effect (π.pc code 3) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32R32Effect (π.pc code 3) 2 0 5) (Reg.operands [.gpr 5] [])) #v[57]
    (.nil))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 3)
      [0x89, 0xE8] (o_b0_3 place___rem_pio2f)
      rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 3) (fun s => s.RIP = (place___rem_pio2f.pc code 3)) (movR32R32Effect (place___rem_pio2f.pc code 3) 2 0 5)
      [.gpr 5] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place___rem_pio2f.pc code 3) 2 0 5).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xE8]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___rem_pio2f.pc code 3) 0xe8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___rem_pio2f.pc code 3) 0xe8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 4)
      [0x48, 0x89, 0xFB] (o_b0_4 place___rem_pio2f)
      rmap%[(0, 61), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 4) (fun s => s.RIP = (place___rem_pio2f.pc code 4)) (movR64R64Effect (place___rem_pio2f.pc code 4) 3 7)
      [.gpr 7] [] [.reg 3, .rip] :=
    ((movR64R64Effect_footprint (place___rem_pio2f.pc code 4) 3 7).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xFB]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___rem_pio2f.pc code 4) 0x48 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___rem_pio2f.pc code 4) 0x48 0xfb (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 5) (andEaxImm32Effect (π.pc code 5) 0x7fffffff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (andEaxImm32Effect (π.pc code 5) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[61]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 5)
      [0x25, 0xFF, 0xFF, 0xFF, 0x7F] (o_b0_5 place___rem_pio2f)
      rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 5) (fun s => s.RIP = (place___rem_pio2f.pc code 5)) (andEaxImm32Effect (place___rem_pio2f.pc code 5) 0x7fffffff)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((andEaxImm32Effect_footprint (place___rem_pio2f.pc code 5) 0x7fffffff).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x25, 0xFF, 0xFF, 0xFF, 0x7F]) f5
    (fun tsc pf => (StepEffectAt.of_model (and_eax_imm32_effect_step (place___rem_pio2f.pc code 5) 0x7fffffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_eax_imm32_effect_exact (place___rem_pio2f.pc code 5) 0x7fffffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x18) (Reg.operands [.gpr 4] [])) #v[59]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 6)
      [0x48, 0x83, 0xEC, 0x18] (o_b0_6 place___rem_pio2f)
      rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 6) (fun s => s.RIP = (place___rem_pio2f.pc code 6)) (subR64Imm8Effect (place___rem_pio2f.pc code 6) 4 0x18)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___rem_pio2f.pc code 6) 4 0x18).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x18]) f6
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___rem_pio2f.pc code 6) 0x48 0xec 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___rem_pio2f.pc code 6) 0x48 0xec 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 7) (cmpEaxImm32Effect (π.pc code 7) 0x4dc90fda) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[65]
    (.letOp (n := 70) (.out (π.pc code 7) (cmpEaxImm32Effect (π.pc code 7) 0x4dc90fda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[65]
    (.letOp (n := 71) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (cmpEaxImm32Effect (π.pc code 7) 0x4dc90fda) (Reg.operands [.gpr 0] [])) #v[65]
    (.nil)))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 7)
      [0x3D, 0xDA, 0x0F, 0xC9, 0x4D] (o_b0_7 place___rem_pio2f)
      rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 7) (fun s => s.RIP = (place___rem_pio2f.pc code 7)) (cmpEaxImm32Effect (place___rem_pio2f.pc code 7) 0x4dc90fda)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpEaxImm32Effect_footprint (place___rem_pio2f.pc code 7) 0x4dc90fda).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x3D, 0xDA, 0x0F, 0xC9, 0x4D]) f7
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step (place___rem_pio2f.pc code 7) 0x4dc90fda) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact (place___rem_pio2f.pc code 7) 0x4dc90fda) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f7 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.pure (condOp 6)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 4, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 1, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 8)
      [0x76, 0x20] (t_b0 place___rem_pio2f) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x20])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2f.pc code 8) 6 0x20))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2f.pc code 8) 6 0x20))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 72) r8 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2f.blockAddr code 4) (fall := place___rem_pio2f.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 9) (cmpEaxImm32Effect (π.pc code 9) 0x7f7fffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 9) (cmpEaxImm32Effect (π.pc code 9) 0x7f7fffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpEaxImm32Effect (π.pc code 9) 0x7f7fffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil)))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place___rem_pio2f.pc code 9)
      [0x3D, 0xFF, 0xFF, 0x7F, 0x7F] (o_b1_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 10) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 9) (fun s => s.RIP = (place___rem_pio2f.pc code 9)) (cmpEaxImm32Effect (place___rem_pio2f.pc code 9) 0x7f7fffff)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpEaxImm32Effect_footprint (place___rem_pio2f.pc code 9) 0x7f7fffff).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x3D, 0xFF, 0xFF, 0x7F, 0x7F]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step (place___rem_pio2f.pc code 9) 0x7f7fffff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact (place___rem_pio2f.pc code 9) 0x7f7fffff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 10) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 10)
      [0x0F, 0x86, 0xB2, 0x00, 0x00, 0x00] (t_b1 place___rem_pio2f) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x86, 0xB2, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___rem_pio2f.pc code 10) 6 0xb2))
    (fun _ => (jcc_rel32_effect_exact (place___rem_pio2f.pc code 10) 6 0xb2))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2f.blockAddr code 10) (fall := place___rem_pio2f.blockAddr code 2) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 11) (subssXmmXmmEffect (π.pc code 11) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 11) (subssXmmXmmEffect (π.pc code 11) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 11) (FpMasked (fun s => s.RIP = (π.pc code 11))) (subssXmmXmmEffect (π.pc code 11) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.nil)))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place___rem_pio2f.pc code 11)
      [0xF3, 0x0F, 0x5C, 0xC0] (o_b2_0 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 12) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 11) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 11))) (subssXmmXmmEffect (place___rem_pio2f.pc code 11) 4 0 0)
      [.xmm 0, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((subssXmmXmmEffect_footprint (place___rem_pio2f.pc code 11) 4 0 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5C, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (subss_xmm_xmm_effect_step (place___rem_pio2f.pc code 11) 0xc0 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (subss_xmm_xmm_effect_exact (place___rem_pio2f.pc code 11) 0xc0 (by kernel_decide)) subssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 12) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 12) (xorR32R32Effect (π.pc code 12) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (xorR32R32Effect (π.pc code 12) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 12)
      [0x31, 0xC0] (o_b2_1 place___rem_pio2f)
      rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 13) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 12) (fun s => s.RIP = (place___rem_pio2f.pc code 12)) (xorR32R32Effect (place___rem_pio2f.pc code 12) 2 0 0)
      [] [] [.reg 0, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___rem_pio2f.pc code 12) 2 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place___rem_pio2f.pc code 12) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place___rem_pio2f.pc code 12) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 13) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.out (π.pc code 13) (cvtss2sdXmmXmmEffect (π.pc code 13) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 56, 55]
    (.letOp (n := 61) (.out (π.pc code 13) (cvtss2sdXmmXmmEffect (π.pc code 13) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 56, 55]
    (.letOp (n := 62) (.exec (π.pc code 13) (FpMasked (fun s => s.RIP = (π.pc code 13))) (cvtss2sdXmmXmmEffect (π.pc code 13) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[56, 56, 55]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩))))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 13)
      [0xF3, 0x0F, 0x5A, 0xC0] (t_b2 place___rem_pio2f) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 13) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 13))) (cvtss2sdXmmXmmEffect (place___rem_pio2f.pc code 13) 4 0 0)
      [.xmm 0, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvtss2sdXmmXmmEffect_footprint (place___rem_pio2f.pc code 13) 4 0 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5A, 0xC0]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_step (place___rem_pio2f.pc code 13) 0xc0 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 13) 0xc0 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 60) (InstrLastInside.out (n := 60) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 61) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 62) (ρ' := rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2f.pc code 14)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 63) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (π.pc code 14) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.nil)

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place___rem_pio2f.pc code 14)
      [0xF2, 0x0F, 0x11, 0x03] (o_b3_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 15) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 14) (ForAllInputs (DataStorePre (place___rem_pio2f.pc code 14) (fun s => AddrMode.addr (.base 3 .none) s ((place___rem_pio2f.pc code 14) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (place___rem_pio2f.pc code 14) 4 0 (.base 3 .none))
      [.xmm 0, .gpr 3] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place___rem_pio2f.pc code 14) 4 0 (.base 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x03]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data (place___rem_pio2f.pc code 14) 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data (place___rem_pio2f.pc code 14) 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 15) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 15) (addR64Imm8Effect (π.pc code 15) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (addR64Imm8Effect (π.pc code 15) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 15)
      [0x48, 0x83, 0xC4, 0x18] (o_b3_1 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 16) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 15) (fun s => s.RIP = (place___rem_pio2f.pc code 15)) (addR64Imm8Effect (place___rem_pio2f.pc code 15) 4 0x18)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___rem_pio2f.pc code 15) 4 0x18).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC4, 0x18]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___rem_pio2f.pc code 15) 0x48 0xc4 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___rem_pio2f.pc code 15) 0x48 0xc4 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 16) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 1 3) (Reg.operands [.gpr 4] [])) #v[56]
    (.nil)))

theorem instr_b3_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 16)
      [0x5B] (o_b3_2 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 17) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 16) (ForAllInputs (DataPopPre (place___rem_pio2f.pc code 16))) (popR64Effect (place___rem_pio2f.pc code 16) 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___rem_pio2f.pc code 16) 1 3).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5B]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___rem_pio2f.pc code 16) 0x5b (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___rem_pio2f.pc code 16) 0x5b (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 17) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 17) (ForAllInputs (DataPopPre (π.pc code 17))) (popR64Effect (π.pc code 17) 1 5) (Reg.operands [.gpr 4] [])) #v[59]
    (.nil)))

theorem instr_b3_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 17)
      [0x5D] (o_b3_3 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 62), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 18) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 17) (ForAllInputs (DataPopPre (place___rem_pio2f.pc code 17))) (popR64Effect (place___rem_pio2f.pc code 17) 1 5)
      [.gpr 4] [] [.reg 5, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___rem_pio2f.pc code 17) 1 5).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5D]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___rem_pio2f.pc code 17) 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___rem_pio2f.pc code 17) 0x5d (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 62), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 18) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[62]
    (.letOp (n := 65) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[62]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 65), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67) (some ⟨64, by decide⟩)))))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 62), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 18)
      [0xC3] (t_b3 place___rem_pio2f) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 18) (ForAllInputs (DataRetPre (place___rem_pio2f.pc code 18))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place___rem_pio2f.pc code 18)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place___rem_pio2f.pc code 18))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place___rem_pio2f.pc code 18))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 64) (InstrLastInside.out (n := 64) f4 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 65) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 65), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f4 r4 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b4_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 19) (movsdXmmM64Effect (π.pc code 19) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 19) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 19) 8 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 4)) (place___rem_pio2f.pc code 19)
      [0xF2, 0x0F, 0x10, 0x0D, 0xCC, 0x4F, 0x00, 0x00] (o_b4_0 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 20) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 19) (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 19) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 0)) s ((place___rem_pio2f.pc code 19) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2f.pc code 19) 8 1 (.rip (place___rem_pio2f.rel32 code 0)))
      [] [] [.xmm 1, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2f.pc code 19) 8 1 (.rip (place___rem_pio2f.rel32 code 0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x0D, 0xCC, 0x4F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 19) 1 (.rip (place___rem_pio2f.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 19) 1 (.rip (place___rem_pio2f.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 20) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 20) (pxorXmmXmmEffect (π.pc code 20) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (pxorXmmXmmEffect (π.pc code 20) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.nil))

theorem instr_b4_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 20)
      [0x66, 0x0F, 0xEF, 0xD2] (o_b4_1 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 21) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 20) (fun s => s.RIP = (place___rem_pio2f.pc code 20)) (pxorXmmXmmEffect (place___rem_pio2f.pc code 20) 4 2 2)
      [.xmm 2, .xmm 2] [] [.xmm 2, .rip] :=
    ((pxorXmmXmmEffect_footprint (place___rem_pio2f.pc code 20) 4 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place___rem_pio2f.pc code 20) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place___rem_pio2f.pc code 20) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 21) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 21) (movsdXmmM64Effect (π.pc code 21) 8 3 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 21) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 21) 8 3 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 21)
      [0xF2, 0x0F, 0x10, 0x1D, 0xD0, 0x4F, 0x00, 0x00] (o_b4_2 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 22) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 21) (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 21) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 1)) s ((place___rem_pio2f.pc code 21) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2f.pc code 21) 8 3 (.rip (place___rem_pio2f.rel32 code 1)))
      [] [] [.xmm 3, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2f.pc code 21) 8 3 (.rip (place___rem_pio2f.rel32 code 1))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x1D, 0xD0, 0x4F, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 21) 3 (.rip (place___rem_pio2f.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 21) 3 (.rip (place___rem_pio2f.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 22) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 22) (cvtss2sdXmmXmmEffect (π.pc code 22) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 23, 39]
    (.letOp (n := 62) (.out (π.pc code 22) (cvtss2sdXmmXmmEffect (π.pc code 22) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[57, 23, 39]
    (.letOp (n := 63) (.exec (π.pc code 22) (FpMasked (fun s => s.RIP = (π.pc code 22))) (cvtss2sdXmmXmmEffect (π.pc code 22) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[57, 23, 39]
    (.nil)))

theorem instr_b4_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 22)
      [0xF3, 0x0F, 0x5A, 0xD0] (o_b4_3 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 23) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 22) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 22))) (cvtss2sdXmmXmmEffect (place___rem_pio2f.pc code 22) 4 2 0)
      [.xmm 2, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((cvtss2sdXmmXmmEffect_footprint (place___rem_pio2f.pc code 22) 4 2 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5A, 0xD0]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_step (place___rem_pio2f.pc code 22) 0xd0 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 22) 0xd0 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 23) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 23) (movsdXmmM64Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 23) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b4_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 23)
      [0xF2, 0x0F, 0x10, 0x05, 0xBC, 0x4F, 0x00, 0x00] (o_b4_4 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 24) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 23) (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 23) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 2)) s ((place___rem_pio2f.pc code 23) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2f.pc code 23) 8 0 (.rip (place___rem_pio2f.rel32 code 2)))
      [] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2f.pc code 23) 8 0 (.rip (place___rem_pio2f.rel32 code 2))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x05, 0xBC, 0x4F, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 23) 0 (.rip (place___rem_pio2f.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 23) 0 (.rip (place___rem_pio2f.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 24) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 24) (mulsdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 62, 61]
    (.letOp (n := 67) (.out (π.pc code 24) (mulsdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[55, 62, 61]
    (.letOp (n := 68) (.exec (π.pc code 24) (FpMasked (fun s => s.RIP = (π.pc code 24))) (mulsdXmmXmmEffect (π.pc code 24) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[55, 62, 61]
    (.nil)))

theorem instr_b4_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 24)
      [0xF2, 0x0F, 0x59, 0xCA] (o_b4_5 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 67), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 25) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 24) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 24))) (mulsdXmmXmmEffect (place___rem_pio2f.pc code 24) 4 1 2)
      [.xmm 1, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 24) 4 1 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xCA]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 24) 0xca (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 24) 0xca (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f5 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 67), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 25) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 25) (addsdXmmXmmEffect (π.pc code 25) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[67, 64, 66]
    (.letOp (n := 70) (.out (π.pc code 25) (addsdXmmXmmEffect (π.pc code 25) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[67, 64, 66]
    (.letOp (n := 71) (.exec (π.pc code 25) (FpMasked (fun s => s.RIP = (π.pc code 25))) (addsdXmmXmmEffect (π.pc code 25) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[67, 64, 66]
    (.nil)))

theorem instr_b4_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 67), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 25)
      [0xF2, 0x0F, 0x58, 0xC8] (o_b4_6 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 70), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 26) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 25) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 25))) (addsdXmmXmmEffect (place___rem_pio2f.pc code 25) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 25) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xC8]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 25) 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 25) 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f6 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 70), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 26) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 26) (subsdXmmXmmEffect (π.pc code 26) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[70, 64, 69]
    (.letOp (n := 73) (.out (π.pc code 26) (subsdXmmXmmEffect (π.pc code 26) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[70, 64, 69]
    (.letOp (n := 74) (.exec (π.pc code 26) (FpMasked (fun s => s.RIP = (π.pc code 26))) (subsdXmmXmmEffect (π.pc code 26) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[70, 64, 69]
    (.nil)))

theorem instr_b4_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 70), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 26)
      [0xF2, 0x0F, 0x5C, 0xC8] (o_b4_7 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 27) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 26) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 26))) (subsdXmmXmmEffect (place___rem_pio2f.pc code 26) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((subsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 26) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xC8]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 26) 0xc8 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 26) 0xc8 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f7 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 27) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b4_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 27) (movapdXmmXmmEffect (π.pc code 27) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[62]
    (.letOp (n := 76) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movapdXmmXmmEffect (π.pc code 27) 4 0 2) (Reg.operands [.xmm 2] [])) #v[62]
    (.nil))

theorem instr_b4_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 27)
      [0x66, 0x0F, 0x28, 0xC2] (o_b4_8 place___rem_pio2f)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 28) := by
  have f8 := (spec_660F28C2 (place___rem_pio2f.pc code 27)).facts
  have r8 := (spec_660F28C2 (place___rem_pio2f.pc code 27)).run cm blockCode
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 28) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.out (π.pc code 28) (movapdXmmXmmEffect (π.pc code 28) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 1] []) (.reg (.xmm 4))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movapdXmmXmmEffect (π.pc code 28) 4 4 1) (Reg.operands [.xmm 1] [])) #v[73]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (27, 77), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 28)
      [0x66, 0x0F, 0x28, 0xE1] (t_b4 place___rem_pio2f) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 28) (fun s => s.RIP = (place___rem_pio2f.pc code 28)) (movapdXmmXmmEffect (place___rem_pio2f.pc code 28) 4 4 1)
      [.xmm 1] [] [.xmm 4, .rip] :=
    ((movapdXmmXmmEffect_footprint (place___rem_pio2f.pc code 28) 4 4 1).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xE1]) f9
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place___rem_pio2f.pc code 28) 0xe1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 28) 0xe1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 77) (InstrLastInside.out (n := 77) f9 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 78) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (27, 77), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2f.pc code 29)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 79) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 29) (cvttsd2siR32XmmEffect (π.pc code 29) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 29) (cvttsd2siR32XmmEffect (π.pc code 29) 4 0 1) (EffectPart.reads (.reg (.gpr 0)) [.xmm 1, .mxcsr] []) (.reg (.gpr 0))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 29) (FpMasked (fun s => s.RIP = (π.pc code 29))) (cvttsd2siR32XmmEffect (π.pc code 29) 4 0 1) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.nil)))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place___rem_pio2f.pc code 29)
      [0xF2, 0x0F, 0x2C, 0xC1] (o_b5_0 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 30) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 29) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 29))) (cvttsd2siR32XmmEffect (place___rem_pio2f.pc code 29) 4 0 1)
      [.xmm 1, .mxcsr] [] [.mxcsr, .reg 0, .rip] :=
    ((cvttsd2siR32XmmEffect_footprint (place___rem_pio2f.pc code 29) 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2C, 0xC1]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvttsd2si_r32_xmm_effect_step (place___rem_pio2f.pc code 29) 0xc1 (by kernel_decide)) cvttsd2siR32XmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvttsd2si_r32_xmm_effect_exact (place___rem_pio2f.pc code 29) 0xc1 (by kernel_decide)) cvttsd2siR32XmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 30) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 30) (mulsdXmmXmmEffect (π.pc code 30) 4 4 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[27, 26, 55]
    (.letOp (n := 59) (.out (π.pc code 30) (mulsdXmmXmmEffect (π.pc code 30) 4 4 3) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 3, .mxcsr] []) (.reg (.xmm 4))) #v[27, 26, 55]
    (.letOp (n := 60) (.exec (π.pc code 30) (FpMasked (fun s => s.RIP = (π.pc code 30))) (mulsdXmmXmmEffect (π.pc code 30) 4 4 3) (Reg.operands [.xmm 4, .xmm 3, .mxcsr] [])) #v[27, 26, 55]
    (.nil)))

theorem instr_b5_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 30)
      [0xF2, 0x0F, 0x59, 0xE3] (o_b5_1 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 31) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 30) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 30))) (mulsdXmmXmmEffect (place___rem_pio2f.pc code 30) 4 4 3)
      [.xmm 4, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 30) 4 4 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xE3]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 30) 0xe3 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 30) 0xe3 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 31) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[23, 59, 58]
    (.letOp (n := 62) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[23, 59, 58]
    (.letOp (n := 63) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (subsdXmmXmmEffect (π.pc code 31) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[23, 59, 58]
    (.nil)))

theorem instr_b5_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 31)
      [0xF2, 0x0F, 0x5C, 0xC4] (o_b5_2 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 32) := by
  have f2 := (spec_F20F5CC4 (place___rem_pio2f.pc code 31)).facts
  have r2 := (spec_F20F5CC4 (place___rem_pio2f.pc code 31)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 32) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 32) (movsdXmmM64Effect (π.pc code 32) 8 4 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 32) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 32) 8 4 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 32)
      [0xF2, 0x0F, 0x10, 0x25, 0xA4, 0x4F, 0x00, 0x00] (o_b5_3 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 64), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 33) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 32) (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 32) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 3)) s ((place___rem_pio2f.pc code 32) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2f.pc code 32) 8 4 (.rip (place___rem_pio2f.rel32 code 3)))
      [] [] [.xmm 4, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2f.pc code 32) 8 4 (.rip (place___rem_pio2f.rel32 code 3))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x25, 0xA4, 0x4F, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 32) 4 (.rip (place___rem_pio2f.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 32) 4 (.rip (place___rem_pio2f.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f3 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 64), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 33) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 33) (mulsdXmmXmmEffect (π.pc code 33) 4 4 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[64, 24, 61]
    (.letOp (n := 67) (.out (π.pc code 33) (mulsdXmmXmmEffect (π.pc code 33) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.xmm 4))) #v[64, 24, 61]
    (.letOp (n := 68) (.exec (π.pc code 33) (FpMasked (fun s => s.RIP = (π.pc code 33))) (mulsdXmmXmmEffect (π.pc code 33) 4 4 1) (Reg.operands [.xmm 4, .xmm 1, .mxcsr] [])) #v[64, 24, 61]
    (.nil)))

theorem instr_b5_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 64), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 33)
      [0xF2, 0x0F, 0x59, 0xE1] (o_b5_4 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 34) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 33) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 33))) (mulsdXmmXmmEffect (place___rem_pio2f.pc code 33) 4 4 1)
      [.xmm 4, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 33) 4 4 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xE1]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 33) 0xe1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 33) 0xe1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f4 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 34) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 34) (subsdXmmXmmEffect (π.pc code 34) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[62, 67, 66]
    (.letOp (n := 70) (.out (π.pc code 34) (subsdXmmXmmEffect (π.pc code 34) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[62, 67, 66]
    (.letOp (n := 71) (.exec (π.pc code 34) (FpMasked (fun s => s.RIP = (π.pc code 34))) (subsdXmmXmmEffect (π.pc code 34) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[62, 67, 66]
    (.nil)))

theorem instr_b5_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 34)
      [0xF2, 0x0F, 0x5C, 0xC4] (o_b5_5 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 35) := by
  have f5 := (spec_F20F5CC4 (place___rem_pio2f.pc code 34)).facts
  have r5 := (spec_F20F5CC4 (place___rem_pio2f.pc code 34)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 35) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 35) (movsdXmmM64Effect (π.pc code 35) 8 4 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 73) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 35) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 35) 8 4 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b5_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 35)
      [0xF2, 0x0F, 0x10, 0x25, 0x9C, 0x4F, 0x00, 0x00] (o_b5_6 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 36) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 35) (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 35) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 4)) s ((place___rem_pio2f.pc code 35) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2f.pc code 35) 8 4 (.rip (place___rem_pio2f.rel32 code 4)))
      [] [] [.xmm 4, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2f.pc code 35) 8 4 (.rip (place___rem_pio2f.rel32 code 4))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x25, 0x9C, 0x4F, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 35) 4 (.rip (place___rem_pio2f.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 35) 4 (.rip (place___rem_pio2f.rel32 code 4)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f6 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 36) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b5_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 78 :=
  .letOp (n := 74) (.out (π.pc code 36) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[72, 70, 69]
    (.letOp (n := 75) (.out (π.pc code 36) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (EffectPart.reads (.flag .CF) [.xmm 4, .xmm 0, .mxcsr] []) (.flag .CF)) #v[72, 70, 69]
    (.letOp (n := 76) (.out (π.pc code 36) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (EffectPart.reads (.flag .ZF) [.xmm 4, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[72, 70, 69]
    (.letOp (n := 77) (.exec (π.pc code 36) (FpMasked (fun s => s.RIP = (π.pc code 36))) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (Reg.operands [.xmm 4, .xmm 0, .mxcsr] [])) #v[72, 70, 69]
    (.nil))))

theorem instr_b5_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 36)
      [0x66, 0x0F, 0x2F, 0xE0] (o_b5_7 place___rem_pio2f)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 37) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 36) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 36))) (comisdXmmXmmEffect (place___rem_pio2f.pc code 36) 4 4 0)
      [.xmm 4, .xmm 0, .mxcsr] [] [.mxcsr, .flags, .rip] :=
    ((comisdXmmXmmEffect_footprint (place___rem_pio2f.pc code 36) 4 4 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x2F, 0xE0]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (comisd_xmm_xmm_effect_step (place___rem_pio2f.pc code 36) 0xe0 (by kernel_decide)) comisdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (comisd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 36) 0xe0 (by kernel_decide)) comisdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 75) f7 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 76) f7 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 37) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 78 :=
  .letOp (n := 78) (.pure (condOp 7)) #v[75, 76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 8, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 6, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 78) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 37)
      [0x77, 0x17] (t_b5 place___rem_pio2f) := by
  have r8 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x77, 0x17])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2f.pc code 37) 7 0x17))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2f.pc code 37) 7 0x17))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 78) r8 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2f.blockAddr code 8) (fall := place___rem_pio2f.blockAddr code 6) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 38) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 38) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.flag .CF) [.xmm 0, .mxcsr] []) (.flag .CF)) #v[23, 39]
    (.letOp (n := 57) (.out (π.pc code 38) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.flag .ZF) [.xmm 0, .mxcsr] []) (.flag .ZF)) #v[23, 39]
    (.letOp (n := 58) (.exec (π.pc code 38) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 8))) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.nil))))

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place___rem_pio2f.pc code 38)
      [0x66, 0x0F, 0x2F, 0x05, 0x96, 0x4F, 0x00, 0x00] (o_b6_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 39) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 38) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 38) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 5)) s ((place___rem_pio2f.pc code 38) + BitVec.ofNat 64 8)) 8))) (comisdXmmM64Effect (place___rem_pio2f.pc code 38) 8 0 (.rip (place___rem_pio2f.rel32 code 5)))
      [.xmm 0, .mxcsr] [] [.mxcsr, .flags, .rip] :=
    ((comisdXmmM64Effect_footprint (place___rem_pio2f.pc code 38) 8 0 (.rip (place___rem_pio2f.rel32 code 5))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x2F, 0x05, 0x96, 0x4F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (comisd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 38) 0 (.rip (place___rem_pio2f.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) comisdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (comisd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 38) 0 (.rip (place___rem_pio2f.rel32 code 5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) comisdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 39) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 6)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 39)
      [0x76, 0x8D] (t_b6 place___rem_pio2f) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0x8D])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2f.pc code 39) 6 0x8d))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2f.pc code 39) 6 0x8d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2f.blockAddr code 3) (fall := place___rem_pio2f.blockAddr code 7) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b7_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 1 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 1 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 40) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 40) 8 1 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.nil)))

theorem instr_b7_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 7)) (place___rem_pio2f.pc code 40)
      [0xF2, 0x0F, 0x58, 0x0D, 0xF4, 0x4E, 0x00, 0x00] (o_b7_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 41) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 40) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 40) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 6)) s ((place___rem_pio2f.pc code 40) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (place___rem_pio2f.pc code 40) 8 1 (.rip (place___rem_pio2f.rel32 code 6)))
      [.xmm 1, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addsdXmmM64Effect_footprint (place___rem_pio2f.pc code 40) 8 1 (.rip (place___rem_pio2f.rel32 code 6))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0x0D, 0xF4, 0x4E, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 40) 1 (.rip (place___rem_pio2f.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (addsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 40) 1 (.rip (place___rem_pio2f.rel32 code 6)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 41) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b7_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 41) (addR32Imm8Effect (π.pc code 41) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (addR32Imm8Effect (π.pc code 41) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b7_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 41)
      [0x83, 0xC0, 0x01] (o_b7_1 place___rem_pio2f)
      rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 42) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 41) (fun s => s.RIP = (place___rem_pio2f.pc code 41)) (addR32Imm8Effect (place___rem_pio2f.pc code 41) 3 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place___rem_pio2f.pc code 41) 3 0 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC0, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place___rem_pio2f.pc code 41) 0xc0 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place___rem_pio2f.pc code 41) 0xc0 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 42) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b7 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 9, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 42)
      [0xEB, 0x0B] (t_b7 place___rem_pio2f) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x0B])
    (fun hl => (jmp_rel8_effect_step_data (place___rem_pio2f.pc code 42) 0xb (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___rem_pio2f.pc code 42) 0xb (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2f.blockAddr code 9) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 43) (subsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 43) (subsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 43) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 43) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 7))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.nil)))

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place___rem_pio2f.pc code 43)
      [0xF2, 0x0F, 0x5C, 0x0D, 0xE7, 0x4E, 0x00, 0x00] (o_b8_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 44) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 43) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 43) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 7)) s ((place___rem_pio2f.pc code 43) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (place___rem_pio2f.pc code 43) 8 1 (.rip (place___rem_pio2f.rel32 code 7)))
      [.xmm 1, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((subsdXmmM64Effect_footprint (place___rem_pio2f.pc code 43) 8 1 (.rip (place___rem_pio2f.rel32 code 7))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0x0D, 0xE7, 0x4E, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (subsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 43) 1 (.rip (place___rem_pio2f.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (subsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 43) 1 (.rip (place___rem_pio2f.rel32 code 7)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 44) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 44) (subR32Imm8Effect (π.pc code 44) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (subR32Imm8Effect (π.pc code 44) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 44)
      [0x83, 0xE8, 0x01] (t_b8 place___rem_pio2f) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 44) (fun s => s.RIP = (place___rem_pio2f.pc code 44)) (subR32Imm8Effect (place___rem_pio2f.pc code 44) 3 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((subR32Imm8Effect_footprint (place___rem_pio2f.pc code 44) 3 0 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE8, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm8_effect_step (place___rem_pio2f.pc code 44) 0xe8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm8_effect_exact (place___rem_pio2f.pc code 44) 0xe8 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2f.pc code 45)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 3 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[26, 24, 39]
    (.letOp (n := 56) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 3 1) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.xmm 3))) #v[26, 24, 39]
    (.letOp (n := 57) (.exec (π.pc code 45) (FpMasked (fun s => s.RIP = (π.pc code 45))) (mulsdXmmXmmEffect (π.pc code 45) 4 3 1) (Reg.operands [.xmm 3, .xmm 1, .mxcsr] [])) #v[26, 24, 39]
    (.nil)))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place___rem_pio2f.pc code 45)
      [0xF2, 0x0F, 0x59, 0xD9] (o_b9_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 46) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 45) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 45))) (mulsdXmmXmmEffect (place___rem_pio2f.pc code 45) 4 3 1)
      [.xmm 3, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 3, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 45) 4 3 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD9]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 45) 0xd9 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 45) 0xd9 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 46) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 46) (mulsdXmmM64Effect (π.pc code 46) 8 1 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 55]
    (.letOp (n := 59) (.out (π.pc code 46) (mulsdXmmM64Effect (π.pc code 46) 8 1 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 55]
    (.letOp (n := 60) (.exec (π.pc code 46) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 46) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 46) 8 1 (.rip (π.rel32 code 8))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 55]
    (.nil)))

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 46)
      [0xF2, 0x0F, 0x59, 0x0D, 0x60, 0x4F, 0x00, 0x00] (o_b9_1 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 47) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 46) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 46) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 8)) s ((place___rem_pio2f.pc code 46) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (place___rem_pio2f.pc code 46) 8 1 (.rip (place___rem_pio2f.rel32 code 8)))
      [.xmm 1, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmM64Effect_footprint (place___rem_pio2f.pc code 46) 8 1 (.rip (place___rem_pio2f.rel32 code 8))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0x0D, 0x60, 0x4F, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 46) 1 (.rip (place___rem_pio2f.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 46) 1 (.rip (place___rem_pio2f.rel32 code 8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 47) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 47) (subsdXmmXmmEffect (π.pc code 47) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[25, 56, 58]
    (.letOp (n := 62) (.out (π.pc code 47) (subsdXmmXmmEffect (π.pc code 47) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[25, 56, 58]
    (.letOp (n := 63) (.exec (π.pc code 47) (FpMasked (fun s => s.RIP = (π.pc code 47))) (subsdXmmXmmEffect (π.pc code 47) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[25, 56, 58]
    (.nil)))

theorem instr_b9_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 47)
      [0xF2, 0x0F, 0x5C, 0xD3] (o_b9_2 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 62), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 48) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 47) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 47))) (subsdXmmXmmEffect (place___rem_pio2f.pc code 47) 4 2 3)
      [.xmm 2, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((subsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 47) 4 2 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xD3]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 47) 0xd3 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 47) 0xd3 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 62), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 48) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 67 :=
  .letOp (n := 64) (.out (π.pc code 48) (subsdXmmXmmEffect (π.pc code 48) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 59, 61]
    (.letOp (n := 65) (.out (π.pc code 48) (subsdXmmXmmEffect (π.pc code 48) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[62, 59, 61]
    (.letOp (n := 66) (.exec (π.pc code 48) (FpMasked (fun s => s.RIP = (π.pc code 48))) (subsdXmmXmmEffect (π.pc code 48) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[62, 59, 61]
    (.nil)))

theorem instr_b9_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 62), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 48)
      [0xF2, 0x0F, 0x5C, 0xD1] (o_b9_3 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 49) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 48) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 48))) (subsdXmmXmmEffect (place___rem_pio2f.pc code 48) 4 2 1)
      [.xmm 2, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((subsdXmmXmmEffect_footprint (place___rem_pio2f.pc code 48) 4 2 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0xD1]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_step (place___rem_pio2f.pc code 48) 0xd1 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (subsd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 48) 0xd1 (by kernel_decide)) subsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 65) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 49) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 49) (movapdXmmXmmEffect (π.pc code 49) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movapdXmmXmmEffect (π.pc code 49) 4 0 2) (Reg.operands [.xmm 2] [])) #v[65]
    (.nil))

theorem instr_b9_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 49)
      [0x66, 0x0F, 0x28, 0xC2] (o_b9_4 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 50) := by
  have f4 := (spec_660F28C2 (place___rem_pio2f.pc code 49)).facts
  have r4 := (spec_660F28C2 (place___rem_pio2f.pc code 49)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 50) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 50)
      [0xE9, 0x58, 0xFF, 0xFF, 0xFF] (t_b9 place___rem_pio2f) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x58, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2f.pc code 50) 0xffffff58 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2f.pc code 50) 0xffffff58 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 69) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2f.blockAddr code 3) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 51) (movR32R32Effect (π.pc code 51) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR32R32Effect (π.pc code 51) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place___rem_pio2f.pc code 51)
      [0x89, 0xC2] (o_b10_0 place___rem_pio2f)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 52) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 51) (fun s => s.RIP = (place___rem_pio2f.pc code 51)) (movR32R32Effect (place___rem_pio2f.pc code 51) 2 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place___rem_pio2f.pc code 51) 2 2 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC2]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___rem_pio2f.pc code 51) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___rem_pio2f.pc code 51) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 52) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 52) (pxorXmmXmmEffect (π.pc code 52) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (pxorXmmXmmEffect (π.pc code 52) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b10_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 52)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b10_1 place___rem_pio2f)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 53) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 52) (fun s => s.RIP = (place___rem_pio2f.pc code 52)) (pxorXmmXmmEffect (place___rem_pio2f.pc code 52) 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] :=
    ((pxorXmmXmmEffect_footprint (place___rem_pio2f.pc code 52) 4 0 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place___rem_pio2f.pc code 52) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place___rem_pio2f.pc code 52) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 53) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 6 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 53)
      [0x48, 0x8D, 0x74, 0x24, 0x08] (o_b10_2 place___rem_pio2f)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 54) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 53) (fun s => s.RIP = (place___rem_pio2f.pc code 53)) (leaR64Effect (place___rem_pio2f.pc code 53) 6 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((leaR64Effect_footprint (place___rem_pio2f.pc code 53) 6 (.sib 4 none 0 (.d8 0x8))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x74, 0x24, 0x08]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___rem_pio2f.pc code 53) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___rem_pio2f.pc code 53) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 54) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b10_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 54)
      [0x48, 0x89, 0xE7] (o_b10_3 place___rem_pio2f)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 55) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 54) (fun s => s.RIP = (place___rem_pio2f.pc code 54)) (movR64R64Effect (place___rem_pio2f.pc code 54) 7 4)
      [.gpr 4] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place___rem_pio2f.pc code 54) 7 4).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xE7]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___rem_pio2f.pc code 54) 0x48 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___rem_pio2f.pc code 54) 0x48 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 55) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 55) (shrR32Effect (π.pc code 55) 3 2 23) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (shrR32Effect (π.pc code 55) 3 2 23) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b10_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 55)
      [0xC1, 0xEA, 0x17] (o_b10_4 place___rem_pio2f)
      rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 56) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 55) (fun s => s.RIP = (place___rem_pio2f.pc code 55)) (shrR32Effect (place___rem_pio2f.pc code 55) 3 2 23)
      [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR32Effect_footprint (place___rem_pio2f.pc code 55) 3 2 23).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xEA, 0x17]) f4
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step (place___rem_pio2f.pc code 55) 0xea 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact (place___rem_pio2f.pc code 55) 0xea 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 56) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 56) (xorR32R32Effect (π.pc code 56) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (xorR32R32Effect (π.pc code 56) 3 8 8) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b10_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 56)
      [0x45, 0x31, 0xC0] (o_b10_5 place___rem_pio2f)
      rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 57) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 56) (fun s => s.RIP = (place___rem_pio2f.pc code 56)) (xorR32R32Effect (place___rem_pio2f.pc code 56) 3 8 8)
      [] [] [.reg 8, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___rem_pio2f.pc code 56) 3 8).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xC0]) f5
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place___rem_pio2f.pc code 56) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place___rem_pio2f.pc code 56) 0x45 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 57) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 57) (subR32Imm32Effect (π.pc code 57) 6 2 0x96) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (subR32Imm32Effect (π.pc code 57) 6 2 0x96) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b10_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 57)
      [0x81, 0xEA, 0x96, 0x00, 0x00, 0x00] (o_b10_6 place___rem_pio2f)
      rmap%[(0, 0), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 58) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 57) (fun s => s.RIP = (place___rem_pio2f.pc code 57)) (subR32Imm32Effect (place___rem_pio2f.pc code 57) 6 2 0x96)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((subR32Imm32Effect_footprint (place___rem_pio2f.pc code 57) 6 2 0x96).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xEA, 0x96, 0x00, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm32_effect_step (place___rem_pio2f.pc code 57) 0xea 0x96 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm32_effect_exact (place___rem_pio2f.pc code 57) 0xea 0x96 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 58) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 2 1 2) (Reg.operands [.gpr 2] [])) #v[67]
    (.nil))

theorem instr_b10_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 58)
      [0x89, 0xD1] (o_b10_7 place___rem_pio2f)
      rmap%[(0, 0), (1, 69), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 59) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 58) (fun s => s.RIP = (place___rem_pio2f.pc code 58)) (movR32R32Effect (place___rem_pio2f.pc code 58) 2 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place___rem_pio2f.pc code 58) 2 1 2).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD1]) f7
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___rem_pio2f.pc code 58) 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___rem_pio2f.pc code 58) 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 69), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 59) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 59) (shlR32Effect (π.pc code 59) 3 1 23) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (shlR32Effect (π.pc code 59) 3 1 23) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[69]
    (.nil))

theorem instr_b10_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 69), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 59)
      [0xC1, 0xE1, 0x17] (o_b10_8 place___rem_pio2f)
      rmap%[(0, 0), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 60) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 59) (fun s => s.RIP = (place___rem_pio2f.pc code 59)) (shlR32Effect (place___rem_pio2f.pc code 59) 3 1 23)
      [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 1, .flags, .rip] :=
    ((shlR32Effect_footprint (place___rem_pio2f.pc code 59) 3 1 23).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC1, 0xE1, 0x17]) f8
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_effect_step (place___rem_pio2f.pc code 59) 0xe1 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_effect_exact (place___rem_pio2f.pc code 59) 0xe1 0x17 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 60) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 60) (subR32R32Effect (π.pc code 60) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 71]
    (.letOp (n := 74) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (subR32R32Effect (π.pc code 60) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 71]
    (.nil))

theorem instr_b10_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 60)
      [0x29, 0xC8] (o_b10_9 place___rem_pio2f)
      rmap%[(0, 73), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 61) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 60) (fun s => s.RIP = (place___rem_pio2f.pc code 60)) (subR32R32Effect (place___rem_pio2f.pc code 60) 2 0 1)
      [.gpr 0, .gpr 1] [] [.reg 0, .flags, .rip] :=
    ((subR32R32Effect_footprint (place___rem_pio2f.pc code 60) 2 0 1).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xC8]) f9
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place___rem_pio2f.pc code 60) 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place___rem_pio2f.pc code 60) 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 61) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 61) (movR32Imm32Effect (π.pc code 61) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 76) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR32Imm32Effect (π.pc code 61) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b10_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 73), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 61)
      [0xB9, 0x01, 0x00, 0x00, 0x00] (o_b10_10 place___rem_pio2f)
      rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 62) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 61) (fun s => s.RIP = (place___rem_pio2f.pc code 61)) (movR32Imm32Effect (place___rem_pio2f.pc code 61) 5 1 0x1)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place___rem_pio2f.pc code 61) 5 1 0x1).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x01, 0x00, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___rem_pio2f.pc code 61) 0xb9 (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___rem_pio2f.pc code 61) 0xb9 (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 62) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 62) (movdXmmR32Effect (π.pc code 62) 4 5 0) (EffectPart.reads (.reg (.xmm 5)) [.gpr 0] []) (.reg (.xmm 5))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movdXmmR32Effect (π.pc code 62) 4 5 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.nil))

theorem instr_b10_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 62)
      [0x66, 0x0F, 0x6E, 0xE8] (o_b10_11 place___rem_pio2f)
      rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 63) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 62) (fun s => s.RIP = (place___rem_pio2f.pc code 62)) (movdXmmR32Effect (place___rem_pio2f.pc code 62) 4 5 0)
      [.gpr 0] [] [.xmm 5, .rip] :=
    ((movdXmmR32Effect_footprint (place___rem_pio2f.pc code 62) 4 5 0).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6E, 0xE8]) f11
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_xmm_r32_effect_step (place___rem_pio2f.pc code 62) 0xe8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_xmm_r32_effect_exact (place___rem_pio2f.pc code 62) 0xe8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 63) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 82 :=
  .letOp (n := 79) (.out (π.pc code 63) (cvtss2sdXmmXmmEffect (π.pc code 63) 4 0 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[57, 77, 39]
    (.letOp (n := 80) (.out (π.pc code 63) (cvtss2sdXmmXmmEffect (π.pc code 63) 4 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 5, .mxcsr] []) (.reg (.xmm 0))) #v[57, 77, 39]
    (.letOp (n := 81) (.exec (π.pc code 63) (FpMasked (fun s => s.RIP = (π.pc code 63))) (cvtss2sdXmmXmmEffect (π.pc code 63) 4 0 5) (Reg.operands [.xmm 0, .xmm 5, .mxcsr] [])) #v[57, 77, 39]
    (.nil)))

theorem instr_b10_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 63)
      [0xF3, 0x0F, 0x5A, 0xC5] (o_b10_12 place___rem_pio2f)
      rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 64) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 63) (FpMasked (fun s => s.RIP = (place___rem_pio2f.pc code 63))) (cvtss2sdXmmXmmEffect (place___rem_pio2f.pc code 63) 4 0 5)
      [.xmm 0, .xmm 5, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvtss2sdXmmXmmEffect_footprint (place___rem_pio2f.pc code 63) 4 0 5).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5A, 0xC5]) f12
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_step (place___rem_pio2f.pc code 63) 0xc5 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtss2sd_xmm_xmm_effect_exact (place___rem_pio2f.pc code 63) 0xc5 (by kernel_decide)) cvtss2sdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 80) f12 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 81) (ρ' := rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 64) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 82 83 :=
  .letOp (n := 82) (.exec (π.pc code 64) (ForAllInputs (DataStorePre (π.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 64) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 64) 5 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[80, 4]
    (.nil)

theorem instr_b10_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 82) engineMachine cm blockCode rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 64)
      [0xF2, 0x0F, 0x11, 0x04, 0x24] (o_b10_13 place___rem_pio2f)
      rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 65) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 64) (ForAllInputs (DataStorePre (place___rem_pio2f.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___rem_pio2f.pc code 64) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (place___rem_pio2f.pc code 64) 5 0 (.sib 4 none 0 .none))
      [.xmm 0, .gpr 4] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place___rem_pio2f.pc code 64) 5 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x04, 0x24]) f13
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data (place___rem_pio2f.pc code 64) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data (place___rem_pio2f.pc code 64) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 82) (InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 65) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b10 (π : Placement) : Body LinuxUser.KernelData 83 :=
  .letOp (n := 83) (.out (π.pc code 65) (callEffect (fun _ => (π.sym "__rem_pio2_large")) (π.pc code 66)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 84) (.exec (π.pc code 65) (ForAllInputs (DataPushPre (π.pc code 65))) (callEffect (fun _ => (π.sym "__rem_pio2_large")) (π.pc code 66)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 85) (.const ⟨64, π.pc code 66⟩) #v[]
    (.terminate (.call ⟨.fn "__rem_pio2_large", RegMap.args [(0, 73), (1, 75), (2, 67), (3, 3), (4, 83), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 86⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 85) }))))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 83) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 65)
      [0xE8, 0x97, 0x26, 0x00, 0x00] (t_b10 place___rem_pio2f) := by
  have f14 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 65) (ForAllInputs (DataPushPre (place___rem_pio2f.pc code 65))) (callEffect (fun _ => (place___rem_pio2f.sym "__rem_pio2_large")) (place___rem_pio2f.pc code 66))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___rem_pio2f.pc code 65) (place___rem_pio2f.sym "__rem_pio2_large") (place___rem_pio2f.pc code 66)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r14 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x97, 0x26, 0x00, 0x00]) f14
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___rem_pio2f.pc code 65) 0x2697 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___rem_pio2f.pc code 65) 0x2697 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 83) (InstrLastInside.out (n := 83) f14 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 84) (ρ' := rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 83), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.sym "__rem_pio2_large") f14 r14 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 85) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 66) (movsdXmmM64Effect (π.pc code 66) 6 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 66) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 66) 6 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place___rem_pio2f.pc code 66)
      [0xF2, 0x0F, 0x10, 0x44, 0x24, 0x08] (o_b11_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 67) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 66) (ForAllInputs (DataLoadPre (place___rem_pio2f.pc code 66) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place___rem_pio2f.pc code 66) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (place___rem_pio2f.pc code 66) 6 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.xmm 0, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2f.pc code 66) 6 0 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x44, 0x24, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2f.pc code 66) 0 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2f.pc code 66) 0 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 67) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 67) (testR32R32Effect (π.pc code 67) 2 5 5) (EffectPart.reads (.flag .SF) [.gpr 5, .gpr 5] []) (.flag .SF)) #v[5, 5]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (testR32R32Effect (π.pc code 67) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.nil))

theorem instr_b11_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 67)
      [0x85, 0xED] (o_b11_1 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 68) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 67) (fun s => s.RIP = (place___rem_pio2f.pc code 67)) (testR32R32Effect (place___rem_pio2f.pc code 67) 2 5 5)
      [.gpr 5, .gpr 5] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place___rem_pio2f.pc code 67) 2 5 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xED]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place___rem_pio2f.pc code 67) 0xed (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place___rem_pio2f.pc code 67) 0xed (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 68) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 9)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 68)
      [0x0F, 0x89, 0x12, 0xFF, 0xFF, 0xFF] (t_b11 place___rem_pio2f) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x89, 0x12, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___rem_pio2f.pc code 68) 9 0xffffff12))
    (fun _ => (jcc_rel32_effect_exact (place___rem_pio2f.pc code 68) 9 0xffffff12))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2f.blockAddr code 3) (fall := place___rem_pio2f.blockAddr code 12) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 69) (xorpdXmmM128Effect (π.pc code 69) 8 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 69) (ForAllInputs (DataAlignedLoadPre (π.pc code 69) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 69) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 69) 8 0 (.rip (π.rel32 code 10))) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place___rem_pio2f.pc code 69)
      [0x66, 0x0F, 0x57, 0x05, 0xD1, 0x4D, 0x00, 0x00] (o_b12_0 place___rem_pio2f)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 70) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 69) (ForAllInputs (DataAlignedLoadPre (place___rem_pio2f.pc code 69) (fun s => AddrMode.addr (.rip (place___rem_pio2f.rel32 code 10)) s ((place___rem_pio2f.pc code 69) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (place___rem_pio2f.pc code 69) 8 0 (.rip (place___rem_pio2f.rel32 code 10)))
      [.xmm 0] [] [.xmm 0, .rip] :=
    ((xorpdXmmM128Effect_footprint (place___rem_pio2f.pc code 69) 8 0 (.rip (place___rem_pio2f.rel32 code 10))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x57, 0x05, 0xD1, 0x4D, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (xorpd_xmm_m128_effect_step_data (place___rem_pio2f.pc code 69) 0 (.rip (place___rem_pio2f.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (xorpd_xmm_m128_effect_exact_data (place___rem_pio2f.pc code 69) 0 (.rip (place___rem_pio2f.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 70) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 70) (negR32Effect (π.pc code 70) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (negR32Effect (π.pc code 70) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b12_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 70)
      [0xF7, 0xD8] (o_b12_1 place___rem_pio2f)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 71) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2f.pc code 70) (fun s => s.RIP = (place___rem_pio2f.pc code 70)) (negR32Effect (place___rem_pio2f.pc code 70) 2 0)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((negR32Effect_footprint (place___rem_pio2f.pc code 70) 2 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xD8]) f1
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step (place___rem_pio2f.pc code 70) 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact (place___rem_pio2f.pc code 70) 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2f.pc code 71) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b12 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2f.pc code 71)
      [0xE9, 0x03, 0xFF, 0xFF, 0xFF] (t_b12 place___rem_pio2f) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x03, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2f.pc code 71) 0xffffff03 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2f.pc code 71) 0xffffff03 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2f.blockAddr code 3) (by kernel_rfl) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x55] (o_b0_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x66, 0x0F, 0x7E, 0xC5] (o_b0_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 55), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x53] (o_b0_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x89, 0xE8] (o_b0_3 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x48, 0x89, 0xFB] (o_b0_4 π)
    (.cons rmap%[(0, 61), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x25, 0xFF, 0xFF, 0xFF, 0x7F] (o_b0_5 π)
    (.cons rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 59), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x48, 0x83, 0xEC, 0x18] (o_b0_6 π)
    (.cons rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x3D, 0xDA, 0x0F, 0xC9, 0x4D] (o_b0_7 π)
    (.last rmap%[(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x76, 0x20] 1 (t_b0 π)))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b0 place___rem_pio2f) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b0 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 0) (instrs_b0 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd819 27 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 0 (b0 place___rem_pio2f) (instrs_b0 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 9) [0x3D, 0xFF, 0xFF, 0x7F, 0x7F] (o_b1_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x0F, 0x86, 0xB2, 0x00, 0x00, 0x00] 1 (t_b1 π))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b1 place___rem_pio2f) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b1 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 1) (instrs_b1 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd834 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 1 (b1 place___rem_pio2f) (instrs_b1 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 11) [0xF3, 0x0F, 0x5C, 0xC0] (o_b2_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0x31, 0xC0] (o_b2_1 π)
    (.last rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0xF3, 0x0F, 0x5A, 0xC0] 1 (t_b2 π)))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b2 place___rem_pio2f) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b2 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 2) (instrs_b2 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd83f 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 2 (b2 place___rem_pio2f) (instrs_b2 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 14) [0xF2, 0x0F, 0x11, 0x03] (o_b3_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x48, 0x83, 0xC4, 0x18] (o_b3_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0x5B] (o_b3_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x5D] (o_b3_3 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 58), (4, 62), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0xC3] 1 (t_b3 π)))))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b3 place___rem_pio2f) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b3 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 3) (instrs_b3 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd849 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 3 (b3 place___rem_pio2f) (instrs_b3 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 4)) (π.pc code 19) [0xF2, 0x0F, 0x10, 0x0D, 0xCC, 0x4F, 0x00, 0x00] (o_b4_0 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0x66, 0x0F, 0xEF, 0xD2] (o_b4_1 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 21) [0xF2, 0x0F, 0x10, 0x1D, 0xD0, 0x4F, 0x00, 0x00] (o_b4_2 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 57), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 22) [0xF3, 0x0F, 0x5A, 0xD0] (o_b4_3 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 23) [0xF2, 0x0F, 0x10, 0x05, 0xBC, 0x4F, 0x00, 0x00] (o_b4_4 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 55), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 24) [0xF2, 0x0F, 0x59, 0xCA] (o_b4_5 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 67), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 25) [0xF2, 0x0F, 0x58, 0xC8] (o_b4_6 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 70), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 26) [0xF2, 0x0F, 0x5C, 0xC8] (o_b4_7 π)
    (.cons rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 27) [0x66, 0x0F, 0x28, 0xC2] (o_b4_8 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 28) [0x66, 0x0F, 0x28, 0xE1] 1 (t_b4 π))))))))))

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b4 place___rem_pio2f) :=
  .cons (instr_b4_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b4_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b4 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b4 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 4) (instrs_b4 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd854 52 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 4 (b4 place___rem_pio2f) (instrs_b4 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 29) [0xF2, 0x0F, 0x2C, 0xC1] (o_b5_0 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 30) [0xF2, 0x0F, 0x59, 0xE3] (o_b5_1 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 31) [0xF2, 0x0F, 0x5C, 0xC4] (o_b5_2 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 32) [0xF2, 0x0F, 0x10, 0x25, 0xA4, 0x4F, 0x00, 0x00] (o_b5_3 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 64), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 33) [0xF2, 0x0F, 0x59, 0xE1] (o_b5_4 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 34) [0xF2, 0x0F, 0x5C, 0xC4] (o_b5_5 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 35) [0xF2, 0x0F, 0x10, 0x25, 0x9C, 0x4F, 0x00, 0x00] (o_b5_6 π)
    (.cons rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 36) [0x66, 0x0F, 0x2F, 0xE0] (o_b5_7 π)
    (.last rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 37) [0x77, 0x17] 1 (t_b5 π)))))))))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b5 place___rem_pio2f) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b5_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b5 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 5) (instrs_b5 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd888 42 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 5 (b5 place___rem_pio2f) (instrs_b5 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 38) [0x66, 0x0F, 0x2F, 0x05, 0x96, 0x4F, 0x00, 0x00] (o_b6_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 39) [0x76, 0x8D] 1 (t_b6 π))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b6 place___rem_pio2f) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b6 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 6) (instrs_b6 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd8b2 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 6 (b6 place___rem_pio2f) (instrs_b6 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 7)) (π.pc code 40) [0xF2, 0x0F, 0x58, 0x0D, 0xF4, 0x4E, 0x00, 0x00] (o_b7_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 41) [0x83, 0xC0, 0x01] (o_b7_1 π)
    (.last rmap%[(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 42) [0xEB, 0x0B] 1 (t_b7 π)))

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b7 place___rem_pio2f) :=
  .cons (instr_b7_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b7_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b7 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b7 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 7) (instrs_b7 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd8bc 13 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 7 (b7 place___rem_pio2f) (instrs_b7 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 43) [0xF2, 0x0F, 0x5C, 0x0D, 0xE7, 0x4E, 0x00, 0x00] (o_b8_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 44) [0x83, 0xE8, 0x01] 1 (t_b8 π))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b8 place___rem_pio2f) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b8 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 8) (instrs_b8 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd8c9 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 8 (b8 place___rem_pio2f) (instrs_b8 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 45) [0xF2, 0x0F, 0x59, 0xD9] (o_b9_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 46) [0xF2, 0x0F, 0x59, 0x0D, 0x60, 0x4F, 0x00, 0x00] (o_b9_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 47) [0xF2, 0x0F, 0x5C, 0xD3] (o_b9_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 62), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 48) [0xF2, 0x0F, 0x5C, 0xD1] (o_b9_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 49) [0x66, 0x0F, 0x28, 0xC2] (o_b9_4 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 50) [0xE9, 0x58, 0xFF, 0xFF, 0xFF] 1 (t_b9 π))))))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b9 place___rem_pio2f) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b9 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 9) (instrs_b9 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd8d4 29 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 9 (b9 place___rem_pio2f) (instrs_b9 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_b10 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 10)) (π.pc code 51) [0x89, 0xC2] (o_b10_0 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 52) [0x66, 0x0F, 0xEF, 0xC0] (o_b10_1 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 53) [0x48, 0x8D, 0x74, 0x24, 0x08] (o_b10_2 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 54) [0x48, 0x89, 0xE7] (o_b10_3 π)
    (.cons rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 55) [0xC1, 0xEA, 0x17] (o_b10_4 π)
    (.cons rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 56) [0x45, 0x31, 0xC0] (o_b10_5 π)
    (.cons rmap%[(0, 0), (2, 63), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 57) [0x81, 0xEA, 0x96, 0x00, 0x00, 0x00] (o_b10_6 π)
    (.cons rmap%[(0, 0), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 58) [0x89, 0xD1] (o_b10_7 π)
    (.cons rmap%[(0, 0), (1, 69), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 59) [0xC1, 0xE1, 0x17] (o_b10_8 π)
    (.cons rmap%[(0, 0), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 60) [0x29, 0xC8] (o_b10_9 π)
    (.cons rmap%[(0, 73), (1, 71), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 61) [0xB9, 0x01, 0x00, 0x00, 0x00] (o_b10_10 π)
    (.cons rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 62) [0x66, 0x0F, 0x6E, 0xE8] (o_b10_11 π)
    (.cons rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 63) [0xF3, 0x0F, 0x5A, 0xC5] (o_b10_12 π)
    (.cons rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 64) [0xF2, 0x0F, 0x11, 0x04, 0x24] (o_b10_13 π)
    (.last rmap%[(0, 73), (1, 75), (2, 67), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 65) [0xE8, 0x97, 0x26, 0x00, 0x00] 1 (t_b10 π)))))))))))))))

theorem instrs_b10_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b10 place___rem_pio2f) :=
  .cons (instr_b10_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_9 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_10 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_11 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_12 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b10_13 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b10 cm blockCode) (List.cons_ne_nil _ _)))))))))))))))

theorem code_b10 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 10) (instrs_b10 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd8f1 56 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 10 (b10 place___rem_pio2f) (instrs_b10 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b10_lockstep cm _, fun x hx => hcode x (code_b10 x hx)⟩

noncomputable def instrs_b11 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 11)) (π.pc code 66) [0xF2, 0x0F, 0x10, 0x44, 0x24, 0x08] (o_b11_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 67) [0x85, 0xED] (o_b11_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 68) [0x0F, 0x89, 0x12, 0xFF, 0xFF, 0xFF] 1 (t_b11 π)))

theorem instrs_b11_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b11 place___rem_pio2f) :=
  .cons (instr_b11_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b11_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b11 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b11 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 11) (instrs_b11 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd929 14 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 11 (b11 place___rem_pio2f) (instrs_b11 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b11_lockstep cm _, fun x hx => hcode x (code_b11 x hx)⟩

noncomputable def instrs_b12 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 12)) (π.pc code 69) [0x66, 0x0F, 0x57, 0x05, 0xD1, 0x4D, 0x00, 0x00] (o_b12_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 70) [0xF7, 0xD8] (o_b12_1 π)
    (.last rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 71) [0xE9, 0x03, 0xFF, 0xFF, 0xFF] 1 (t_b12 π)))

theorem instrs_b12_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f)) blockCode (instrs_b12 place___rem_pio2f) :=
  .cons (instr_b12_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b12_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b12 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b12 : ∀ x ∈ codeRange (place___rem_pio2f.blockAddr code 12) (instrs_b12 place___rem_pio2f).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd937 15 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 12 (b12 place___rem_pio2f) (instrs_b12 place___rem_pio2f) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b12_lockstep cm _, fun x hx => hcode x (code_b12 x hx)⟩

noncomputable def instrs_from12 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b12 place___rem_pio2f]

theorem blocks_from12 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 12 instrs_from12 :=
  .cons (by kernel_rfl) (block_b12 cm hcode) (.nil (blocks_past place___rem_pio2f))

noncomputable def instrs_from11 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b11 place___rem_pio2f :: instrs_from12

theorem blocks_from11 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 11 instrs_from11 :=
  .cons (by kernel_rfl) (block_b11 cm hcode) (blocks_from12 cm hcode)

noncomputable def instrs_from10 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b10 place___rem_pio2f :: instrs_from11

theorem blocks_from10 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 10 instrs_from10 :=
  .cons (by kernel_rfl) (block_b10 cm hcode) (blocks_from11 cm hcode)

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b9 place___rem_pio2f :: instrs_from10

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (blocks_from10 cm hcode)

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place___rem_pio2f :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place___rem_pio2f :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place___rem_pio2f :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place___rem_pio2f :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place___rem_pio2f :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place___rem_pio2f :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place___rem_pio2f :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place___rem_pio2f :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place___rem_pio2f :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___rem_pio2f ctx (ir place___rem_pio2f) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__rem_pio2f
