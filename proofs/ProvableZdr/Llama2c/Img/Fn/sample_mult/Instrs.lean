/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.sample_mult
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.sample_mult

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_C3 (p : BitVec 64) :
    EngineSpec p [0xC3] (ForAllInputs (DataRetPre p)) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data p)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data p)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((retEffect_footprint p).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 0) (testR32R32Effect (π.pc code 0) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.out (π.pc code 0) (testR32R32Effect (π.pc code 0) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[6, 6]
    (.letOp (n := 57) (.out (π.pc code 0) (testR32R32Effect (π.pc code 0) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[6, 6]
    (.letOp (n := 58) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (testR32R32Effect (π.pc code 0) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.nil))))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_sample_mult.pc code 0)
      [0x85, 0xF6] (o_b0_0 place_sample_mult)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 0) (fun s => s.RIP = (place_sample_mult.pc code 0)) (testR32R32Effect (place_sample_mult.pc code 0) 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_sample_mult.pc code 0) 2 6 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place_sample_mult.pc code 0) 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place_sample_mult.pc code 0) 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 1)
      [0x7E, 0x24] (t_b0 place_sample_mult) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x24])
    (fun _ => (jcc_rel8_effect_step (place_sample_mult.pc code 1) 14 0x24))
    (fun _ => (jcc_rel8_effect_exact (place_sample_mult.pc code 1) 14 0x24))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_sample_mult.blockAddr code 5) (fall := place_sample_mult.blockAddr code 1) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 2) (movsxdR64R32Effect (π.pc code 2) 3 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movsxdR64R32Effect (π.pc code 2) 3 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_sample_mult.pc code 2)
      [0x48, 0x63, 0xD6] (o_b1_0 place_sample_mult)
      rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 3) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 2) (fun s => s.RIP = (place_sample_mult.pc code 2)) (movsxdR64R32Effect (place_sample_mult.pc code 2) 3 2 6)
      [.gpr 6] [] [.reg 2, .rip] :=
    ((movsxdR64R32Effect_footprint (place_sample_mult.pc code 2) 3 2 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xD6]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_sample_mult.pc code 2) 0x48 (by kernel_decide) 0xd6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_sample_mult.pc code 2) 0x48 (by kernel_decide) 0xd6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 3) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 3) (xorR32R32Effect (π.pc code 3) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (xorR32R32Effect (π.pc code 3) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 3)
      [0x31, 0xC0] (o_b1_1 place_sample_mult)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 4) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 3) (fun s => s.RIP = (place_sample_mult.pc code 3)) (xorR32R32Effect (place_sample_mult.pc code 3) 2 0 0)
      [] [] [.reg 0, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place_sample_mult.pc code 3) 2 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step (place_sample_mult.pc code 3) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact (place_sample_mult.pc code 3) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 4) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 4) (pxorXmmXmmEffect (π.pc code 4) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (pxorXmmXmmEffect (π.pc code 4) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 4)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b1_2 place_sample_mult)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 5) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 4) (fun s => s.RIP = (place_sample_mult.pc code 4)) (pxorXmmXmmEffect (place_sample_mult.pc code 4) 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_sample_mult.pc code 4) 4 1 1).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_sample_mult.pc code 4) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_sample_mult.pc code 4) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 5) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 5)
      [0xEB, 0x0A] (t_b1 place_sample_mult) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x0A])
    (fun hl => (jmp_rel8_effect_step_data (place_sample_mult.pc code 5) 0xa (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_sample_mult.pc code 5) 0xa (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_sample_mult.blockAddr code 3) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 6) (addR64Imm8Effect (π.pc code 6) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (addR64Imm8Effect (π.pc code 6) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_sample_mult.pc code 6)
      [0x48, 0x83, 0xC0, 0x01] (o_b2_0 place_sample_mult)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 7) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 6) (fun s => s.RIP = (place_sample_mult.pc code 6)) (addR64Imm8Effect (place_sample_mult.pc code 6) 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_sample_mult.pc code 6) 0 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_sample_mult.pc code 6) 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_sample_mult.pc code 6) 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 7) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 7) (cmpR64R64Effect (π.pc code 7) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[55, 2]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (cmpR64R64Effect (π.pc code 7) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 2]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 7)
      [0x48, 0x39, 0xD0] (o_b2_1 place_sample_mult)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 8) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 7) (fun s => s.RIP = (place_sample_mult.pc code 7)) (cmpR64R64Effect (place_sample_mult.pc code 7) 0 2)
      [.gpr 0, .gpr 2] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_sample_mult.pc code 7) 0 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xD0]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_sample_mult.pc code 7) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_sample_mult.pc code 7) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 8) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 8)
      [0x74, 0x0F] (t_b2 place_sample_mult) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x0F])
    (fun _ => (jcc_rel8_effect_step (place_sample_mult.pc code 8) 4 0xf))
    (fun _ => (jcc_rel8_effect_exact (place_sample_mult.pc code 8) 4 0xf))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_sample_mult.blockAddr code 5) (fall := place_sample_mult.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 9) (addssXmmM32Effect (π.pc code 9) 5 1 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 7, .gpr 0] []) (.reg (.mxcsr))) #v[24, 39, 7, 0]
    (.letOp (n := 56) (.out (π.pc code 9) (addssXmmM32Effect (π.pc code 9) 5 1 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 7, .gpr 0] []) (.reg (.xmm 1))) #v[24, 39, 7, 0]
    (.letOp (n := 57) (.exec (π.pc code 9) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.sib 7 (some 0) 2 .none) s ((π.pc code 9) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 9) 5 1 (.sib 7 (some 0) 2 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 7, .gpr 0] [])) #v[24, 39, 7, 0]
    (.nil)))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_sample_mult.pc code 9)
      [0xF3, 0x0F, 0x58, 0x0C, 0x87] (o_b3_0 place_sample_mult)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 55), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 10) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 9) (FpMasked (ForAllInputs (DataLoadPre (place_sample_mult.pc code 9) (fun s => AddrMode.addr (.sib 7 (some 0) 2 .none) s ((place_sample_mult.pc code 9) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (place_sample_mult.pc code 9) 5 1 (.sib 7 (some 0) 2 .none))
      [.xmm 1, .mxcsr, .gpr 7, .gpr 0] [] [.mxcsr, .xmm 1, .rip] :=
    ((addssXmmM32Effect_footprint (place_sample_mult.pc code 9) 5 1 (.sib 7 (some 0) 2 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x58, 0x0C, 0x87]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (addss_xmm_m32_effect_step_data (place_sample_mult.pc code 9) 1 (.sib 7 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (addss_xmm_m32_effect_exact_data (place_sample_mult.pc code 9) 1 (.sib 7 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 55), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 10) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b3_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 62 :=
  .letOp (n := 58) (.out (π.pc code 10) (comissXmmXmmEffect (π.pc code 10) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 23, 55]
    (.letOp (n := 59) (.out (π.pc code 10) (comissXmmXmmEffect (π.pc code 10) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[56, 23, 55]
    (.letOp (n := 60) (.out (π.pc code 10) (comissXmmXmmEffect (π.pc code 10) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[56, 23, 55]
    (.letOp (n := 61) (.exec (π.pc code 10) (FpMasked (fun s => s.RIP = (π.pc code 10))) (comissXmmXmmEffect (π.pc code 10) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[56, 23, 55]
    (.nil))))

theorem instr_b3_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 55), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 10)
      [0x0F, 0x2F, 0xC8] (o_b3_1 place_sample_mult)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 58), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 11) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 10) (FpMasked (fun s => s.RIP = (place_sample_mult.pc code 10))) (comissXmmXmmEffect (place_sample_mult.pc code 10) 3 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .flags, .rip] :=
    ((comissXmmXmmEffect_footprint (place_sample_mult.pc code 10) 3 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x2F, 0xC8]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (comiss_xmm_xmm_effect_step (place_sample_mult.pc code 10) 0xc8 (by kernel_decide)) comissXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (comiss_xmm_xmm_effect_exact (place_sample_mult.pc code 10) 0xc8 (by kernel_decide)) comissXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 60) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 58), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 11) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 58), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 58), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 58), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 11)
      [0x76, 0xED] (t_b3 place_sample_mult) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x76, 0xED])
    (fun _ => (jcc_rel8_effect_step (place_sample_mult.pc code 11) 6 0xed))
    (fun _ => (jcc_rel8_effect_exact (place_sample_mult.pc code 11) 6 0xed))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_sample_mult.blockAddr code 2) (fall := place_sample_mult.blockAddr code 4) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 12) (ForAllInputs (DataRetPre (π.pc code 12))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) (entryMap (live 4)) (place_sample_mult.pc code 12)
      [0xC3] (t_b4 place_sample_mult) := by
  have f0 := (spec_C3 (place_sample_mult.pc code 12)).facts
  have r0 := (spec_C3 (place_sample_mult.pc code 12)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 56) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f0 r0 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR32Effect (π.pc code 13) 3 0 (.base 6 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR32Effect (π.pc code 13) 3 0 (.base 6 (.d8 0xff))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_sample_mult.pc code 13)
      [0x8D, 0x46, 0xFF] (o_b5_0 place_sample_mult)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 14) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_sample_mult.pc code 13) (fun s => s.RIP = (place_sample_mult.pc code 13)) (leaR32Effect (place_sample_mult.pc code 13) 3 0 (.base 6 (.d8 0xff)))
      [.gpr 6] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_sample_mult.pc code 13) 3 0 (.base 6 (.d8 0xff))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x46, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_sample_mult.pc code 13) 0 (.base 6 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_sample_mult.pc code 13) 0 (.base 6 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_sample_mult.pc code 14) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 14) (ForAllInputs (DataRetPre (π.pc code 14))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_sample_mult.pc code 14)
      [0xC3] (t_b5 place_sample_mult) := by
  have f1 := (spec_C3 (place_sample_mult.pc code 14)).facts
  have r1 := (spec_C3 (place_sample_mult.pc code 14)).run cm blockCode
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x85, 0xF6] (o_b0_0 π)
    (.last rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x7E, 0x24] 1 (t_b0 π))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) blockCode (instrs_b0 place_sample_mult) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b0 : ∀ x ∈ codeRange (place_sample_mult.blockAddr code 0) (instrs_b0 place_sample_mult).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3ab0 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 0 (b0 place_sample_mult) (instrs_b0 place_sample_mult) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 2) [0x48, 0x63, 0xD6] (o_b1_0 π)
    (.cons rmap%[(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x31, 0xC0] (o_b1_1 π)
    (.cons rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0x66, 0x0F, 0xEF, 0xC9] (o_b1_2 π)
    (.last rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0xEB, 0x0A] 1 (t_b1 π))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) blockCode (instrs_b1 place_sample_mult) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b1 : ∀ x ∈ codeRange (place_sample_mult.blockAddr code 1) (instrs_b1 place_sample_mult).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3ab4 11 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 1 (b1 place_sample_mult) (instrs_b1 place_sample_mult) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 6) [0x48, 0x83, 0xC0, 0x01] (o_b2_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x48, 0x39, 0xD0] (o_b2_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0x74, 0x0F] 1 (t_b2 π)))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) blockCode (instrs_b2 place_sample_mult) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b2 : ∀ x ∈ codeRange (place_sample_mult.blockAddr code 2) (instrs_b2 place_sample_mult).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3ac0 9 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 2 (b2 place_sample_mult) (instrs_b2 place_sample_mult) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 9) [0xF3, 0x0F, 0x58, 0x0C, 0x87] (o_b3_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 55), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x0F, 0x2F, 0xC8] (o_b3_1 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 58), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0x76, 0xED] 1 (t_b3 π)))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) blockCode (instrs_b3 place_sample_mult) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b3_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b3 : ∀ x ∈ codeRange (place_sample_mult.blockAddr code 3) (instrs_b3 place_sample_mult).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3ac9 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 3 (b3 place_sample_mult) (instrs_b3 place_sample_mult) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 12) [0xC3] 1 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) blockCode (instrs_b4 place_sample_mult) :=
  .last (last_b4 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b4 : ∀ x ∈ codeRange (place_sample_mult.blockAddr code 4) (instrs_b4 place_sample_mult).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3ad3 1 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 4 (b4 place_sample_mult) (instrs_b4 place_sample_mult) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 13) [0x8D, 0x46, 0xFF] (o_b5_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0xC3] 1 (t_b5 π))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_sample_mult ctx (ir place_sample_mult)) blockCode (instrs_b5 place_sample_mult) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b5 : ∀ x ∈ codeRange (place_sample_mult.blockAddr code 5) (instrs_b5 place_sample_mult).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0x3ad8 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 5 (b5 place_sample_mult) (instrs_b5 place_sample_mult) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b5 place_sample_mult]

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (.nil (blocks_past place_sample_mult))

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_sample_mult :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_sample_mult :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_sample_mult :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_sample_mult :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_sample_mult :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_sample_mult ctx (ir place_sample_mult) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_sample_mult ctx (ir place_sample_mult) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.sample_mult
