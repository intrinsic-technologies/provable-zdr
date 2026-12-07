/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__sindf
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cvtsd2ss
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__sindf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movapdXmmXmmEffect (π.pc code 0) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movapdXmmXmmEffect (π.pc code 0) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place___sindf.pc code 0)
      [0x66, 0x0F, 0x28, 0xC8] (o_b0_0 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 0) (fun s => s.RIP = (place___sindf.pc code 0)) (movapdXmmXmmEffect (place___sindf.pc code 0) 4 1 0)
      [.xmm 0] [] [.xmm 1, .rip] :=
    ((movapdXmmXmmEffect_footprint (place___sindf.pc code 0) 4 1 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xC8]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place___sindf.pc code 0) 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place___sindf.pc code 0) 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movapdXmmXmmEffect (π.pc code 1) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 0] []) (.reg (.xmm 4))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movapdXmmXmmEffect (π.pc code 1) 4 4 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 1)
      [0x66, 0x0F, 0x28, 0xE0] (o_b0_1 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 1) (fun s => s.RIP = (place___sindf.pc code 1)) (movapdXmmXmmEffect (place___sindf.pc code 1) 4 4 0)
      [.xmm 0] [] [.xmm 4, .rip] :=
    ((movapdXmmXmmEffect_footprint (place___sindf.pc code 1) 4 4 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xE0]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place___sindf.pc code 1) 0xe0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place___sindf.pc code 1) 0xe0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 2) (movsdXmmM64Effect (π.pc code 2) 8 3 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 2) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 2) 8 3 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 2)
      [0xF2, 0x0F, 0x10, 0x1D, 0xF5, 0x4E, 0x00, 0x00] (o_b0_2 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 2) (ForAllInputs (DataLoadPre (place___sindf.pc code 2) (fun s => AddrMode.addr (.rip (place___sindf.rel32 code 0)) s ((place___sindf.pc code 2) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___sindf.pc code 2) 8 3 (.rip (place___sindf.rel32 code 0)))
      [] [] [.xmm 3, .rip] :=
    ((movsdXmmM64Effect_footprint (place___sindf.pc code 2) 8 3 (.rip (place___sindf.rel32 code 0))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x1D, 0xF5, 0x4E, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___sindf.pc code 2) 3 (.rip (place___sindf.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___sindf.pc code 2) 3 (.rip (place___sindf.rel32 code 0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 3) (mulsdXmmXmmEffect (π.pc code 3) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 62) (.out (π.pc code 3) (mulsdXmmXmmEffect (π.pc code 3) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 63) (.exec (π.pc code 3) (FpMasked (fun s => s.RIP = (π.pc code 3))) (mulsdXmmXmmEffect (π.pc code 3) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.nil)))

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 3)
      [0xF2, 0x0F, 0x59, 0xC8] (o_b0_3 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 3) (FpMasked (fun s => s.RIP = (place___sindf.pc code 3))) (mulsdXmmXmmEffect (place___sindf.pc code 3) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 3) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC8]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 3) 0xc8 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 3) 0xc8 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 67 :=
  .letOp (n := 64) (.out (π.pc code 4) (mulsdXmmXmmEffect (π.pc code 4) 4 4 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 62, 61]
    (.letOp (n := 65) (.out (π.pc code 4) (mulsdXmmXmmEffect (π.pc code 4) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.xmm 4))) #v[57, 62, 61]
    (.letOp (n := 66) (.exec (π.pc code 4) (FpMasked (fun s => s.RIP = (π.pc code 4))) (mulsdXmmXmmEffect (π.pc code 4) 4 4 1) (Reg.operands [.xmm 4, .xmm 1, .mxcsr] [])) #v[57, 62, 61]
    (.nil)))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 4)
      [0xF2, 0x0F, 0x59, 0xE1] (o_b0_4 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 4) (FpMasked (fun s => s.RIP = (place___sindf.pc code 4))) (mulsdXmmXmmEffect (place___sindf.pc code 4) 4 4 1)
      [.xmm 4, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 4, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 4) 4 4 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xE1]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 4) 0xe1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 4) 0xe1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 65) f4 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 5) (movapdXmmXmmEffect (π.pc code 5) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[62]
    (.letOp (n := 68) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movapdXmmXmmEffect (π.pc code 5) 4 2 1) (Reg.operands [.xmm 1] [])) #v[62]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 5)
      [0x66, 0x0F, 0x28, 0xD1] (o_b0_5 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 67), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 5) (fun s => s.RIP = (place___sindf.pc code 5)) (movapdXmmXmmEffect (place___sindf.pc code 5) 4 2 1)
      [.xmm 1] [] [.xmm 2, .rip] :=
    ((movapdXmmXmmEffect_footprint (place___sindf.pc code 5) 4 2 1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0xD1]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (movapd_xmm_xmm_effect_step (place___sindf.pc code 5) 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movapd_xmm_xmm_effect_exact (place___sindf.pc code 5) 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f5 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 67), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 6) (mulsdXmmXmmEffect (π.pc code 6) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[67, 62, 64]
    (.letOp (n := 70) (.out (π.pc code 6) (mulsdXmmXmmEffect (π.pc code 6) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[67, 62, 64]
    (.letOp (n := 71) (.exec (π.pc code 6) (FpMasked (fun s => s.RIP = (π.pc code 6))) (mulsdXmmXmmEffect (π.pc code 6) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[67, 62, 64]
    (.nil)))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 67), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 6)
      [0xF2, 0x0F, 0x59, 0xD1] (o_b0_6 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 6) (FpMasked (fun s => s.RIP = (place___sindf.pc code 6))) (mulsdXmmXmmEffect (place___sindf.pc code 6) 4 2 1)
      [.xmm 2, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 6) 4 2 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD1]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 6) 0xd1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 6) 0xd1 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f6 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 7) (mulsdXmmXmmEffect (π.pc code 7) 4 3 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[59, 62, 69]
    (.letOp (n := 73) (.out (π.pc code 7) (mulsdXmmXmmEffect (π.pc code 7) 4 3 1) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.xmm 3))) #v[59, 62, 69]
    (.letOp (n := 74) (.exec (π.pc code 7) (FpMasked (fun s => s.RIP = (π.pc code 7))) (mulsdXmmXmmEffect (π.pc code 7) 4 3 1) (Reg.operands [.xmm 3, .xmm 1, .mxcsr] [])) #v[59, 62, 69]
    (.nil)))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 7)
      [0xF2, 0x0F, 0x59, 0xD9] (o_b0_7 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 7) (FpMasked (fun s => s.RIP = (place___sindf.pc code 7))) (mulsdXmmXmmEffect (place___sindf.pc code 7) 4 3 1)
      [.xmm 3, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 3, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 7) 4 3 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD9]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 7) 0xd9 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 7) 0xd9 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f7 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 8) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 72]
    (.letOp (n := 76) (.out (π.pc code 8) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[62, 72]
    (.letOp (n := 77) (.exec (π.pc code 8) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 8) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[62, 72]
    (.nil)))

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 8)
      [0xF2, 0x0F, 0x59, 0x0D, 0xE9, 0x4E, 0x00, 0x00] (o_b0_8 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 8) (FpMasked (ForAllInputs (DataLoadPre (place___sindf.pc code 8) (fun s => AddrMode.addr (.rip (place___sindf.rel32 code 1)) s ((place___sindf.pc code 8) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (place___sindf.pc code 8) 8 1 (.rip (place___sindf.rel32 code 1)))
      [.xmm 1, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmM64Effect_footprint (place___sindf.pc code 8) 8 1 (.rip (place___sindf.rel32 code 1))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0x0D, 0xE9, 0x4E, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_step_data (place___sindf.pc code 8) 1 (.rip (place___sindf.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (mulsd_xmm_m64_effect_exact_data (place___sindf.pc code 8) 1 (.rip (place___sindf.rel32 code 1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f8 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f8 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 78 :=
  .letOp (n := 78) (.out (π.pc code 9) (subsdXmmM64Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[73, 75]
    (.letOp (n := 79) (.out (π.pc code 9) (subsdXmmM64Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .mxcsr] []) (.reg (.xmm 3))) #v[73, 75]
    (.letOp (n := 80) (.exec (π.pc code 9) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 9) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 3, .mxcsr] [])) #v[73, 75]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 79), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩))))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 78) engineMachine cm blockCode (ReachedV engineMachine cm code place___sindf ctx (ir place___sindf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 9)
      [0xF2, 0x0F, 0x5C, 0x1D, 0xD9, 0x4E, 0x00, 0x00] (t_b0 place___sindf) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 9) (FpMasked (ForAllInputs (DataLoadPre (place___sindf.pc code 9) (fun s => AddrMode.addr (.rip (place___sindf.rel32 code 2)) s ((place___sindf.pc code 9) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (place___sindf.pc code 9) 8 3 (.rip (place___sindf.rel32 code 2)))
      [.xmm 3, .mxcsr] [] [.mxcsr, .xmm 3, .rip] :=
    ((subsdXmmM64Effect_footprint (place___sindf.pc code 9) 8 3 (.rip (place___sindf.rel32 code 2))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0x1D, 0xD9, 0x4E, 0x00, 0x00]) f9
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (subsd_xmm_m64_effect_step_data (place___sindf.pc code 9) 3 (.rip (place___sindf.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (subsd_xmm_m64_effect_exact_data (place___sindf.pc code 9) 3 (.rip (place___sindf.rel32 code 2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 78) (InstrLastInside.out (n := 78) f9 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 79) f9 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 80) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 79), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___sindf.pc code 10)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 81) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 10) (subsdXmmM64Effect (π.pc code 10) 8 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 10) (subsdXmmM64Effect (π.pc code 10) 8 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 10) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 10) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 10) 8 1 (.rip (π.rel32 code 3))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.nil)))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place___sindf.pc code 10)
      [0xF2, 0x0F, 0x5C, 0x0D, 0xE1, 0x4E, 0x00, 0x00] (o_b1_0 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 11) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 10) (FpMasked (ForAllInputs (DataLoadPre (place___sindf.pc code 10) (fun s => AddrMode.addr (.rip (place___sindf.rel32 code 3)) s ((place___sindf.pc code 10) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (place___sindf.pc code 10) 8 1 (.rip (place___sindf.rel32 code 3)))
      [.xmm 1, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((subsdXmmM64Effect_footprint (place___sindf.pc code 10) 8 1 (.rip (place___sindf.rel32 code 3))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5C, 0x0D, 0xE1, 0x4E, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (subsd_xmm_m64_effect_step_data (place___sindf.pc code 10) 1 (.rip (place___sindf.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (subsd_xmm_m64_effect_exact_data (place___sindf.pc code 10) 1 (.rip (place___sindf.rel32 code 3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) subsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 11) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 11) (mulsdXmmXmmEffect (π.pc code 11) 4 2 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[25, 27, 55]
    (.letOp (n := 59) (.out (π.pc code 11) (mulsdXmmXmmEffect (π.pc code 11) 4 2 4) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 4, .mxcsr] []) (.reg (.xmm 2))) #v[25, 27, 55]
    (.letOp (n := 60) (.exec (π.pc code 11) (FpMasked (fun s => s.RIP = (π.pc code 11))) (mulsdXmmXmmEffect (π.pc code 11) 4 2 4) (Reg.operands [.xmm 2, .xmm 4, .mxcsr] [])) #v[25, 27, 55]
    (.nil)))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 11)
      [0xF2, 0x0F, 0x59, 0xD4] (o_b1_1 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 12) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 11) (FpMasked (fun s => s.RIP = (place___sindf.pc code 11))) (mulsdXmmXmmEffect (place___sindf.pc code 11) 4 2 4)
      [.xmm 2, .xmm 4, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 11) 4 2 4).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD4]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 11) 0xd4 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 11) 0xd4 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 12) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 12) (mulsdXmmXmmEffect (π.pc code 12) 4 1 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[56, 27, 58]
    (.letOp (n := 62) (.out (π.pc code 12) (mulsdXmmXmmEffect (π.pc code 12) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.xmm 1))) #v[56, 27, 58]
    (.letOp (n := 63) (.exec (π.pc code 12) (FpMasked (fun s => s.RIP = (π.pc code 12))) (mulsdXmmXmmEffect (π.pc code 12) 4 1 4) (Reg.operands [.xmm 1, .xmm 4, .mxcsr] [])) #v[56, 27, 58]
    (.nil)))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 12)
      [0xF2, 0x0F, 0x59, 0xCC] (o_b1_2 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 13) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 12) (FpMasked (fun s => s.RIP = (place___sindf.pc code 12))) (mulsdXmmXmmEffect (place___sindf.pc code 12) 4 1 4)
      [.xmm 1, .xmm 4, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 12) 4 1 4).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xCC]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 12) 0xcc (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 12) 0xcc (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 13) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 67 :=
  .letOp (n := 64) (.out (π.pc code 13) (mulsdXmmXmmEffect (π.pc code 13) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[59, 26, 61]
    (.letOp (n := 65) (.out (π.pc code 13) (mulsdXmmXmmEffect (π.pc code 13) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[59, 26, 61]
    (.letOp (n := 66) (.exec (π.pc code 13) (FpMasked (fun s => s.RIP = (π.pc code 13))) (mulsdXmmXmmEffect (π.pc code 13) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[59, 26, 61]
    (.nil)))

theorem instr_b1_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 13)
      [0xF2, 0x0F, 0x59, 0xD3] (o_b1_3 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 14) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 13) (FpMasked (fun s => s.RIP = (place___sindf.pc code 13))) (mulsdXmmXmmEffect (place___sindf.pc code 13) 4 2 3)
      [.xmm 2, .xmm 3, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___sindf.pc code 13) 4 2 3).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xD3]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___sindf.pc code 13) 0xd3 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___sindf.pc code 13) 0xd3 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 65) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 14) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 70 :=
  .letOp (n := 67) (.out (π.pc code 14) (addsdXmmXmmEffect (π.pc code 14) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[62, 23, 64]
    (.letOp (n := 68) (.out (π.pc code 14) (addsdXmmXmmEffect (π.pc code 14) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[62, 23, 64]
    (.letOp (n := 69) (.exec (π.pc code 14) (FpMasked (fun s => s.RIP = (π.pc code 14))) (addsdXmmXmmEffect (π.pc code 14) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[62, 23, 64]
    (.nil)))

theorem instr_b1_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 14)
      [0xF2, 0x0F, 0x58, 0xC8] (o_b1_4 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 15) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 14) (FpMasked (fun s => s.RIP = (place___sindf.pc code 14))) (addsdXmmXmmEffect (place___sindf.pc code 14) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((addsdXmmXmmEffect_footprint (place___sindf.pc code 14) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xC8]) f4
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place___sindf.pc code 14) 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place___sindf.pc code 14) 0xc8 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f4 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 68) f4 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 15) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 15) (pxorXmmXmmEffect (π.pc code 15) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 71) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (pxorXmmXmmEffect (π.pc code 15) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b1_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 15)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b1_5 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 16) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 15) (fun s => s.RIP = (place___sindf.pc code 15)) (pxorXmmXmmEffect (place___sindf.pc code 15) 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] :=
    ((pxorXmmXmmEffect_footprint (place___sindf.pc code 15) 4 0 0).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place___sindf.pc code 15) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place___sindf.pc code 15) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 16) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 16) (addsdXmmXmmEffect (π.pc code 16) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[65, 68, 67]
    (.letOp (n := 73) (.out (π.pc code 16) (addsdXmmXmmEffect (π.pc code 16) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[65, 68, 67]
    (.letOp (n := 74) (.exec (π.pc code 16) (FpMasked (fun s => s.RIP = (π.pc code 16))) (addsdXmmXmmEffect (π.pc code 16) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[65, 68, 67]
    (.nil)))

theorem instr_b1_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 16)
      [0xF2, 0x0F, 0x58, 0xD1] (o_b1_6 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 17) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 16) (FpMasked (fun s => s.RIP = (place___sindf.pc code 16))) (addsdXmmXmmEffect (place___sindf.pc code 16) 4 2 1)
      [.xmm 2, .xmm 1, .mxcsr] [] [.mxcsr, .xmm 2, .rip] :=
    ((addsdXmmXmmEffect_footprint (place___sindf.pc code 16) 4 2 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x58, 0xD1]) f6
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_step (place___sindf.pc code 16) 0xd1 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (addsd_xmm_xmm_effect_exact (place___sindf.pc code 16) 0xd1 (by kernel_decide)) addsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f6 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 17) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 78 :=
  .letOp (n := 75) (.out (π.pc code 17) (cvtsd2ssXmmXmmEffect (π.pc code 17) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[70, 73, 72]
    (.letOp (n := 76) (.out (π.pc code 17) (cvtsd2ssXmmXmmEffect (π.pc code 17) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[70, 73, 72]
    (.letOp (n := 77) (.exec (π.pc code 17) (FpMasked (fun s => s.RIP = (π.pc code 17))) (cvtsd2ssXmmXmmEffect (π.pc code 17) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[70, 73, 72]
    (.nil)))

theorem instr_b1_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 17)
      [0xF2, 0x0F, 0x5A, 0xC2] (o_b1_7 place___sindf)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 18) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 17) (FpMasked (fun s => s.RIP = (place___sindf.pc code 17))) (cvtsd2ssXmmXmmEffect (place___sindf.pc code 17) 4 0 2)
      [.xmm 0, .xmm 2, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvtsd2ssXmmXmmEffect_footprint (place___sindf.pc code 17) 4 0 2).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x5A, 0xC2]) f7
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtsd2ss_xmm_xmm_effect_step (place___sindf.pc code 17) 0xc2 (by kernel_decide)) cvtsd2ssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtsd2ss_xmm_xmm_effect_exact (place___sindf.pc code 17) 0xc2 (by kernel_decide)) cvtsd2ssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f7 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 76) f7 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___sindf.pc code 18) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 78 :=
  .letOp (n := 78) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 79) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 79), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81) (some ⟨78, by decide⟩)))))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 78) engineMachine cm blockCode (ReachedV engineMachine cm code place___sindf ctx (ir place___sindf)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___sindf.pc code 18)
      [0xC3] (t_b1 place___sindf) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___sindf.pc code 18) (ForAllInputs (DataRetPre (place___sindf.pc code 18))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place___sindf.pc code 18)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place___sindf.pc code 18))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place___sindf.pc code 18))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 78) (InstrLastInside.out (n := 78) f8 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 79) f8 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 80) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 79), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f8 r8 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x66, 0x0F, 0x28, 0xC8] (o_b0_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x66, 0x0F, 0x28, 0xE0] (o_b0_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0xF2, 0x0F, 0x10, 0x1D, 0xF5, 0x4E, 0x00, 0x00] (o_b0_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0xF2, 0x0F, 0x59, 0xC8] (o_b0_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 4) [0xF2, 0x0F, 0x59, 0xE1] (o_b0_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x66, 0x0F, 0x28, 0xD1] (o_b0_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 67), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0xF2, 0x0F, 0x59, 0xD1] (o_b0_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0xF2, 0x0F, 0x59, 0xD9] (o_b0_7 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 8) [0xF2, 0x0F, 0x59, 0x0D, 0xE9, 0x4E, 0x00, 0x00] (o_b0_8 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 73), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0xF2, 0x0F, 0x5C, 0x1D, 0xD9, 0x4E, 0x00, 0x00] 1 (t_b0 π))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___sindf ctx (ir place___sindf)) blockCode (instrs_b0 place___sindf) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_8 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place___sindf.blockAddr code 0) (instrs_b0 place___sindf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd953 52 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___sindf ctx (ir place___sindf) 0 (b0 place___sindf) (instrs_b0 place___sindf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 10) [0xF2, 0x0F, 0x5C, 0x0D, 0xE1, 0x4E, 0x00, 0x00] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 11) [0xF2, 0x0F, 0x59, 0xD4] (o_b1_1 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 56), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0xF2, 0x0F, 0x59, 0xCC] (o_b1_2 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 13) [0xF2, 0x0F, 0x59, 0xD3] (o_b1_3 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 62), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 14) [0xF2, 0x0F, 0x58, 0xC8] (o_b1_4 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0x66, 0x0F, 0xEF, 0xC0] (o_b1_5 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 16) [0xF2, 0x0F, 0x58, 0xD1] (o_b1_6 π)
    (.cons rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 70), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0xF2, 0x0F, 0x5A, 0xC2] (o_b1_7 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0xC3] 1 (t_b1 π)))))))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___sindf ctx (ir place___sindf)) blockCode (instrs_b1 place___sindf) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_7 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _)))))))))

theorem code_b1 : ∀ x ∈ codeRange (place___sindf.blockAddr code 1) (instrs_b1 place___sindf).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd987 37 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___sindf ctx (ir place___sindf) 1 (b1 place___sindf) (instrs_b1 place___sindf) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b1 place___sindf]

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___sindf ctx (ir place___sindf) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (.nil (blocks_past place___sindf))

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place___sindf :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___sindf ctx (ir place___sindf) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___sindf ctx (ir place___sindf) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__sindf
